-- SPDX-License-Identifier: MPL-2.0
-- The Harvard Dehallucinator state engine.
--
-- THE GUARANTEE: `completed` and `status` are only ever DERIVED from
-- the verifier bound at the baseline. No caller can assert progress. There is no code
-- path from a command-line argument to the string "COMPLETE".
--
-- The original engine took `remaining` as a parameter, which put the progress
-- number back inside the agent's writable space -- the exact Von Neumann
-- collapse this project exists to prevent. That command has been removed.
--
-- The same collapse came back through the directory: `update <targetdir>`
-- measured whatever directory the caller named, so measuring an empty one
-- wrote COMPLETE while the real target was untouched (found 2026-11-09). The
-- target is now BOUND at the baseline: `init` and `init-from` record its
-- canonical path in the state file, and `update` and `verify` take no target
-- and measure only the bound one. The caller chooses what to work on once,
-- when the baseline is set, and never again.
module Main where

import Control.Monad (when)
import Data.Char (isControl, isDigit, isSpace)
import System.Directory
    (canonicalizePath, doesDirectoryExist, doesFileExist, getCurrentDirectory, renameFile)
import System.Environment (getArgs, lookupEnv)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath ((</>), isRelative, makeRelative, takeDirectory)
import System.IO (hPutStrLn, readFile', stderr)
import System.IO.Error (isDoesNotExistError, tryIOError)
import System.Process (readProcessWithExitCode)
import Text.Read (readMaybe)

-- ---------------------------------------------------------------- state ----

data State = State
    { totalItems :: Int
    , completed  :: Int
    , attempts   :: Int
    , status     :: String
    , target     :: FilePath   -- canonical; the only directory ever measured
    , verifier   :: String     -- allowlisted name; the only measurement ever taken
    } deriving (Show)

statusRunning, statusComplete, statusStop :: String
statusRunning  = "RUNNING"
statusComplete = "COMPLETE"
statusStop     = "EMERGENCY_STOP"

-- How many attempts beyond totalItems before the breaker trips.
attemptSlack :: Int
attemptSlack = 5

-- The largest baseline accepted. It keeps totalItems + attemptSlack, and every
-- attempt count the breaker allows, far inside Int: before this bound,
-- `init 9223372036854775807` overflowed the breaker's sum and tripped on the
-- first attempt.
maxTotal :: Int
maxTotal = 1000000000000

-- A count is a natural number written in decimal digits and nothing else.
-- `read` alone accepted "-2", and a negative count then wrote completed > total.
natural :: String -> Maybe Int
natural s
    | not (null s), all isDigit s, length s <= 13 = readMaybe s
    | otherwise = Nothing

trim :: String -> String
trim = f . f where f = reverse . dropWhile isSpace

-- ----------------------------------------------------------- locating ------
-- Never cwd-relative. The original hardcoded "../state/state.txt", so the
-- engine only worked when invoked from engine/.

isRoot :: FilePath -> IO Bool
isRoot d = do
    v <- doesFileExist (d </> "engine" </> "Engine.hs")
    s <- doesDirectoryExist (d </> "state")
    return (v && s)

findRoot :: IO (Either String FilePath)
findRoot = do
    override <- lookupEnv "HARVARD_ROOT"
    case override of
        Just p -> do
            ok <- isRoot p
            return $ if ok
                then Right p
                else Left ("HARVARD_ROOT is not a harvard-dehallucinator checkout: " ++ p)
        Nothing -> getCurrentDirectory >>= climb
  where
    climb d = do
        ok <- isRoot d
        if ok
            then return (Right d)
            else let up = takeDirectory d
                 in if up == d
                        then return (Left "could not locate the repo root: looked for \
                                          \engine/Engine.hs and state/ from the \
                                          \working directory upward. Set HARVARD_ROOT.")
                        else climb up

stateFileOf, allowFileOf :: FilePath -> FilePath
stateFileOf root = root </> "state" </> "state.txt"
allowFileOf root = root </> "engine" </> "verifiers.allow"

-- ---------------------------------------------------------- allowlist ------
-- The verifier is bound at the baseline by NAME, from a fixed allowlist in the
-- root, never in the target (docs/decisions/0004-verifier-bound-at-baseline.adoc).
-- `rescript` is built in and maps to engine/verify_register.sh; further names
-- come from engine/verifiers.allow, one `<name> <path> [needs-n]` per line (`#`
-- comments). `needs-n` declares that the verifier cannot measure without the
-- baseline N, so it cannot set one: `init-from` with it is refused. The file is
-- read on every command, so removing a line revokes a verifier.
--
data VerifierArity = CanSetBaseline | NeedsBaseline

-- A verifier entry: its path and declared arity.
-- Where a verifier runs. `sandboxed` entries run under bubblewrap with the
-- limits in engine/sandbox.conf (ADR 0004, decision 5); every other entry runs
-- on the host, as the shipped `rescript` verifier does.
data Isolation = Host | Sandboxed

data Entry = Entry FilePath VerifierArity Isolation

defaultVerifier :: String
defaultVerifier = "rescript"

builtinVerifierPath :: FilePath
builtinVerifierPath = "engine/verify_register.sh"

-- A name: [a-z][a-z0-9-]*, at most 32 characters.
validName :: String -> Bool
validName n = case n of
    (c : cs) -> c `elem` ['a' .. 'z'] && length n <= 32
                && all (`elem` (['a' .. 'z'] ++ ['0' .. '9'] ++ "-")) cs
    [] -> False

-- A listed path: relative to the root, under engine/, no `..`, no control
-- character, so the allowlist cannot point outside the engine's own files.
validVerifierPath :: FilePath -> Bool
validVerifierPath p =
    take 7 p == "engine/" && not (any isControl p) && notElem ".." (splitSlash p)
    && length p > 7
  where
    splitSlash s = case break (== '/') s of
        (a, [])       -> [a]
        (a, _ : rest) -> a : splitSlash rest

readAllowlist :: FilePath -> IO (Either String [(String, Entry)])
readAllowlist root = do
    raw <- tryIOError (readFile' (allowFileOf root))
    let extra = case raw of
            Left e | isDoesNotExistError e -> Right []
                   | otherwise -> Left ("cannot read verifiers.allow: " ++ show e)
            Right contents -> mapM entry (filter keep (zip [1 :: Int ..] (lines contents)))
    return $ extra >>= \es -> check ((defaultVerifier, Entry builtinVerifierPath CanSetBaseline Host) : es)
  where
    keep (_, l) = let t = trim l in not (null t) && take 1 t /= "#"
    entry (i, l) = case words l of
        (n : p : flags)
            | all (`elem` ["needs-n", "sandboxed"]) flags
            , length flags == length (nubOrd flags) ->
                named i n p (if "needs-n" `elem` flags then NeedsBaseline else CanSetBaseline)
                            (if "sandboxed" `elem` flags then Sandboxed else Host)
        _ -> Left ("verifiers.allow line " ++ show i
                   ++ ": expected `<name> <path> [needs-n] [sandboxed]`, each flag at most once")
    named i n p k s
        | not (validName n) =
            Left ("verifiers.allow line " ++ show i ++ ": malformed name " ++ show n)
        | not (validVerifierPath p) =
            Left ("verifiers.allow line " ++ show i ++ ": path " ++ show p
                  ++ " is not under engine/ (or has `..`)")
        | otherwise = Right (n, Entry p k s)
    check es
        | length names /= length (nubOrd names) =
            Left "verifiers.allow: a name is listed twice, or `rescript` is redefined"
        | otherwise = Right es
      where names = map fst es
    nubOrd = foldr (\x acc -> if x `elem` acc then acc else x : acc) []

-- Resolve a bound name to the script the engine will run, and its arity.
resolveVerifier :: FilePath -> String -> IO (Either String Entry)
resolveVerifier root name
    | not (validName name) = return (Left ("verifier name is malformed: " ++ show name))
    | otherwise = readAllowlist root >>= \al -> case al of
        Left e -> return (Left e)
        Right es -> case lookup name es of
            Nothing -> return (Left ("verifier " ++ show name ++ " is not on the allowlist ("
                                     ++ allowFileOf root ++ ")"))
            Just (Entry p k s) -> do
                let listed = root </> p
                resolved <- tryIOError $ do
                    checkout <- canonicalizePath root
                    engine <- canonicalizePath (checkout </> "engine")
                    full <- canonicalizePath listed
                    exists <- doesFileExist full
                    return (checkout, engine, full, exists)
                return $ case resolved of
                    Left e -> Left ("cannot resolve verifier " ++ show name ++ ": " ++ show e)
                    Right (_, _, _, False) ->
                        Left ("verifier " ++ show name ++ " is listed but missing: " ++ listed)
                    Right (checkout, engine, full, True)
                        | beneath checkout engine && beneath engine full -> Right (Entry full k s)
                        | otherwise -> Left ("verifier " ++ show name ++ " resolves outside the checkout's engine directory")
  where
    beneath parent child = child /= parent && isRelative (makeRelative parent child)

-- ------------------------------------------------------------ parsing ------
-- Total. The original used bare `read` and `error "Corrupted State File"`,
-- so any malformed field crashed the one component meant to be durable.

-- A state file is six lines: totalItems, completed, attempts, status, target,
-- verifier. Every field is checked, and so are the relations the engine itself
-- keeps (completed <= totalItems <= maxTotal, attempts <= totalItems +
-- attemptSlack + 1, COMPLETE only over a baseline of at least 1 item), so a
-- hand-edited or truncated file is refused rather than acted on. Whether the
-- verifier name is still on the allowlist is checked when it is used.
parseState :: String -> Either String State
parseState raw = case lines raw of
    [t, c, a, s, p, v] -> do
        st <- State <$> nat "totalItems" t
                    <*> nat "completed"  c
                    <*> nat "attempts"   a
                    <*> stat s
                    <*> path p
                    <*> vname v
        check st
    ls -> Left ("state file malformed: expected 6 lines (total, completed, attempts, \
                \status, target, verifier), found " ++ show (length ls)
                ++ ". A 5-line file predates the bound verifier, a 4-line one the bound \
                   \target: set the baseline again with `init` or `init-from`.")
  where
    vname v
        | validName v = Right v
        | otherwise = Left ("verifier: not a well-formed verifier name: " ++ show v)
    nat lbl v = maybe (Left (lbl ++ ": not a natural number: " ++ show v)) Right
                      (natural (trim v))
    stat v
        | trim v `elem` [statusRunning, statusComplete, statusStop] = Right (trim v)
        | otherwise = Left ("status: not one of RUNNING, COMPLETE, EMERGENCY_STOP: " ++ show v)
    path v
        | badTarget v = Left ("target: contains a control character: " ++ show v)
        | take 1 v == "/" = Right v
        | otherwise = Left ("target: not an absolute path: " ++ show v)
    check st
        | totalItems st > maxTotal =
            Left ("totalItems: above the bound " ++ show maxTotal)
        | completed st > totalItems st =
            Left "completed: greater than totalItems"
        -- COMPLETE over a 0-item baseline is vacuous, and `update` refuses a
        -- 0-item state, so such a record could never be re-measured: it would
        -- report COMPLETE for ever while the target held work (found
        -- 2026-12-02, issue #61). The engine never writes one
        -- (EngineCore.complete-has-baseline), so a file that holds one is refused.
        | status st == statusComplete && totalItems st == 0 =
            Left "status: COMPLETE with totalItems 0 is vacuous; set a baseline with `init` or `init-from`"
        | attempts st > totalItems st + attemptSlack + 1 =
            Left "attempts: beyond what the circuit breaker allows"
        | otherwise = Right st

readState :: FilePath -> IO (Either String State)
readState root = do
    let f = stateFileOf root
    ok <- doesFileExist f
    if not ok
        then return (Left ("no state file at " ++ f ++ " - run `init` or `init-from` first"))
        else do
            raw <- readFile f
            length raw `seq` return (parseState raw)  -- force before we rewrite

-- Atomic. The layout is positional, so no field may contain a newline: status
-- is one of three constants, and a target with a newline is refused at
-- binding ('bindTarget').
writeState :: FilePath -> State -> IO ()
writeState root s = do
    let f     = stateFileOf root
        tmp   = f ++ ".tmp"
    writeFile tmp (unlines [ show (totalItems s), show (completed s)
                           , show (attempts s), status s, target s, verifier s ])
    renameFile tmp f

-- The directory a baseline binds: it must exist, and is stored canonical, so
-- the state names exactly one directory however it was spelled.
bindTarget :: FilePath -> IO (Either String FilePath)
bindTarget dir = do
    ok <- doesDirectoryExist dir
    if not ok then return (Left ("target directory does not exist: " ++ dir)) else do
        p <- canonicalizePath dir
        return $ if badTarget p
            then Left ("target path contains a control character: " ++ show p)
            else Right p

-- A target is one line of the positional state file, and the engine never
-- writes one with a control character in it: binding refuses such a path, and
-- parsing refuses a stored one (a CRLF-edited file leaves `\r` on the line).
badTarget :: FilePath -> Bool
badTarget = any isControl

-- ----------------------------------------------------------- verifier ------
-- The sole source of truth about progress.

-- runVerifier root name target baseline: run the bound verifier on the bound
-- target (ADR 0004). With a baseline N the call is `bash <path> <target> <N>`
-- and the verifier must print `<remaining> <N>`: an echoed N that is not the
-- baseline is no count (the verifier measured against something else). Without
-- one (`init-from`, setting it) the call has no N and the verifier prints
-- `<remaining>`; a verifier declared `needs-n` is never called without N.
runVerifier :: FilePath -> String -> FilePath -> Maybe Int -> IO (Either String Int)
runVerifier root name target baseline = do
    okT <- doesDirectoryExist target
    -- A symlink inserted anywhere in the bound path can redirect a later
    -- measurement. Check before dispatch; this is not an atomic snapshot.
    resolved <- tryIOError (canonicalizePath target)
    rv  <- resolveVerifier root name
    if not okT then return (Left ("target directory does not exist: " ++ target))
    else if resolved /= Right target then
        return (Left ("target no longer resolves to its bound path: " ++ target))
    else case rv of
      Left e -> return (Left e)
      Right (Entry _ NeedsBaseline _) | Nothing <- baseline ->
        return (Left ("verifier " ++ show name ++ " is declared needs-n and cannot run without a baseline"))
      Right (Entry path _ isolation) -> do
        cmd <- case isolation of
            Host -> return (Right ("bash", path : target : maybe [] (pure . show) baseline))
            Sandboxed -> probeSandbox root >>= \p -> case p of
                Left e  -> return (Left e)
                Right () -> fmap (\c -> sandboxCommand root c path target baseline) <$> readSandboxConf root
        r <- case cmd of
            Left e -> return (Right (ExitFailure 125, "", "sandbox unavailable: " ++ e))
            Right (prog, args) -> tryIOError (readProcessWithExitCode prog args "")
        return $ case r of
            Left e -> Left ("verifier failed to run: " ++ show e)
            Right (ExitSuccess, out, _) -> reading (words out)
            Right (code, _, err) ->
                Left ("verifier exited " ++ show code ++ ": " ++ trim err)
  where
    reading ws = case (baseline, map natural ws) of
        (Nothing, [Just n]) -> Right n
        (Just b, [Just n, Just e])
            | e == b    -> Right n
            | otherwise -> Left ("verifier echoed N = " ++ show e ++ ", not the baseline "
                                 ++ show b ++ " (echo mismatch): it measured against another N")
        (Nothing, _) -> Left ("verifier did not print one natural number (no baseline yet): "
                              ++ show (unwords ws))
        (Just b, _)  -> Left ("verifier did not print `<remaining> " ++ show b ++ "`: "
                              ++ show (unwords ws))

-- ------------------------------------------------------------- sandbox -----
-- A verifier listed `sandboxed` never runs on the host: the engine runs it
-- through a sandbox backend in the root (ADR 0004, decision 5), one of
--     engine/sandbox/run-bwrap.sh       bubblewrap, the default (owner ruling
--                                       2026-12-07)
--     engine/sandbox/run-sandboxed.sh   GNU Guix `shell --container`
-- Both take the same options and give the verifier the same sandbox: no
-- network, a read-only COPY of the target at /work/target, a discarded
-- scratch directory, no engine root, state file, home or host /tmp, a cleared
-- environment, and CPU, memory, file-size, wall-clock and output limits; only
-- the first line of its stdout comes back. tests/sandbox_test.sh checks each
-- property against each backend, with weakened copies that must be caught.
--
-- engine/sandbox.conf is in the root, never the target, and under CODEOWNERS
-- like the allowlist. One setting per line (`#` comments):
--     backend bwrap|guix        default bwrap
--     bwrap <absolute path>     bubblewrap binary, default /usr/bin/bwrap
--                               (never looked up on PATH, which the caller controls)
--     ro <absolute directory>   bwrap only: a read-only toolchain directory;
--                               its bin/, if any, goes on the sandbox PATH
--     pkg <guix package>        guix only: a package in the container
--     wall-seconds <n>  cpu-seconds <n>  memory-mb <n>  fsize-mb <n>
--                               defaults 900, 600, 8192, 1024
-- A missing file means the defaults. A malformed file, or a backend that
-- cannot start a sandbox here (its --probe fails), refuses the binding
-- (exit 1, state untouched) and gives no count at update (exit 4).

data SandboxConf = SandboxConf
    { sbBackend :: String, sbBwrap :: FilePath, sbRo :: [FilePath], sbPkgs :: [String]
    , sbWall :: Int, sbCpu :: Int, sbMemMb :: Int, sbFsizeMb :: Int }

sandboxConfOf :: FilePath -> FilePath
sandboxConfOf root = root </> "engine" </> "sandbox.conf"

readSandboxConf :: FilePath -> IO (Either String SandboxConf)
readSandboxConf root = do
    raw <- tryIOError (readFile' (sandboxConfOf root))
    return $ case raw of
        Left e | isDoesNotExistError e -> Right defaults
               | otherwise -> Left ("cannot read sandbox.conf: " ++ show e)
        Right contents -> foldl step (Right defaults)
                             (filter keep (zip [1 :: Int ..] (lines contents)))
  where
    defaults = SandboxConf "bwrap" "/usr/bin/bwrap" [] [] 900 600 8192 1024
    keep (_, l) = let t = trim l in not (null t) && take 1 t /= "#"
    absolute p = take 1 p == "/" && p /= "/" && not (any isControl p) && notElem ".." (splitOn p)
    splitOn s = case break (== '/') s of
        (a, [])       -> [a]
        (a, _ : rest) -> a : splitOn rest
    pkgName p = case p of
        (c : cs) -> (c `elem` ['a' .. 'z'] || isDigit c)
                    && all (`elem` (['a' .. 'z'] ++ ['A' .. 'Z'] ++ ['0' .. '9'] ++ "._:+@-")) cs
        [] -> False
    bad i = Left ("sandbox.conf line " ++ show i ++ ": expected `backend bwrap|guix`, \
                  \`bwrap|ro <absolute path>`, `pkg <name>` or \
                  \`wall-seconds|cpu-seconds|memory-mb|fsize-mb <n>`")
    step acc (i, l) = acc >>= \c -> case words l of
        ["backend", b] | b `elem` ["bwrap", "guix"] -> Right c { sbBackend = b }
        ["bwrap", p] | absolute p -> Right c { sbBwrap = p }
        ["ro", p]    | absolute p -> Right c { sbRo = sbRo c ++ [p] }
        ["pkg", p]   | pkgName p -> Right c { sbPkgs = sbPkgs c ++ [p] }
        [k, v] | Just n <- natural v, n > 0, n < 10000000 -> case k of
            "wall-seconds" -> Right c { sbWall = n }
            "cpu-seconds"  -> Right c { sbCpu = n }
            "memory-mb"    -> Right c { sbMemMb = n }
            "fsize-mb"     -> Right c { sbFsizeMb = n }
            _              -> bad i
        _ -> bad i

-- The backend wrapper (fixed, in the root) and the options the conf gives it.
sandboxWrapper :: FilePath -> SandboxConf -> (FilePath, [String])
sandboxWrapper root c = case sbBackend c of
    "guix" -> ( root </> "engine" </> "sandbox" </> "run-sandboxed.sh"
              , limits ++ concat [ ["--pkg", p] | p <- sbPkgs c ] )
    _      -> ( root </> "engine" </> "sandbox" </> "run-bwrap.sh"
              , ["--bwrap", sbBwrap c] ++ limits ++ concat [ ["--ro", d] | d <- sbRo c ] )
  where
    limits = [ "--timeout", show (sbWall c), "--cpu", show (sbCpu c)
             , "--mem-mb", show (sbMemMb c), "--fsize-mb", show (sbFsizeMb c) ]

-- The command that runs `script` on `target` (with N, when there is one).
sandboxCommand :: FilePath -> SandboxConf -> FilePath -> FilePath -> Maybe Int -> (FilePath, [String])
sandboxCommand root c script target baseline =
    let (w, opts) = sandboxWrapper root c
    in ("bash", w : opts ++ [target, script] ++ maybe [] (pure . show) baseline)

-- Can the configured backend start a sandbox here? (`--probe`, exit 0.)
probeSandbox :: FilePath -> IO (Either String ())
probeSandbox root = readSandboxConf root >>= \sc -> case sc of
    Left e -> return (Left e)
    Right c -> do
        let (w, opts) = sandboxWrapper root c
        ok <- doesFileExist w
        if not ok then return (Left ("sandbox backend missing: " ++ w)) else do
            r <- tryIOError (readProcessWithExitCode "bash" (w : "--probe" : opts) "")
            return $ case r of
                Right (ExitSuccess, _, _) -> Right ()
                Right (_, _, err) -> Left ("the " ++ sbBackend c ++ " sandbox cannot start: " ++ trim err)
                Left e -> Left ("the " ++ sbBackend c ++ " sandbox cannot start: " ++ show e)

-- ------------------------------------------------------------ witness ------
-- When the engine regresses or refuses, it cites the blind-spot witness rather
-- than a bare verdict. The recorded state alone does not identify what
-- remains: a reading "as recorded" and a reading "as measured" both fit it and
-- disagree on COMPLETE (verification/proofs/agda/Fibre.agda,
-- asserted-not-identified). Both numbers are printed so the claim can be
-- re-checked with `verify`. Witnesses go to this report only.

describe :: State -> String
describe st = "state " ++ show (completed st) ++ "/" ++ show (totalItems st)
           ++ ", attempts " ++ show (attempts st) ++ ", status " ++ status st

-- Regress: the record claims COMPLETE, the verifier counts more than zero.
regressWitness :: FilePath -> State -> Int -> [String]
regressWitness dir recorded measured =
    [ "WITNESS regress: the recorded state does not identify COMPLETE"
    , "  claim:    COMPLETE (remaining 0)"
    , "  recorded: remaining 0  (" ++ describe recorded ++ ")"
    , "  measured: remaining " ++ show measured ++ "  (" ++ source ++ " " ++ dir ++ ")"
    , "  Both readings fit the recorded state and disagree on the claim;"
    , "  the measured one is written. Re-check: Engine verify"
    , "  Proof: Fibre.asserted-not-identified, Fibre.regress-refutes"
    , "         (verification/proofs/agda/Fibre.agda)"
    ]
  where
    source
        | verifier recorded == defaultVerifier = builtinVerifierPath
        | otherwise = "verifier " ++ verifier recorded ++ " for"

-- | Refuse: no measurement could be taken, so there is no case to derive from.
-- The lines say COMPLETE cannot be derived and, only when the recorded status
-- is COMPLETE, that it is demoted to RUNNING. This function only builds the
-- report; 'updateFromVerifier' writes the demotion.
refuseWitness :: State -> String -> [String]
refuseWitness recorded why =
    [ "WITNESS refuse: no measured case, so COMPLETE cannot be derived"
    , "  claim:    COMPLETE (remaining 0)"
    , "  recorded: " ++ describe recorded
    , "  measured: none (" ++ why ++ ")"
    , "  COMPLETE is derived only from an inhabited measured case."
    ] ++
    [ "  The recorded COMPLETE is demoted to RUNNING: no measurement confirms it."
    | status recorded == statusComplete ] ++
    [ "  A count comes only from measuring the bound target: Engine update"
    , "  Proof: Fibre.complete-needs-case (verification/proofs/agda/Fibre.agda)"
    ]

-- ----------------------------------------------------------- commands ------

die :: String -> IO a
die msg = hPutStrLn stderr ("ERROR: " ++ msg) >> exitWith (ExitFailure 1)

withState :: FilePath -> (State -> IO a) -> IO a
withState root k = readState root >>= either die k

-- Trips the breaker if the incremented count exceeds budget. Returns the
-- state to carry forward, or exits.
bumpOrTrip :: FilePath -> State -> IO State
bumpOrTrip root st0 = do
    let st1 = st0 { attempts = attempts st0 + 1 }
    if attempts st1 > totalItems st1 + attemptSlack
        then do
            writeState root st1 { status = statusStop }
            putStrLn "CIRCUIT BREAKER TRIGGERED: attempt budget exhausted. \
                     \Manual intervention required."
            exitWith (ExitFailure 3)
        else return st1

refuseIfStopped :: State -> IO ()
refuseIfStopped st
    | status st == statusStop =
        die "state is EMERGENCY_STOP. Reset deliberately before continuing."
    | otherwise = return ()

-- A baseline replaces the state, the bound target included: that is the
-- deliberate reset. Re-binding to a different directory is announced, so a
-- switch of target never passes silently; `status` always shows the target.
announceRebind :: FilePath -> FilePath -> IO ()
announceRebind root new = do
    exists <- doesFileExist (stateFileOf root)
    old <- readState root
    case old of
        Right st | target st /= new ->
            hPutStrLn stderr ("NOTE: target re-bound: " ++ target st ++ " -> " ++ new)
        -- An existing state that does not parse may have named another target:
        -- say that it is replaced, so the switch is not silent either.
        Left e | exists ->
            hPutStrLn stderr ("NOTE: replacing a state file that does not parse (" ++ e
                              ++ "); the target is now " ++ new)
        _ -> return ()

-- | Set the baseline explicitly and bind the target that every later update
-- and verify will measure. Refused (exit 1, state untouched) if the target is
-- not an existing directory.
initExplicit :: FilePath -> Int -> FilePath -> String -> IO ()
initExplicit root total dir vname
    | total == 0 = die zeroBaseline
    | otherwise = bindVerifier root False vname >> bindTarget dir >>= \b -> case b of
    Left e  -> die ("cannot bind a target: " ++ e)
    Right t -> do
        announceRebind root t
        writeState root (State total 0 0 statusRunning t vname)
        putStrLn $ "Initialised Harvard Engine state with " ++ show total
                 ++ " items; target bound: " ++ t ++ "; verifier bound: " ++ vname

-- The verifier a baseline binds must resolve now: a malformed or unlisted
-- name, a bad allowlist, or a missing script is refused (exit 1, state
-- untouched; ADR 0004).
-- `init-from` sets the baseline by measuring, so a verifier declared needs-n
-- (one that cannot measure without N) cannot serve it.
bindVerifier :: FilePath -> Bool -> String -> IO ()
bindVerifier root measuring vname = resolveVerifier root vname >>= \rv -> case rv of
    Left e -> die ("cannot bind a verifier: " ++ e ++ " (state untouched)")
    Right (Entry _ NeedsBaseline _) | measuring ->
        die ("cannot set a baseline by measuring with " ++ show vname ++ ": it is declared \
             \needs-n; use `init <n> <targetdir> --verifier " ++ vname ++ "` (state untouched)")
    Right (Entry _ _ Sandboxed) -> probeSandbox root >>= \p -> case p of
        Left e -> die ("cannot bind sandboxed verifier " ++ show vname ++ ": " ++ e ++ " (state untouched)")
        Right () -> return ()
    Right _ -> return ()

-- A baseline of 0 items is not a baseline: with nothing to do, "0 remaining" is
-- true of any target (a wrong path, an empty checkout), so COMPLETE would be
-- vacuous. It is refused at both entry points and again in `update`, so a
-- hand-written state file cannot reach COMPLETE through it either.
zeroBaseline :: String
zeroBaseline = "a baseline of 0 items makes COMPLETE vacuous; nothing to measure against (state untouched)"

-- | Set the baseline by measuring the target, and bind it. A failed
-- measurement leaves the state untouched (exit 1).
initMeasured :: FilePath -> FilePath -> String -> IO ()
initMeasured root dir vname = bindVerifier root True vname >> bindTarget dir >>= \b -> case b of
    Left e  -> die ("cannot bind a target: " ++ e)
    Right t -> runVerifier root vname t Nothing >>= \r -> case r of
        Left e  -> die ("cannot set a baseline without a measurement: " ++ e)
        Right n
            | n == 0 -> die ("measured 0 items: " ++ zeroBaseline)
            | n > maxTotal -> die ("measured " ++ show n ++ " items, above the bound "
                                   ++ show maxTotal)
            | otherwise -> do
                announceRebind root t
                writeState root (State n 0 0 statusRunning t vname)
                putStrLn $ "Initialised baseline by MEASURING " ++ t ++ " with " ++ vname ++ ": "
                         ++ show n ++ " items; target and verifier bound."

bumpAttempt :: FilePath -> IO ()
bumpAttempt root = withState root $ \st0 -> do
    refuseIfStopped st0
    st1 <- bumpOrTrip root st0
    writeState root st1
    putStrLn $ "Attempt " ++ show (attempts st1) ++ "/"
             ++ show (totalItems st1 + attemptSlack) ++ " recorded."

-- | The only function that sets the status to COMPLETE, and only from a number
-- this process obtained from the verifier itself. ('bumpAttempt' rewrites a
-- state that is already COMPLETE, but never sets it.)
--
-- An EMERGENCY_STOP state is refused (exit 1). Otherwise the attempt is
-- charged first, which may trip the circuit breaker (exit 3) before the
-- verifier runs. If the verifier gives no count, the attempt stays charged, a
-- recorded COMPLETE is demoted to RUNNING, and the process exits 4. If it
-- gives a count, progress is the total minus that remaining count (at least
-- 0), and the status is COMPLETE exactly when the count is 0.
--
-- It measures only the target bound at the baseline: the caller names no
-- directory here, so it cannot choose what is counted.
updateFromVerifier :: FilePath -> IO ()
updateFromVerifier root = withState root $ \st0 -> do
    refuseIfStopped st0
    when (totalItems st0 == 0) $ die ("totalItems is 0: " ++ zeroBaseline)
    st1 <- bumpOrTrip root st0          -- every update costs an attempt
    r <- runVerifier root (verifier st0) (target st0) (Just (totalItems st0))
    case r of
        Left e -> do
            -- The attempt is still counted. A recorded COMPLETE that no
            -- measurement now confirms is demoted: the record alone does not
            -- hold COMPLETE (Fibre.record-does-not-hold-complete).
            let unconfirmed = status st0 == statusComplete
                st2 = if unconfirmed then st1 { status = statusRunning } else st1
            writeState root st2
            hPutStrLn stderr ("VERIFICATION FAILED: " ++ e)
            hPutStrLn stderr $ if unconfirmed
                then "status demoted from COMPLETE to RUNNING. COMPLETE is unreachable without a count."
                else "status unchanged. COMPLETE is unreachable without a count."
            mapM_ (hPutStrLn stderr) (refuseWitness st0 e)
            exitWith (ExitFailure 4)
        Right remaining -> do
            let done = max 0 (totalItems st1 - remaining)
                st2  = st1 { completed = done
                           , status = if remaining == 0 then statusComplete else statusRunning }
            writeState root st2
            putStrLn $ "Verified " ++ target st0
            putStrLn $ "  remaining (measured): " ++ show remaining
            putStrLn $ "  progress: " ++ show done ++ "/" ++ show (totalItems st2)
            putStrLn $ "  status:   " ++ status st2
            when (status st0 == statusComplete && remaining > 0) $
                mapM_ putStrLn (regressWitness (target st0) st0 remaining)

-- | Print the bound target's current count; the state is never written. When
-- no count can be obtained it exits 4, as `update` does.
verifyOnly :: FilePath -> IO ()
verifyOnly root = withState root $ \st -> runVerifier root (verifier st) (target st) (Just (totalItems st)) >>= \r -> case r of
    Left e  -> hPutStrLn stderr ("VERIFICATION FAILED: " ++ e) >> exitWith (ExitFailure 4)
    Right n -> print n

showStatus :: FilePath -> IO ()
showStatus root = withState root $ \st -> putStrLn $
    status st ++ "  " ++ show (completed st) ++ "/" ++ show (totalItems st)
    ++ " (attempts " ++ show (attempts st) ++ ")  target " ++ target st
    ++ "  verifier " ++ verifier st

usage :: IO a
usage = do
    mapM_ (hPutStrLn stderr)
        [ "Usage: Engine <command>"
        , "  init <total> <targetdir> [--verifier <name>]"
        , "                            set the baseline explicitly; bind target and verifier"
        , "  init-from <targetdir> [--verifier <name>]"
        , "                            set the baseline by MEASURING the target; bind both"
        , "  attempt                   record an attempt (arms the circuit breaker)"
        , "  update                    re-measure the bound target and record progress"
        , "  verify                    print the bound target's count; no state change"
        , "  status                    print current state"
        , ""
        , "`update <remaining>` from the original engine has been REMOVED, and so"
        , "has `update <targetdir>`: the target is bound when the baseline is set."
        , "Progress cannot be asserted by a caller; it is only ever derived from"
        , "the bound verifier (default `rescript`: engine/verify_register.sh; others"
        , "from engine/verifiers.allow) run on the bound target."
        ]
    exitWith (ExitFailure 2)

main :: IO ()
main = do
    args <- getArgs
    findRoot >>= either die (`dispatch` args)
  where
    dispatch root args = case args of
        ["init", n, dir]      -> initN n dir defaultVerifier
        ["init", n, dir, "--verifier", v] -> initN n dir v
        ["init-from", dir]    -> initMeasured root dir defaultVerifier
        ["init-from", dir, "--verifier", v] -> initMeasured root dir v
        ["attempt"]           -> bumpAttempt root
        ["update"]            -> updateFromVerifier root
        ["verify"]            -> verifyOnly root
        ["status"]            -> showStatus root
        _                     -> usage
      where
        initN n dir v = case natural n of
            Just t | t <= maxTotal -> initExplicit root t dir v
            _ -> die ("init expects a natural number up to " ++ show maxTotal
                      ++ ", got " ++ show n)
