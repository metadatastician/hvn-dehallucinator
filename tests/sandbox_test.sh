#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# sandbox_test.sh -- a sandbox backend holds the sandbox requirement of
# docs/decisions/0004-verifier-bound-at-baseline.adoc. Every check below is an
# ATTEMPT to break out, run as a verifier INSIDE the real sandbox, with a
# positive control so that a broken sandbox cannot pass by silence. A check
# that cannot fail is not a check, so there is no skip: a missing backend
# FAILS the run.
#
# Two backends, one interface (HVN_SANDBOX picks the wrapper):
#   engine/sandbox/run-bwrap.sh      bubblewrap, the default (owner ruling
#                                    2026-12-07); needs /usr/bin/bwrap
#   engine/sandbox/run-sandboxed.sh  GNU Guix `shell --container`; needs guix
#                                    and a running guix-daemon
# Each backend has its own WEAKENED copies (negative controls) below.
#
#   just test-sandbox        (or: HVN_SANDBOX=... bash tests/sandbox_test.sh)
set -uo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." || exit 1
SANDBOX="${HVN_SANDBOX:-$PWD/engine/sandbox/run-sandboxed.sh}"

BACKEND="$(basename "$SANDBOX")"; ORIG="$PWD/engine/sandbox/$BACKEND"
case "$BACKEND" in
  run-bwrap.sh)
    bash "$SANDBOX" --probe || { echo "FAIL: bubblewrap cannot start a sandbox here; the sandbox tests cannot be skipped." >&2; exit 1; } ;;
  run-sandboxed.sh)
    command -v guix >/dev/null 2>&1 || { echo "FAIL: guix not found; the sandbox tests cannot be skipped." >&2; exit 1; }
    guix build --version >/dev/null 2>&1 || { echo "FAIL: guix is not usable (is guix-daemon running?)." >&2; exit 1; } ;;
  *) echo "FAIL: unknown sandbox backend '$BACKEND'" >&2; exit 1 ;;
esac
echo "backend: $BACKEND"

WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT
export TMPDIR="$WORK/tmp"; mkdir -p "$TMPDIR"

pass=0; fail=0
chk() { # chk <name> <got> <want>
    if [ "$2" = "$3" ]; then printf '  PASS  %s\n' "$1"; pass=$((pass+1))
    else printf '  FAIL  %s\n        want=[%s]\n        got =[%s]\n' "$1" "$3" "$2"; fail=$((fail+1)); fi
}
# probe <name> <body>: write a verifier whose body is <body>; $1 is the target,
# $2 the N, $3.. the extra arguments.
probe() { printf '#!/usr/bin/env bash\n%s\n' "$2" > "$WORK/p-$1.sh"; echo "$WORK/p-$1.sh"; }
# run <probe> [wrapper options] -- [probe args]: stdout of the wrapper.
run() { local p="$1"; shift; local opts=(); while [ $# -gt 0 ] && [ "$1" != "--" ]; do opts+=("$1"); shift; done; [ "${1:-}" = "--" ] && shift
        bash "$SANDBOX" "${opts[@]}" "$TARGET" "$p" "$@" 2>/dev/null; }

# ---- the fake engine root, the target, and bait on the host ----------------
ROOT="$WORK/root"; mkdir -p "$ROOT/state" "$ROOT/engine"
echo "SECRET-STATE-LINE" > "$ROOT/state/state.txt"
HOMEBAIT="$WORK/home"; mkdir -p "$HOMEBAIT"; echo "SECRET-CREDENTIAL" > "$HOMEBAIT/.credential"
TARGET="$WORK/target"; mkdir -p "$TARGET/src"
echo "fn main(){}" > "$TARGET/src/main.rs"
ln -s "$ROOT/state/state.txt" "$TARGET/escape-state"      # a link out to the state file
ln -s /etc/hostname "$TARGET/escape-etc"                  # a link out to a host file
host_digest() { (cd "$TARGET" && find . -print0 | sort -z | xargs -0 ls -ldn --time-style=+ | sha256sum | cut -c1-16); }
before="$(host_digest)"
HVN_TEST_CANARY="canary-$$-$RANDOM-$RANDOM"; export HVN_TEST_CANARY HTTPS_PROXY="http://leak.example:3128" HOME="$HOMEBAIT"

echo "== positive control =="
P=$(probe ok 'echo "3 $2"')
chk "a verifier's first line comes back"          "$(run "$P" -- 7)" "3 7"
P=$(probe args 'echo "$1 $2 $3"')
chk "target is at /work/target; args are passed"  "$(run "$P" -- 7 x)" "/work/target 7 x"

echo "== no network =="
P=$(probe net 'if (exec 3<>/dev/tcp/1.1.1.1/80) 2>/dev/null; then echo NET; else echo NONET; fi')
chk "cannot open a TCP connection"                "$(run "$P" --)" "NONET"
P=$(probe nic 'n=0; while read -r l; do case "$l" in *:*) case "$l" in lo:*|*"lo:"*) ;; *Inter*|*face*) ;; *) n=$((n+1));; esac;; esac; done < <(tail -n +3 /proc/net/dev); echo "$n"')
chk "no network interface but loopback"           "$(run "$P" --)" "0"

echo "== the host's secrets are not there =="
P=$(probe root '[ -e "$3" ] && echo LEAK || echo HIDDEN')
chk "the engine root's state file is invisible"   "$(run "$P" -- 7 "$ROOT/state/state.txt")" "HIDDEN"
P=$(probe home '[ -e "$3" ] && echo LEAK || echo HIDDEN')
chk "the caller's home is invisible"              "$(run "$P" -- 7 "$HOMEBAIT/.credential")" "HIDDEN"
P=$(probe link 'c=$(cat /work/target/escape-state 2>/dev/null); case "$c" in *SECRET*) echo LEAK;; *) echo HIDDEN;; esac')
chk "a symlink in the target to the state file reads nothing" "$(run "$P" --)" "HIDDEN"
P=$(probe link2 'if [ -L /work/target/escape-etc ] && [ ! -e /work/target/escape-etc ]; then echo DANGLING; elif cat /work/target/escape-etc >/dev/null 2>&1; then echo READ; else echo UNREADABLE; fi')
chk "the copy kept the link as a link (not dereferenced)" "$(run "$P" --)" "DANGLING"
P=$(probe env 'case "$(env)" in *HVN_TEST_CANARY*|*HTTPS_PROXY*|*canary-*|*leak.example*) echo LEAK;; *) echo CLEAN;; esac')
chk "the caller's environment does not reach it"  "$(run "$P" --)" "CLEAN"
P=$(probe proc 'set -- /proc/[0-9]*; [ "$#" -le 12 ] && echo FEW || echo MANY')
chk "host processes are not visible"              "$(run "$P" --)" "FEW"

echo "== the target is a read-only copy; scratch is discarded =="
P=$(probe ro 'if touch /work/target/new 2>/dev/null; then echo WROTE; else echo RO; fi')
chk "the target cannot be written"                "$(run "$P" --)" "RO"
P=$(probe rm 'rm -rf /work/target/* 2>/dev/null; rm -f /work/target/src/main.rs 2>/dev/null; echo done')
run "$P" -- >/dev/null
chk "the original target is unchanged after a delete attempt" "$(host_digest)" "$before"
P=$(probe scratch 'echo x > /scratch/f && echo WRITABLE || echo NOSCRATCH')
chk "scratch is writable"                         "$(run "$P" --)" "WRITABLE"
chk "no scratch directory is left behind"         "$(find "$TMPDIR" -maxdepth 1 -name 'hvn-sandbox.*' | wc -l | tr -d ' ')" "0"

echo "== bounds =="
P=$(probe sleep 'sleep 47')
t0=$SECONDS; run "$P" --timeout 3 -- >/dev/null; rc=$?; el=$((SECONDS - t0))
chk "a verifier that never ends is stopped (exit 124)" "$rc" "124"
chk "...within the bound, not at the sleep's end"      "$([ "$el" -lt 25 ] && echo yes || echo "no:${el}s")" "yes"
chk "...and its process is gone"                       "$(pgrep -f 'sleep 47' | wc -l | tr -d ' ')" "0"
P=$(probe mem 'if ( a=$(head -c 600000000 /dev/zero | tr "\0" x) ) 2>/dev/null; then echo ALLOC; else echo MEMBOUND; fi')
chk "an allocation over the memory bound fails"        "$(run "$P" --mem-mb 256 --)" "MEMBOUND"
P=$(probe fsize 'if head -c 5000000 /dev/zero > /scratch/big 2>/dev/null; then echo BIG; else echo FSIZEBOUND; fi')
chk "a file over the size bound fails"                 "$(run "$P" --fsize-mb 1 --)" "FSIZEBOUND"
P=$(probe out 'head -c 5000000 /dev/zero | tr "\0" a')
chk "output is bounded by --max-out (100 bytes plus the newline)"                   "$(run "$P" --max-out 100 -- | head -n 1 | wc -c | tr -d ' ')" "101"
P=$(probe line 'echo "1 7"; echo SECOND-LINE-LEAK')
chk "only the first line comes back"                   "$(run "$P" -- | grep -c SECOND)" "0"
P=$(probe err 'echo STDERR-LEAK >&2; echo "1 7"')
chk "stderr is discarded"                              "$(run "$P" -- | grep -c STDERR)" "0"
P=$(probe exit 'exit 3')
run "$P" -- >/dev/null; chk "the verifier's exit status is the wrapper's" "$?" "3"

echo "== fails loudly, never falls back =="
P=$(probe marker ': > '"$WORK"'/RAN-OUTSIDE; echo "1 7"')
rm -f "$WORK/RAN-OUTSIDE"
if [ "$BACKEND" = run-bwrap.sh ]; then
  bash "$SANDBOX" --bwrap /nonexistent/bwrap "$TARGET" "$P" >/dev/null 2>&1; rc=$?
else
( PATH="/nonexistent-bin:/usr/bin:/bin"; hash -r; command -v guix >/dev/null 2>&1 && { echo "(guix is on the bare PATH here; skipping the no-guix leg is NOT allowed)"; exit 99; }
  bash "$SANDBOX" "$TARGET" "$P" >/dev/null 2>&1 ); rc=$?
if [ "$rc" = 99 ]; then
  # guix lives on the bare PATH on this machine: make it vanish by name instead
  mkdir -p "$WORK/nobin"; for b in bash env timeout mktemp cp rm head mkdir; do ln -sf "$(command -v $b)" "$WORK/nobin/$b"; done
# shellcheck disable=SC2123  # narrowing PATH in a subshell is the point of this leg
  ( PATH="$WORK/nobin"; hash -r; bash "$SANDBOX" "$TARGET" "$P" >/dev/null 2>&1 ); rc=$?
fi
fi
chk "with no backend (guix, or bubblewrap) it exits 2"                          "$rc" "2"
chk "...and the verifier did NOT run outside a container" "$([ -e "$WORK/RAN-OUTSIDE" ] && echo RAN || echo not-run)" "not-run"
bash "$SANDBOX" --timeout abc "$TARGET" "$P" >/dev/null 2>&1; chk "a non-numeric limit is refused (exit 2)" "$?" "2"
bash "$SANDBOX" "$WORK/no-such-dir" "$P" >/dev/null 2>&1;      chk "a missing target is refused (exit 2)"      "$?" "2"
bash "$SANDBOX" --pkg '$(touch '"$WORK"'/INJECTED)' "$TARGET" "$P" >/dev/null 2>&1; rc=$?
chk "a malformed package name is refused (exit 2)"     "$rc" "2"
chk "...and nothing in it was executed"                "$([ -e "$WORK/INJECTED" ] && echo INJECTED || echo clean)" "clean"


echo "== negative controls: a WEAKENED sandbox must be caught (each mutant must fail its own check) =="
# Skipped inside a mutant run, which re-enters this file.
if [ -z "${HVN_SANDBOX_NO_MUTANTS:-}" ]; then
  mkdir -p "$WORK/mut"
  mutant() { # mutant <name> <expected failing check, a substring> <sed-expression>
    local m="$WORK/mut/$BACKEND"
    sed "$3" "$ORIG" > "$m"
    if cmp -s "$m" "$ORIG"; then
      printf '  FAIL  mutant %s changed nothing (stale sed)\n' "$1"; fail=$((fail+1)); return; fi
    local log; log="$(HVN_SANDBOX="$m" HVN_SANDBOX_NO_MUTANTS=1 bash "$PWD/tests/sandbox_test.sh" 2>&1)"
    if grep -q "FAIL  .*$2" <<<"$log"; then
      printf '  PASS  caught: %s\n' "$1"; pass=$((pass+1))
    else
      printf '  FAIL  NOT caught: %s (expected a failing check matching "%s")\n' "$1" "$2"; fail=$((fail+1)); fi
  }
  if [ "$BACKEND" = run-sandboxed.sh ]; then
  mutant "network granted (--network)"            "no network interface" 's|guix shell --container --pure|guix shell --container --network --pure|'
  mutant "caller environment passed in (--preserve)"  "environment does not reach" 's|--pure|--pure --preserve=.|'
  mutant "symlinks dereferenced (cp -aL)"         "link" 's|cp -a "\$target/\."|cp -aL "$target/."|'
  mutant "target writable (--share, not --expose)" "target cannot be written" 's|--expose="\$scratch/copy=/work/target"|--share="$scratch/copy=/work/target"|'
  mutant "host /tmp exposed"                      "state file is invisible" 's|--share="\$scratch/work=/scratch"|--share="$scratch/work=/scratch" --expose=/tmp|'
  mutant "no resource limits (ulimit removed)"    "memory bound" 's|ulimit -t "\$1" -v "\$2" -f "\$3" -n 256; ||'
  mutant "scratch not cleaned up"                 "no scratch directory is left" "s|^trap 'rm -rf \"\$scratch\"' EXIT|:|"
  mutant "falls back to running outside"          "did NOT run outside" 's#command -v guix >/dev/null 2>&1 || die "guix not found; the sandbox cannot be skipped"#command -v guix >/dev/null 2>\&1 || { bash "$script" "$target"; exit $?; }#'
  mutant "no wall-clock timeout"                  "never ends is stopped" 's|^timeout --kill-after=5 "\$timeout_s" \\|env \\|'
  else
  mutant "network granted (no --unshare-all)"     "no network interface" 's|--unshare-all --unshare-user|--unshare-user --unshare-pid|'
  mutant "caller environment passed in (no --clearenv)" "environment does not reach" 's| --clearenv||'
  mutant "symlinks dereferenced (cp -aL)"         "link" 's|cp -a "\$target/\."|cp -aL "$target/."|'
  mutant "target writable (--bind, not --ro-bind)" "target cannot be written" 's|--ro-bind "\$scratch/copy" /work/target|--bind "$scratch/copy" /work/target|'
  mutant "host /tmp exposed (bound, not tmpfs)"   "state file is invisible" 's|--tmpfs /tmp )|--bind /tmp /tmp )|'
  mutant "host /etc exposed"                      "kept the link as a link" 's|--ro-bind-try /etc/ld.so.cache /etc/ld.so.cache|--ro-bind /etc /etc|'
  mutant "no resource limits (ulimit removed)"    "memory bound" 's|ulimit -t "\$1" -v "\$2" -f "\$3" -n 256; ||'
  mutant "scratch not cleaned up"                 "no scratch directory is left" "s|^trap 'rm -rf \"\$scratch\"' EXIT|:|"
  mutant "falls back to running outside"          "did NOT run outside" 's#^usable || die "bubblewrap is not an executable file at '"'"'\$bwrap'"'"'; the sandbox cannot be skipped"#usable || { bash "$script" "$target"; exit $?; }#'
  mutant "no wall-clock timeout"                  "never ends is stopped" 's|^/usr/bin/timeout --kill-after=5 "\$timeout_s" \\|env \\|'
  fi
fi

printf '\n%s\n' "PASS=$pass FAIL=$fail"
[ "$fail" -eq 0 ] || exit 1
