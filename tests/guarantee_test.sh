#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
#
# Regression suite for THE GUARANTEE: `completed` and `status` are only ever
# derived from engine/verify_register.sh run on the target bound at the
# baseline, and no caller-supplied argument can choose what is measured or
# reach the string COMPLETE.
#
# The original engine took `remaining` as a parameter and wrote COMPLETE on the
# agent's say-so. On 2026-08-23 it recorded 16/16 COMPLETE 1h27m before the
# first file of the migration was ported. These tests exist so that cannot
# silently return.
#
# Portable: operates entirely on a scratch copy via $HARVARD_ROOT and mktemp,
# so it never touches the repo's own state/state.txt.
set -uo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
command -v runghc >/dev/null 2>&1 || {
    echo "FAIL: runghc not found. The engine cannot be exercised, so its" >&2
    echo "      guarantee cannot be verified. Install GHC (runghc, and the" >&2
    echo "      process/directory/filepath boot packages) before this gate." >&2
    exit 1
}

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Scratch checkout: engine + state only.
mkdir -p "$WORK/root/engine" "$WORK/root/state"
cp "$REPO_ROOT/engine/Engine.hs" "$REPO_ROOT/engine/verify_register.sh" "$WORK/root/engine/"
chmod +x "$WORK/root/engine/verify_register.sh"
export HARVARD_ROOT="$WORK/root"
ENGINE="runghc $WORK/root/engine/Engine.hs"

# Fixtures: one tree with surviving ReScript, one without.
mkdir -p "$WORK/dirty/src" "$WORK/clean/src"
printf 'let x = 1\n' > "$WORK/dirty/src/A.res"
printf 'let y = 2\n' > "$WORK/dirty/src/B.res"
printf '{}\n'        > "$WORK/dirty/rescript.json"
printf 'module A;\n' > "$WORK/clean/src/A.affine"
DIRTY="$(cd "$WORK/dirty" && pwd -P)"

pass=0; fail=0
chk() { # chk <name> <got> <want>
    if [ "$2" = "$3" ]; then printf '  PASS  %s\n' "$1"; pass=$((pass+1))
    else printf '  FAIL  %s\n        want=[%s]\n        got =[%s]\n' "$1" "$3" "$2"; fail=$((fail+1)); fi
}
field() { sed -n "$1p" "$WORK/root/state/state.txt"; }
snapshot() { tr '\n' '/' < "$WORK/root/state/state.txt"; }

echo "== verifier (on the bound target) =="
$ENGINE init-from "$WORK/dirty" >/dev/null 2>&1
chk "counts .res/.resi/rescript.json" "$($ENGINE verify 2>&1)" "3"
$ENGINE init 1 "$WORK/clean" >/dev/null 2>&1
chk "counts zero on a clean tree"     "$($ENGINE verify 2>&1)" "0"

echo "== baseline binds the target =="
$ENGINE init 30 "$WORK/dirty" >/dev/null 2>&1
chk "init sets RUNNING and binds the target" "$(snapshot)" "30/0/0/RUNNING/$DIRTY/rescript/"
$ENGINE init-from "$WORK/dirty" >/dev/null 2>&1
chk "init-from MEASURES total"     "$(field 1)" "3"
chk "init-from binds the target"   "$(field 5)" "$DIRTY"

echo "== THE GUARANTEE =="
$ENGINE init 30 "$WORK/dirty" >/dev/null 2>&1
$ENGINE update >/dev/null 2>&1
chk "non-zero target cannot write COMPLETE" "$(field 4)" "RUNNING"
chk "progress derived from the count"       "$(field 2)" "27"
chk "update charges an attempt"             "$(field 3)" "1"

# The original attack: assert progress as an argument. `update 0` used to mean
# "zero remaining, mark COMPLETE". The second: name an empty directory, so the
# verifier counts nothing (found 2026-11-09). `update` now takes no argument at
# all; both are usage errors that change nothing, not even the attempt count.
before="$(snapshot)"
$ENGINE update 0 >/dev/null 2>&1
chk "caller cannot assert a number (exit 2)"         "$?" "2"
$ENGINE update "$WORK/clean" >/dev/null 2>&1
chk "caller cannot choose the measured directory (exit 2)" "$?" "2"
$ENGINE verify "$WORK/clean" >/dev/null 2>&1
chk "verify measures only the bound target (exit 2)" "$?" "2"
chk "status unchanged by the attempt"                "$(snapshot)" "$before"

# COMPLETE comes only from the bound target measuring zero: do the work.
rm -f "$WORK/dirty/src/A.res" "$WORK/dirty/src/B.res" "$WORK/dirty/rescript.json"
$ENGINE update >/dev/null 2>&1
chk "COMPLETE only via a MEASURED zero"      "$(field 4)" "COMPLETE"

printf 'let z = 3\n' > "$WORK/dirty/src/C.res"
$ENGINE update >/dev/null 2>&1
chk "regresses out of COMPLETE"              "$(field 4)" "RUNNING"

out="$($ENGINE init 1 "$WORK/clean" 2>&1)"
chk "a re-bind is announced"                 "$(printf '%s' "$out" | grep -c 'target re-bound')" "1"
printf 'garbage\n' > "$WORK/root/state/state.txt"
out="$($ENGINE init 1 "$WORK/clean" 2>&1)"
chk "replacing an unreadable state is announced"      "$(printf '%s' "$out" | grep -c 'replacing a state file that does not parse')" "1"

echo "== circuit breaker =="
$ENGINE init 1 "$WORK/dirty" >/dev/null 2>&1
for _ in 1 2 3 4 5 6; do $ENGINE attempt >/dev/null 2>&1; done
chk "attempts accumulate to budget" "$(field 3)" "6"
$ENGINE attempt >/dev/null 2>&1
chk "trips past total+5 (exit 3)"   "$?" "3"
chk "EMERGENCY_STOP written"        "$(field 4)" "EMERGENCY_STOP"
$ENGINE update >/dev/null 2>&1
chk "stopped state is terminal (exit 1)" "$?" "1"
chk "stays stopped"                      "$(field 4)" "EMERGENCY_STOP"

echo "== robustness =="
printf 'not-a-number\n0\n0\nRUNNING\n%s\nrescript\n' "$DIRTY" > "$WORK/root/state/state.txt"
out="$($ENGINE status 2>&1)"; rc=$?
chk "malformed state exits 1, no crash" "$rc" "1"
chk "names the offending field"         "$(printf '%s' "$out" | grep -c totalItems)" "1"
printf '3\n0\n0\nPAUSED\n%s\nrescript\n' "$DIRTY" > "$WORK/root/state/state.txt"
$ENGINE status >/dev/null 2>&1
chk "an unknown status is refused (exit 1)"  "$?" "1"
printf '3\n5\n0\nRUNNING\n%s\nrescript\n' "$DIRTY" > "$WORK/root/state/state.txt"
$ENGINE status >/dev/null 2>&1
chk "completed > total is refused (exit 1)"  "$?" "1"
printf '3\n0\n0\nRUNNING\n' > "$WORK/root/state/state.txt"
$ENGINE status >/dev/null 2>&1
chk "a 4-line state without a target is refused (exit 1)" "$?" "1"
$ENGINE init -5 "$WORK/dirty" >/dev/null 2>&1
chk "a negative baseline is refused (exit 1)" "$?" "1"
$ENGINE init 9223372036854775807 "$WORK/dirty" >/dev/null 2>&1
chk "a baseline above the bound is refused (exit 1)" "$?" "1"
$ENGINE init 3 "$WORK/nowhere" >/dev/null 2>&1
chk "a missing target cannot be bound (exit 1)" "$?" "1"

$ENGINE init 5 "$WORK/dirty" >/dev/null 2>&1
a="$(cd / && $ENGINE status 2>&1)"
b="$(cd "$WORK/root/engine" && runghc Engine.hs status 2>&1)"
chk "cwd-independent" "$a" "$b"


echo "== a zero baseline is refused (vacuous COMPLETE) =="
# Found 2026-11-30 on a live PR tree with no ReScript files: `init-from` measured
# 0 items and `update` printed "0/0 COMPLETE". Nothing was measured against.
$ENGINE init 7 "$WORK/dirty" >/dev/null 2>&1
before="$(snapshot)"
$ENGINE init 0 "$WORK/clean" >/dev/null 2>&1
chk "init 0 is refused (exit 1)"                    "$?" "1"
chk "init 0 leaves the state untouched"             "$(snapshot)" "$before"
$ENGINE init-from "$WORK/clean" >/dev/null 2>&1
chk "init-from measuring 0 is refused (exit 1)"     "$?" "1"
chk "init-from 0 leaves the state untouched"        "$(snapshot)" "$before"
# A hand-written 0-item state must not reach COMPLETE through update either.
printf '0\n0\n0\nRUNNING\n%s\nrescript\n' "$WORK/clean" > "$WORK/root/state/state.txt"
before="$(snapshot)"
$ENGINE update >/dev/null 2>&1
chk "update on a 0-item state is refused (exit 1)"  "$?" "1"
chk "...and does not write COMPLETE or an attempt"  "$(snapshot)" "$before"
# A hand-written COMPLETE over a 0-item baseline: `update` refuses a 0-item
# state, so it could never be re-measured, and `status` would report COMPLETE
# for ever while the target held work (found 2026-12-02, #61). It is refused.
printf '0\n0\n0\nCOMPLETE\n%s\nrescript\n' "$DIRTY" > "$WORK/root/state/state.txt"
out="$($ENGINE status 2>&1)"; rc=$?
chk "status refuses COMPLETE over a 0-item baseline (exit 1)" "$rc" "1"
chk "...and does not print COMPLETE as the status" "$(printf '%s' "$out" | grep -c '^COMPLETE')" "0"
$ENGINE update >/dev/null 2>&1
chk "update refuses it too (exit 1)" "$?" "1"

echo "== the verifier is bound at the baseline (ADR 0004) =="
A="$WORK/root/engine/verifiers.allow"
# A listed verifier that proves it was given N: it prints N - 3, so it reads 0
# (COMPLETE) only when the engine passes the baseline 3, and fails without it.
printf '#!/usr/bin/env bash\n[ $# -eq 2 ] || { echo "no N" >&2; exit 2; }\necho $(( $2 - 3 )) $2\n' \
    > "$WORK/root/engine/needs-n.sh"
# One that records how it was called, for init-from (no N).
printf '#!/usr/bin/env bash\necho "$#" > "%s/argc"\necho 2\n' "$WORK" > "$WORK/root/engine/argc.sh"
printf '# test allowlist\nneeds-n engine/needs-n.sh needs-n\nargc engine/argc.sh\ngone engine/gone.sh\n' > "$A"
$ENGINE init 7 "$WORK/dirty" >/dev/null 2>&1; before="$(snapshot)"
for v in nosuch Bad ../x ''; do
    $ENGINE init 3 "$WORK/dirty" --verifier "$v" >/dev/null 2>&1; rc=$?
    chk "init --verifier '$v' (malformed or unlisted) is refused (exit 1)" "$rc" "1"
done
chk "...and leaves the state untouched"              "$(snapshot)" "$before"
$ENGINE init 3 "$WORK/dirty" --verifier gone >/dev/null 2>&1
chk "a listed verifier whose file is missing is refused (exit 1)" "$?" "1"
$ENGINE init-from "$WORK/dirty" --verifier nosuch >/dev/null 2>&1
chk "init-from with an unlisted verifier is refused (exit 1)" "$?" "1"
chk "...and leaves the state untouched"              "$(snapshot)" "$before"
for bad in 'x /etc/passwd' 'x engine/../state/x.sh' 'x tests/v.sh' 'rescript engine/needs-n.sh' 'needs-n engine/argc.sh' 'Bad engine/argc.sh' 'x'; do
    printf '%s\n' "$bad" >> "$A"
    $ENGINE init 3 "$WORK/dirty" --verifier needs-n >/dev/null 2>&1; rc=$?
    chk "an allowlist line '$bad' refuses every binding (exit 1)" "$rc" "1"
    sed -i '$d' "$A"
done
chk "...and leaves the state untouched"              "$(snapshot)" "$before"
$ENGINE init 3 "$WORK/clean" --verifier needs-n >/dev/null 2>&1
chk "a listed verifier binds (line 6 of the state)"  "$(field 6)" "needs-n"
$ENGINE update >/dev/null 2>&1
chk "update runs the bound verifier with N: COMPLETE" "$?/$(field 4)" "0/COMPLETE"
$ENGINE update --verifier rescript >/dev/null 2>&1
chk "the caller of update cannot name a verifier (exit 2)" "$?/$(field 6)" "2/needs-n"
$ENGINE init-from "$WORK/dirty" --verifier argc >/dev/null 2>&1
chk "init-from calls the verifier without N"         "$(cat "$WORK/argc" 2>/dev/null)" "1"
$ENGINE init 3 "$WORK/clean" --verifier needs-n >/dev/null 2>&1; $ENGINE update >/dev/null 2>&1
sed -i '/^needs-n /d' "$A"
$ENGINE update >/dev/null 2>&1; rc=$?
chk "a revoked verifier gives no count: exit 4, attempt charged, COMPLETE demoted" \
    "$rc/$(field 3)/$(field 4)" "4/2/RUNNING"
$ENGINE verify >/dev/null 2>&1
chk "verify with a revoked verifier: exit 4"         "$?" "4"
printf '3\n0\n0\nRUNNING\n%s\n' "$DIRTY" > "$WORK/root/state/state.txt"
out="$($ENGINE status 2>&1)"; rc=$?
chk "a 5-line state (before the bound verifier) is refused (exit 1)" "$rc" "1"
chk "...and says to set the baseline again" "$(printf '%s' "$out" | grep -c 'predates the bound verifier')" "1"
printf '3\n0\n0\nRUNNING\n%s\n../x\n' "$DIRTY" > "$WORK/root/state/state.txt"
$ENGINE status >/dev/null 2>&1
chk "a malformed verifier line is refused (exit 1)"  "$?" "1"
# Declared arity (needs-n) and the echo check (owner ruling 2026-12-02).
printf '# test allowlist\nneeds-n engine/needs-n.sh needs-n\nwrong-n engine/wrong-n.sh\nno-echo engine/no-echo.sh\nlenient engine/lenient.sh needs-n\n' > "$A"
# Declared needs-n, but it would count without N: only the engine can refuse it.
printf '#!/usr/bin/env bash\nif [ $# -eq 2 ]; then echo 0 "$2"; else echo 5; fi\n' > "$WORK/root/engine/lenient.sh"
printf '#!/usr/bin/env bash\necho 0 999\n' > "$WORK/root/engine/wrong-n.sh"
printf '#!/usr/bin/env bash\necho 0\n' > "$WORK/root/engine/no-echo.sh"
$ENGINE init 7 "$WORK/dirty" >/dev/null 2>&1; before="$(snapshot)"
$ENGINE init-from "$WORK/clean" --verifier lenient >/dev/null 2>&1
chk "init-from with a needs-n verifier is refused (exit 1)" "$?" "1"
chk "...and leaves the state untouched"              "$(snapshot)" "$before"
printf 'x engine/argc.sh needs-m\n' >> "$A"
$ENGINE init 3 "$WORK/clean" --verifier needs-n >/dev/null 2>&1
chk "an allowlist line with an unknown third field refuses every binding (exit 1)" "$?" "1"
sed -i '$d' "$A"
$ENGINE init 3 "$WORK/clean" --verifier needs-n >/dev/null 2>&1; $ENGINE update >/dev/null 2>&1
chk "a needs-n verifier binds with init and reads COMPLETE" "$(field 4)" "COMPLETE"
$ENGINE init 3 "$WORK/clean" --verifier wrong-n >/dev/null 2>&1
printf '3\n3\n0\nCOMPLETE\n%s\nwrong-n\n' "$(cd "$WORK/clean" && pwd -P)" > "$WORK/root/state/state.txt"
$ENGINE update >/dev/null 2>&1; rc=$?
chk "an echoed N that is not the baseline is no count: exit 4, attempt charged, COMPLETE demoted" \
    "$rc/$(field 3)/$(field 4)" "4/1/RUNNING"
$ENGINE verify >/dev/null 2>&1
chk "verify with an echo mismatch: exit 4"           "$?" "4"
$ENGINE init 3 "$WORK/clean" --verifier no-echo >/dev/null 2>&1; $ENGINE update >/dev/null 2>&1
chk "a verifier that does not echo N is no count (exit 4)" "$?/$(field 4)" "4/RUNNING"
mkdir -p "$WORK/three"; for f in A B C; do printf 'x\n' > "$WORK/three/$f.res"; done
chk "verify_register.sh echoes the N it was given"  "$(bash "$WORK/root/engine/verify_register.sh" "$WORK/three" 7)" "3 7"
chk "...and prints the count alone without one (init-from)" "$(bash "$WORK/root/engine/verify_register.sh" "$WORK/three")" "3"

engine_dir="$WORK/root/engine"
printf 'linked engine/linked.sh needs-n\n' >"$A"
ln -s needs-n.sh "$engine_dir/linked.sh"
$ENGINE init 3 "$WORK/clean" --verifier linked >/dev/null 2>&1
chk "a verifier link resolving inside engine binds" "$?" "0"
$ENGINE update >/dev/null 2>&1
chk "the internal verifier link measures normally" "$?/$(field 4)" "0/COMPLETE"
cp "$engine_dir/needs-n.sh" "$WORK/outside.sh"
ln -sfn "$WORK/outside.sh" "$engine_dir/linked.sh"
out="$($ENGINE update 2>&1)"; rc=$?
chk "a verifier link resolving outside engine fails the reading" "$rc/$(field 3)/$(field 4)" "4/2/RUNNING"
chk "the failed reading names the containment check" "$(printf '%s' "$out" | grep -c '^VERIFICATION FAILED: .*outside')" "1"
before="$(snapshot)"
$ENGINE init 3 "$WORK/clean" --verifier linked >/dev/null 2>&1
chk "a verifier link resolving outside engine cannot bind" "$?/$(snapshot)" "1/$before"

printf 'needs-n engine/needs-n.sh needs-n\n' >"$A"
$ENGINE init 3 "$WORK/clean" --verifier needs-n >/dev/null 2>&1
$ENGINE update >/dev/null 2>&1
rm -f "$A"; mkdir "$A"
$ENGINE update >/dev/null 2>&1
chk "an unreadable allowlist gives no count and demotes COMPLETE" "$?/$(field 3)/$(field 4)" "4/2/RUNNING"
rmdir "$A"

$ENGINE init 3 "$WORK/clean" >/dev/null 2>&1
$ENGINE update >/dev/null 2>&1
mv "$engine_dir/verify_register.sh" "$WORK/default-verifier.sh"
$ENGINE update >/dev/null 2>&1
chk "a missing built-in verifier gives no count and demotes COMPLETE" "$?/$(field 3)/$(field 4)" "4/2/RUNNING"
mv "$WORK/default-verifier.sh" "$engine_dir/verify_register.sh"

printf 'custom engine/custom.sh needs-n\n' >"$A"
printf '#!/usr/bin/env bash\ncat "%s/reading"; printf " %%s\\n" "$2"\n' "$WORK" >"$engine_dir/custom.sh"
printf '0' >"$WORK/reading"
$ENGINE init 3 "$WORK/clean" --verifier custom >/dev/null 2>&1
$ENGINE update >/dev/null 2>&1
printf '1' >"$WORK/reading"
out="$($ENGINE update 2>&1)"; rc=$?
chk "a custom verifier regression names the bound verifier" \
    "$rc/$(field 4)/$(printf '%s' "$out" | grep -c '^  measured: remaining 1  (verifier custom for ')" "0/RUNNING/1"

rm -f "$A"

printf '\n%s\n' "PASS=$pass FAIL=$fail"
[ "$fail" -eq 0 ] || exit 1
