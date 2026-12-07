#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# sandbox_engine_test.sh -- the ENGINE runs a verifier listed `sandboxed` through
# the sandbox backend named in engine/sandbox.conf (default bubblewrap, owner
# ruling 2026-12-07), never on the host (ADR 0004, decision 5). The backends
# themselves are checked property by property in tests/sandbox_test.sh; this
# suite checks the engine's side: the flag is honoured, the limits in
# sandbox.conf reach the backend, and an unusable backend refuses.
#
# Each property has a probe verifier that prints `<remaining> <N>` with
# remaining 1 when it can break isolation and 0 when it cannot. Listed
# `sandboxed`, every probe must read 0 (COMPLETE). The SAME probe listed
# without the flag must read 1 (not COMPLETE): that control shows the probe can
# fire on this machine, so a pass is not vacuous. Properties:
#   no network (only loopback in the sandbox), target read-only, engine root and
#   state not visible, home not visible, environment cleared, uid nobody.
# Limits: CPU time, address space and wall clock each stop a verifier that
# exceeds them (no count, exit 4). Refusals: a missing bubblewrap, or a bad
# sandbox.conf, refuses the binding (exit 1, state untouched) and gives no
# count at update (exit 4). A sandboxed copy of the shipped counter still
# counts correctly.
#
# Needs ghc and a bubblewrap that can start a sandbox (engine/sandbox/run-bwrap.sh
# --probe); a missing tool fails the run.
set -uo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." || exit 1
REPO="$PWD"
command -v ghc >/dev/null 2>&1 || { echo "FAIL: ghc not found; the sandbox test cannot be skipped." >&2; exit 1; }
bash "$PWD/engine/sandbox/run-bwrap.sh" --probe || { echo "FAIL: bubblewrap cannot start a sandbox here (apt-get install bubblewrap; on Ubuntu 24.04 also kernel.apparmor_restrict_unprivileged_userns=0); the test cannot be skipped." >&2; exit 1; }

W="$(mktemp -d)"; trap 'rm -rf "$W"' EXIT
pass=0; fail=0
ok()  { printf '  PASS  %s\n' "$1"; pass=$((pass + 1)); }
bad() { printf '  FAIL  %s\n' "$1"; fail=$((fail + 1)); }
chk() { [ "$2" = "$3" ] && ok "$1" || { bad "$1"; printf '        want=[%s]\n        got =[%s]\n' "$3" "$2"; }; }

mkdir -p "$W/o"
ghc -O0 -v0 -outputdir "$W/o" -o "$W/Engine" "$REPO/engine/Engine.hs" \
  || { echo "FAIL: engine/Engine.hs did not compile" >&2; exit 1; }
E="$W/Engine"

R="$W/root"; mkdir -p "$R/engine/sandbox" "$R/state"
cp "$REPO/engine/Engine.hs" "$REPO/engine/verify_register.sh" "$R/engine/"
cp "$REPO/engine/sandbox/run-bwrap.sh" "$REPO/engine/sandbox/run-sandboxed.sh" "$R/engine/sandbox/"
T="$W/target"; mkdir -p "$T/src"; printf 'x\n' > "$T/src/A.res"; printf 'y\n' > "$T/src/B.res"

probe() { # probe <name> <shell condition that holds when isolation is BROKEN>
  printf '#!/usr/bin/env bash\nif %s; then echo "1 $2"; else echo "0 $2"; fi\n' "$2" > "$R/engine/$1.sh"
}
probe net    '[ "$(awk '"'"'NR>2 && $1!="lo:"'"'"' /proc/net/dev | wc -l)" -gt 0 ]'
probe write  'touch "$1/written-by-verifier" 2>/dev/null'
probe state  "[ -e '$R/state/state.txt' ]"
probe home   "[ -e '$HOME' ] && [ '$HOME' != / ]"
probe env    '[ -n "${SANDBOX_CANARY:-}" ]'
probe uid    '[ "$(id -u)" != 65534 ]'
printf '#!/usr/bin/env bash\nwhile :; do :; done\n' > "$R/engine/spin.sh"
printf '#!/usr/bin/env bash\nsleep 30; echo "0 $2"\n' > "$R/engine/sleep.sh"
printf '#!/usr/bin/env bash\na=$(head -c 400000000 /dev/zero | tr "\\0" x) || exit 3\n[ "${#a}" -eq 400000000 ] || exit 3\necho "0 $2"\n' > "$R/engine/hog.sh"
cp "$REPO/engine/verify_register.sh" "$R/engine/count.sh"

{
  for p in net write state home env uid; do
    printf '%s engine/%s.sh sandboxed\nhost-%s engine/%s.sh\n' "$p" "$p" "$p" "$p"
  done
  printf 'spin engine/spin.sh sandboxed\nsleep engine/sleep.sh sandboxed\nhog engine/hog.sh sandboxed\nhost-hog engine/hog.sh\ncount engine/count.sh sandboxed\n'
} > "$R/engine/verifiers.allow"

# Every engine call is bounded from outside, so a broken sandbox (a CPU spin
# run on the host) fails this suite instead of hanging it.
run() { HARVARD_ROOT="$R" SANDBOX_CANARY=leaked timeout -k 2 45 "$E" "$@"; }
verdict() { # verdict <verifier>: bind it (init 1), update; print "<update-exit> <status>"
  run init 1 "$T" --verifier "$1" >/dev/null 2>&1 || { echo "init-refused"; return; }
  run update >/dev/null 2>&1; local rc=$?
  echo "$rc $(sed -n 4p "$R/state/state.txt")"
}

echo "== isolation: each probe reads 0 sandboxed, and 1 on the host (control) =="
for p in net write state home env uid; do
  chk "$p: isolated under the sandbox (COMPLETE)" "$(verdict "$p")" "0 COMPLETE"
  chk "$p: control, the same probe on the host fires (RUNNING)" "$(verdict "host-$p")" "0 RUNNING"
done
rm -f "$T/written-by-verifier"
run init 1 "$T" --verifier write >/dev/null 2>&1; run update >/dev/null 2>&1
chk "the target is unchanged after a sandboxed run" "$(ls "$T")" "src"

echo "== limits: each stops a verifier that exceeds it (no count, exit 4) =="
printf 'cpu-seconds 1\nwall-seconds 60\n' > "$R/engine/sandbox.conf"
s=$SECONDS; v="$(verdict spin)"; d=$((SECONDS - s))
chk "a CPU spin is stopped by cpu-seconds (exit 4, not COMPLETE)" "$v" "4 RUNNING"
[ "$d" -lt 30 ] && ok "  ... within seconds ($d s), not by the wall clock" || bad "  ... took $d s: the CPU limit did not act"
printf 'wall-seconds 2\n' > "$R/engine/sandbox.conf"
s=$SECONDS; v="$(verdict sleep)"; d=$((SECONDS - s))
chk "a sleeper is stopped by wall-seconds (exit 4)" "$v" "4 RUNNING"
[ "$d" -lt 20 ] && ok "  ... within seconds ($d s)" || bad "  ... took $d s: the wall limit did not act"
printf 'memory-mb 100\n' > "$R/engine/sandbox.conf"
chk "a 400 MB allocation is stopped by memory-mb 100 (exit 4)" "$(verdict hog)" "4 RUNNING"
chk "control: the same allocation on the host succeeds" "$(verdict host-hog)" "0 COMPLETE"
rm -f "$R/engine/sandbox.conf"

echo "== a sandboxed counter still counts =="
run init-from "$T" --verifier count >/dev/null 2>&1
chk "init-from with the sandboxed counter measures 2" "$(sed -n 1p "$R/state/state.txt")/$(sed -n 6p "$R/state/state.txt")" "2/count"
run update >/dev/null 2>&1
chk "update reads 2 remaining: RUNNING 0/2" "$(run status | awk '{print $1, $2}')" "RUNNING 0/2"

echo "== refusals: no bubblewrap, or a bad sandbox.conf =="
run init 1 "$T" --verifier count >/dev/null 2>&1; before="$(cat "$R/state/state.txt")"
printf 'bwrap /nonexistent/bwrap\n' > "$R/engine/sandbox.conf"
run init 3 "$T" --verifier count >/dev/null 2>&1
chk "binding a sandboxed verifier without bubblewrap is refused (exit 1)" "$?" "1"
chk "  ... and leaves the state untouched" "$(cat "$R/state/state.txt")" "$before"
run update >/dev/null 2>&1
chk "update through a bound sandboxed verifier without bubblewrap: no count (exit 4)" "$?" "4"
run init 3 "$T" >/dev/null 2>&1
chk "  ... while a host verifier (rescript) still binds" "$?" "0"
for conf in 'ro relative/dir' 'ro /' 'cpu-seconds 0' 'memory-mb lots' 'unknown 1' "ro $W/no-such-dir" 'backend docker' 'pkg $(touch x)' 'backend guix'; do
  printf '%s\n' "$conf" > "$R/engine/sandbox.conf"
  run init 3 "$T" --verifier count >/dev/null 2>&1
  chk "sandbox.conf '$conf' (malformed, or a backend that cannot start here) refuses the binding (exit 1)" "$?" "1"
done
rm -f "$R/engine/sandbox.conf"
printf 'twice engine/count.sh sandboxed sandboxed\n' >> "$R/engine/verifiers.allow"
run init 3 "$T" --verifier count >/dev/null 2>&1
chk "an allowlist flag given twice refuses every binding (exit 1)" "$?" "1"
sed -i '$d' "$R/engine/verifiers.allow"
printf 'both engine/count.sh sandboxed needs-n\n' >> "$R/engine/verifiers.allow"
run init 3 "$T" --verifier both >/dev/null 2>&1
chk "needs-n and sandboxed combine, in either order (binds)" "$?" "0"

printf '\nPASS=%s FAIL=%s\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
