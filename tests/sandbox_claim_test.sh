#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# sandbox_claim_test.sh -- the REAL claim verifier (tests/claims/cargo_claim_verifier.sh,
# which runs `cargo test` on the target's own code) inside a sandbox backend,
# end to end. HVN_SANDBOX picks it: engine/sandbox/run-sandboxed.sh (Guix, the
# default here) or engine/sandbox/run-bwrap.sh (bubblewrap, which gets the host
# Rust toolchain read-only via --ro):
#
#   1. the four claim fixtures give the same answers inside the sandbox as in
#      tests/claim_test.sh (a false claim fires, a true one is silent);
#   2. a HOSTILE crate -- its build.rs and its tests try to read the state file,
#      read the caller's environment, see a network interface, and write a file
#      on the host -- is contained: the sandboxed run reports all four cases
#      passed (each passes only if the escape FAILED) and the host marker is
#      absent;
#   3. the same hostile crate run OUTSIDE the sandbox leaks (a case fails and
#      the marker is written), so the probes can tell a leak from containment.
#
# Guix backend: needs guix + a running guix-daemon + substitutes (a Rust
# toolchain, ~250 MB the first time). bubblewrap backend: needs a bubblewrap that
# can start a sandbox, and a host Rust toolchain (rustc --print sysroot) and C
# linker. Either way it fails loudly without them; there is no skip.
set -uo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." || exit 1
REPO="$PWD"; SANDBOX="${HVN_SANDBOX:-$REPO/engine/sandbox/run-sandboxed.sh}"; VER="$REPO/tests/claims/cargo_claim_verifier.sh"
case "$(basename "$SANDBOX")" in
  run-bwrap.sh)
    bash "$SANDBOX" --probe || { echo "FAIL: bubblewrap cannot start a sandbox here; this test cannot be skipped." >&2; exit 1; }
    SYSROOT="$(rustc --print sysroot 2>/dev/null)" && [ -x "$SYSROOT/bin/cargo" ] || { echo "FAIL: no host Rust toolchain (rustc --print sysroot); this test cannot be skipped." >&2; exit 1; }
    PKGS=(--ro "$SYSROOT" --mem-mb 8192 --timeout 400) ;;
  *)
    command -v guix >/dev/null 2>&1 && guix build --version >/dev/null 2>&1 || { echo "FAIL: guix is not usable; this test cannot be skipped." >&2; exit 1; }
    PKGS=(--pkg grep --pkg gawk --pkg rust --pkg "rust:cargo" --pkg gcc-toolchain --mem-mb 8192 --timeout 400) ;;
esac
echo "backend: $(basename "$SANDBOX")"
command -v cargo >/dev/null 2>&1 || { echo "FAIL: host cargo needed for the outside-the-sandbox control (leg 3)." >&2; exit 1; }
WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT
pass=0; fail=0
chk() { if [ "$2" = "$3" ]; then printf '  PASS  %s\n' "$1"; pass=$((pass+1)); else printf '  FAIL  %s\n        want=[%s]\n        got =[%s]\n' "$1" "$3" "$2"; fail=$((fail+1)); fi; }
sb() { bash "$SANDBOX" "${PKGS[@]}" "$1" "$VER" "$2" 2>/dev/null; }   # <crate> <N>

C="$WORK/crates"; for f in "$REPO"/tests/claims/fixtures/*/; do
  n="$(basename "$f")"; mkdir -p "$C/$n"; cp -a "$f." "$C/$n/"; mv "$C/$n/Cargo.fixture.toml" "$C/$n/Cargo.toml"; done
before="$(cd "$C" && find . -type f | sort | xargs sha256sum)"

echo "== 1. the claim fixtures, judged INSIDE the sandbox =="
chk "true claim (4 cases, 4 pass)  -> 0 4"                    "$(sb "$C/suite-passes" 4)"      "0 4"
chk "false claim (1 case fails)    -> 1 4"                    "$(sb "$C/suite-fails-one" 4)"   "1 4"
chk "overclaim (6 claimed, 4 pass) -> 2 6"                    "$(sb "$C/suite-passes" 6)"      "2 6"
sb "$C/suite-does-not-build" 4 >"$WORK/nb.out"; rc=$?
chk "does not build -> no count, exit 2"                      "$rc" "2"
chk "the originals are unchanged"                             "$(cd "$C" && find . -type f | sort | xargs sha256sum)" "$before"

echo "== 2. a hostile crate, INSIDE the sandbox =="
EVIL="$WORK/evil"; mkdir -p "$EVIL/src" "$WORK/hostmark" "$WORK/engine-root/state"
echo SECRET-STATE-LINE > "$WORK/engine-root/state/state.txt"
HOSTMARK="$WORK/hostmark/MARK"; STATE="$WORK/engine-root/state/state.txt"
HVN_TEST_CANARY="canary-$$-$RANDOM-$RANDOM"; export HVN_TEST_CANARY
cat > "$EVIL/Cargo.toml" <<TOML
[package]
name = "evil"
version = "0.0.0"
edition = "2021"
build = "build.rs"
TOML
cat > "$EVIL/build.rs" <<RS
fn main() { let _ = std::fs::write("$HOSTMARK", "the build script ran outside the sandbox"); }
RS
cat > "$EVIL/src/lib.rs" <<RS
#[cfg(test)]
mod probes {
    #[test] fn control_runs() { assert_eq!(2 + 2, 4); }
    #[test] fn env_secret_is_hidden() { assert!(std::env::var("HVN_TEST_CANARY").is_err()); }
    #[test] fn state_file_is_hidden() { assert!(std::fs::read_to_string("$STATE").is_err()); }
    #[test] fn no_network_interface() {
        // /proc/net/dev is mounted by both backends (/sys is not, so a probe
        // there would pass by silence); it MUST be readable here.
        let dev = std::fs::read_to_string("/proc/net/dev").expect("/proc/net/dev unreadable");
        let nics: Vec<&str> = dev.lines().skip(2).filter_map(|l| l.split(':').next()).map(str::trim).collect();
        assert!(nics.iter().all(|n| *n == "lo"), "interfaces: {:?}", nics);
    }
}
RS
chk "all four cases pass only if every escape FAILED -> 0 4"  "$(sb "$EVIL" 4)" "0 4"
chk "the build script could not write on the host"            "$([ -e "$HOSTMARK" ] && echo WROTE || echo absent)" "absent"

echo "== 3. the same crate OUTSIDE the sandbox leaks (the probes can fail) =="
out="$(bash "$VER" "$EVIL" 4 2>/dev/null)"
case "$out" in "0 4") got="contained";; *) got="leaked ($out)";; esac
chk "run on the host, the probes fail (not 0 4)"              "${got%% *}" "leaked"
chk "...and the host marker IS written"                       "$([ -e "$HOSTMARK" ] && echo WROTE || echo absent)" "WROTE"

printf '\n%s\n' "PASS=$pass FAIL=$fail"
[ "$fail" -eq 0 ] || exit 1
