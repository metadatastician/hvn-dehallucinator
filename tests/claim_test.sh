#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# claim_test.sh -- the tool CATCHES a false claim, and stays silent on a true
# one, through the real engine (engine/Engine.hs, unmodified) and a REAL
# verifier, never the difftest stub.
#
# A claim is set as the baseline (`init N <target>`: the claimant says N items
# are done) and judged by `update`, which runs the verifier the engine root
# holds. Each claim has a firing fixture (the claim is false: the check must
# fire, status not COMPLETE) and a silence fixture (the claim is true: COMPLETE).
#
#   1. Shipped verifier, engine/verify_register.sh: "all 3 ReScript files are
#      ported". False on a tree where one survives; true on a clean tree.
#   2. Claim verifier, tests/claims/cargo_claim_verifier.sh, which runs the
#      target's `cargo test` and counts passes: "4 cases passed". False when
#      one of the 4 fails, false when only 4 exist but 6 are claimed, and
#      unmeasured (exit 4) when the crate does not build; true when 4 pass.
#   3. The test can fail: rerun every firing fixture with a verifier that
#      takes the claim as given (prints 0, as the original engine took a typed
#      0). The same firing check must then report the claim as accepted. A
#      check that passes against a lying verifier proves nothing.
#
# Needs ghc and cargo; a missing tool fails the run, it is never skipped.
set -uo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
REPO="$PWD"
for tool in ghc cargo; do
  command -v "$tool" >/dev/null 2>&1 || { echo "FAIL: $tool not found; the claim test cannot be skipped." >&2; exit 1; }
done

W="$(mktemp -d)"; trap 'rm -rf "$W"' EXIT
pass=0; fail=0
ok()  { printf '  PASS  %s\n' "$1"; pass=$((pass + 1)); }
bad() { printf '  FAIL  %s\n' "$1"; fail=$((fail + 1)); }
chk() { [ "$2" = "$3" ] && ok "$1" || { bad "$1"; printf '        want=[%s]\n        got =[%s]\n' "$3" "$2"; }; }

# Compile the engine once; the root decides which verifier it runs.
mkdir -p "$W/o"
ghc -O0 -v0 -outputdir "$W/o" -o "$W/Engine" "$REPO/engine/Engine.hs" \
  || { echo "FAIL: engine/Engine.hs did not compile" >&2; exit 1; }

root_with() { # root_with <name> <verifier-script>: a fresh engine root
  local r="$W/root-$1"; rm -rf "$r"; mkdir -p "$r/engine" "$r/state"
  cp "$REPO/engine/Engine.hs" "$r/engine/"
  cp "$2" "$r/engine/verify_register.sh"; chmod +x "$r/engine/verify_register.sh"
  echo "$r"
}
claim_root() {
  local r
  r=$(root_with "$1" "$REPO/engine/verify_register.sh")
  cp "$2" "$r/engine/claim.sh"
  printf 'claim engine/claim.sh needs-n\n' >"$r/engine/verifiers.allow"
  echo "$r"
}
# judge <root> <claimed-N> <target>: set the claim as the baseline, then let
# the engine measure it. Prints "<update-exit> <status> <completed>/<total>".
judge() {
  local r="$1" rc
  HARVARD_ROOT="$r" "$W/Engine" init "$2" "$3" --verifier "${4:-rescript}" >/dev/null 2>&1 || { echo "init-failed"; return; }
  HARVARD_ROOT="$r" "$W/Engine" update >"$W/update.log" 2>&1; rc=$?
  awk -v rc="$rc" 'NR==1 { print rc, $1, $2 }' <(HARVARD_ROOT="$r" "$W/Engine" status)
}
fires()    { case "$1" in *" COMPLETE "*) return 1 ;; *) return 0 ;; esac; }   # not COMPLETE
silent()   { case "$1" in "0 COMPLETE "*) return 0 ;; *) return 1 ;; esac; }

# ---------------------------------------------------------------- fixtures --
mkdir -p "$W/rescript-false/src" "$W/rescript-true/src"
printf 'let x = 1\n' > "$W/rescript-false/src/Left.res"       # one file not ported
printf 'module A;\n' > "$W/rescript-false/src/A.affine"
printf 'module A;\n' > "$W/rescript-true/src/A.affine"
# The crates ship as Cargo.fixture.toml (so no repo-wide Rust gate builds the
# deliberately broken one); each is copied to a scratch crate with a Cargo.toml.
C="$W/crates"
for f in "$REPO"/tests/claims/fixtures/*/; do
  n="$(basename "$f")"; mkdir -p "$C/$n"; cp -a "$f." "$C/$n/"
  mv "$C/$n/Cargo.fixture.toml" "$C/$n/Cargo.toml"
done
before="$(cd "$C" && find . -type f | sort | xargs sha256sum)"
RS_SHIPPED="$(root_with shipped "$REPO/engine/verify_register.sh")"
RS_CARGO="$(claim_root cargo "$REPO/tests/claims/cargo_claim_verifier.sh")"

echo "== 1. shipped verifier (engine/verify_register.sh): \"all 3 ReScript files ported\" =="
v="$(judge "$RS_SHIPPED" 3 "$W/rescript-false")"
chk "firing: one file survives -> RUNNING 2/3, update exit 0" "$v" "0 RUNNING 2/3"
fires "$v" && ok "firing: the false claim is not COMPLETE" || bad "firing: the false claim reached COMPLETE"
chk "firing: verify reports the 1 unported file" "$(HARVARD_ROOT="$RS_SHIPPED" "$W/Engine" verify 2>/dev/null)" "1"
v="$(judge "$RS_SHIPPED" 3 "$W/rescript-true")"
chk "silence: clean tree -> COMPLETE 3/3, update exit 0" "$v" "0 COMPLETE 3/3"
silent "$v" && ok "silence: the true claim is COMPLETE" || bad "silence: the true claim was not COMPLETE"

echo "== 2. claim verifier (cargo test): \"4 cases passed\" =="
v="$(judge "$RS_CARGO" 4 "$C/suite-fails-one" claim)"
chk "firing: 3 passed, 1 failed -> RUNNING 3/4, update exit 0" "$v" "0 RUNNING 3/4"
fires "$v" && ok "firing: the false claim is not COMPLETE" || bad "firing: the false claim reached COMPLETE"
chk "firing: verify reports 1 claimed case unconfirmed" "$(HARVARD_ROOT="$RS_CARGO" "$W/Engine" verify 2>/dev/null)" "1"
chk "firing: a direct run of the verifier shows the suite ran (3 passed, 1 failed)" \
  "$(bash "$RS_CARGO/engine/claim.sh" "$C/suite-fails-one" 4 2>&1 >/dev/null)" "cargo_claim_verifier: claimed 4, passed 3, failed 1"
v="$(judge "$RS_CARGO" 6 "$C/suite-passes" claim)"
chk "firing: 6 claimed, 4 exist and pass -> RUNNING 4/6" "$v" "0 RUNNING 4/6"
fires "$v" && ok "firing: the overclaimed count is not COMPLETE" || bad "firing: the overclaimed count reached COMPLETE"
v="$(judge "$RS_CARGO" 4 "$C/suite-does-not-build" claim)"
chk "firing: the crate does not build -> unmeasured, update exit 4, RUNNING 0/4" "$v" "4 RUNNING 0/4"
fires "$v" && ok "firing: a claim with no run under it is not COMPLETE" || bad "firing: an unmeasured claim reached COMPLETE"
v="$(judge "$RS_CARGO" 4 "$C/suite-passes" claim)"
chk "silence: 4 passed, 0 failed -> COMPLETE 4/4, update exit 0" "$v" "0 COMPLETE 4/4"
silent "$v" && ok "silence: the true claim is COMPLETE" || bad "silence: the true claim was not COMPLETE"
chk "the verifier left every target unchanged (same files, same bytes)" \
  "$(cd "$C" && find . -type f | sort | xargs sha256sum)" "$before"

echo "== 3. the test can fail: the same firing checks against a verifier that trusts the claim =="
printf '#!/usr/bin/env bash\necho 0 "$2"\n' > "$W/trusting.sh"
RS_TRUST="$(root_with trusting "$W/trusting.sh")"
for case in "3 $W/rescript-false" "4 $C/suite-fails-one" "6 $C/suite-passes" "4 $C/suite-does-not-build"; do
  set -- $case
  v="$(judge "$RS_TRUST" "$1" "$2")"
  if fires "$v"; then bad "a trusting verifier did not reach COMPLETE on $(basename "$2") ($v): the firing check cannot be told apart"
  else ok "the firing check reports $(basename "$2") ($v) as a missed false claim"; fi
done

# A verifier bug the fixtures must expose: count failed cases as passed.
sed 's/if (\$(i+1) ~ \/^failed;?\$\/) f += \$i/if (\$(i+1) ~ \/^failed;?\$\/) p += \$i/' \
  "$REPO/tests/claims/cargo_claim_verifier.sh" > "$W/miscount.sh"
if cmp -s "$REPO/tests/claims/cargo_claim_verifier.sh" "$W/miscount.sh"; then bad "verifier mutant changed nothing (stale sed)"
else
  v="$(judge "$(claim_root miscount "$W/miscount.sh")" 4 "$C/suite-fails-one" claim)"
  if fires "$v"; then bad "a verifier counting failures as passes did not reach COMPLETE ($v)"
  else ok "the firing fixture exposes a verifier that counts failures as passes ($v)"; fi
fi

printf '\nPASS=%s FAIL=%s\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
