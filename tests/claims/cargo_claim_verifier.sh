#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# cargo_claim_verifier.sh <target> -- a REAL verifier for a claim of the form
# "N cases passed" about a Rust crate. It is the smallest one that serves
# tests/claim_test.sh; its final shape waits on the owner's scope decision
# (PR #60, options A/B/C), so it is not installed as engine/verify_register.sh.
#
# Installed in an engine root in place of engine/verify_register.sh (the
# engine runs whatever verifier its root holds; the caller of `update` cannot
# choose it). The claim is the baseline: `init N <target>` records N, the
# number of cases the claimant says passed. This script then RUNS the target's
# own test command (`cargo test`, fixed here, not taken from the target) and
# prints the claimed cases it could not confirm:
#
#     remaining = max(N - passed, failed)      (N - passed floored at 0)
#
# so COMPLETE (remaining 0) means: at least N cases ran and passed, and none
# failed. A failing case counts once, whether it is one of the N or extra. A false claim leaves remaining > 0, so the engine writes RUNNING.
#
# No count (exit 2, so the engine reports unmeasured, exit 4) when the state
# has no baseline, the crate does not build, or cargo prints no test result.
#
# Trust: `cargo test` runs the target's code (build scripts and tests). Run it
# only on targets you would build anyway, or in a sandbox; that is part of the
# open scope question, not settled here.
set -uo pipefail

target="${1:-}"
[ -n "$target" ] && [ -f "$target/Cargo.toml" ] || {
  echo "cargo_claim_verifier: no Cargo.toml in target: $target" >&2; exit 2; }

# The baseline the engine recorded (line 1 of its state file): the claimed N.
state="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)/state/state.txt"
claimed="$(sed -n 1p "$state" 2>/dev/null)"
[[ "$claimed" =~ ^[0-9]+$ ]] || {
  echo "cargo_claim_verifier: no baseline (claimed count) in $state" >&2; exit 2; }

scratch="$(mktemp -d)"; trap 'rm -rf "$scratch"' EXIT
# Measure a copy: cargo writes Cargo.lock and build output, and a verifier
# must not change the target it measures.
cp -a "$target/." "$scratch/src"
CARGO_TARGET_DIR="$scratch/target" timeout 600 \
  cargo test --offline --color never --no-fail-fast \
    --manifest-path "$scratch/src/Cargo.toml" >"$scratch/out" 2>&1
rc=$?
# 0: all passed; 101: tests ran and some failed, or the build failed.
case "$rc" in 0|101) ;; *) echo "cargo_claim_verifier: cargo test exited $rc" >&2; exit 2 ;; esac
if grep -q '^error: could not compile' "$scratch/out"; then
  echo "cargo_claim_verifier: the target does not build; no case ran" >&2; exit 2
fi

# Sum every `test result:` line (unit, integration and doc tests).
read -r results passed failed < <(awk '
  /^test result: / { n++
    for (i = 1; i <= NF; i++) { if ($(i+1) ~ /^passed;?$/) p += $i; if ($(i+1) ~ /^failed;?$/) f += $i } }
  END { print n + 0, p + 0, f + 0 }' "$scratch/out")
[ "$results" -gt 0 ] || { echo "cargo_claim_verifier: cargo printed no test result" >&2; exit 2; }

missing=$(( claimed > passed ? claimed - passed : 0 ))
echo "cargo_claim_verifier: claimed $claimed, passed $passed, failed $failed" >&2
echo $(( missing > failed ? missing : failed ))
