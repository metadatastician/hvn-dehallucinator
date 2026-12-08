#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Plant two small modules and require the actual compiler to accept one and reject one.
set -euo pipefail
prover=${1:?expected idris2 or lean4}
repo=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
source_dir="verification/proofs/$prover"
mkdir -p "$work/$source_dir" "$work/scripts"
cp "$repo/scripts/check-proofs.sh" "$work/scripts/"
cd "$work"

case "$prover" in
    idris2)
        ext=idr
        diagnostic="^Error: .*FromString Nat"
        printf '%s\n' 'module Accept' 'n : Nat' 'n = 0' > "$source_dir/Accept.idr"
        printf '%s\n' 'module Reject' 'n : Nat' 'n = "wrong type"' > "$source_dir/Reject.idr"
        ;;
    lean4)
        ext=lean
        diagnostic="error: type mismatch"
        echo 'def n : Nat := 0' > "$source_dir/Accept.lean"
        echo 'def n : Nat := "wrong type"' > "$source_dir/Reject.lean"
        ;;
    *) echo 'expected idris2 or lean4' >&2; exit 2 ;;
esac

manifest="$source_dir/MANIFEST"
printf '%s|Accept.%s|gated|positive control\n%s|Reject.%s|quarantine|type error|%s\n' \
    "$source_dir" "$ext" "$source_dir" "$ext" "$diagnostic" > "$manifest"
bash scripts/check-proofs.sh "$prover"

# A real error from another cause cannot satisfy a named quarantine.
cp "$manifest" original.manifest
sed -i '/|quarantine|/s/|[^|]*$//' "$manifest"
rc=0
bash scripts/check-proofs.sh "$prover" > missing.log 2>&1 || rc=$?
[[ "$rc" == 1 ]]
grep -Fq 'compiler output differs from the recorded quarantine diagnostic' missing.log
cp original.manifest "$manifest"

sed -i '/|quarantine|/s/|[^|]*$/|never_a_real_compiler_diagnostic_29/' "$manifest"
rc=0
bash scripts/check-proofs.sh "$prover" > different.log 2>&1 || rc=$?
[[ "$rc" == 1 ]]
grep -Fq 'compiler output differs from the recorded quarantine diagnostic' different.log
cp original.manifest "$manifest"

# The same two compiler results must now produce two distinct refusals.
sed -i -e 's/|gated|positive/|quarantine|positive/' -e 's/|quarantine|type/|gated|type/' "$manifest"
rc=0
bash scripts/check-proofs.sh "$prover" > inverted.log 2>&1 || rc=$?
cat inverted.log
[[ "$rc" == 1 ]]
grep -Eq "Accept\\.$ext[[:space:]]+PASS -- UNEXPECTED" inverted.log
grep -Eq "Reject\\.$ext[[:space:]]+FAIL$" inverted.log
grep -Fq 'RESULT: FAIL (1 failure(s), 1 unexpected pass(es))' inverted.log
echo "PASS: $prover rejected the inverted classifications."
