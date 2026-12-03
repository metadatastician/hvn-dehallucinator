#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
set -euo pipefail
check="$(git rev-parse --show-toplevel)/scripts/check-codeql-languages.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
git -C "$tmp" init -q
cd "$tmp"
mkdir -p .github/workflows lib/proofs scripts
workflow=.github/workflows/codeql.yml
cat > "$workflow" <<'YAML'
jobs:
  analyze:
    strategy:
      matrix:
        include:
          - language: actions
          - language: javascript-typescript
          - language: rust
YAML
touch lib/proofs/example.v scripts/tool.rs scripts/check.js Cargo.toml
git add .
reject() {
    if bash "$check" > actual.log 2>&1; then
        echo "FAIL: accepted $1" >&2
        exit 1
    fi
    grep -Fq -- "$2" actual.log || { cat actual.log >&2; exit 1; }
    echo "ok - $1"
}
bash "$check"
echo 'ok - tracked Rust and JavaScript outside src, and a Rocq proof under lib'
touch lib/proofs/stray.py
git add lib/proofs/stray.py
reject 'unexpected Python source' 'Unexpected Python source'
git rm -q -f lib/proofs/stray.py
git rm -q -f Cargo.toml
reject 'missing Rust project model' 'Rust CodeQL needs'
touch Cargo.toml
git add Cargo.toml
sed -i '/language: rust/d' "$workflow"
reject 'missing Rust extraction' 'CodeQL matrix differs'
printf '          - language: rust\n          - language: python\n' >> "$workflow"
reject 'stale Python extraction' 'CodeQL matrix differs'
