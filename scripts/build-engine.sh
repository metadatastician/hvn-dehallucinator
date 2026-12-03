#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
case ${1:-} in
    debug) optimization=-O0 ;;
    release) optimization=-O2 ;;
    *) echo 'usage: bash scripts/build-engine.sh {debug|release} [GHC arguments...]' >&2; exit 2 ;;
esac
out="target/hvn/$1"
shift
mkdir -p "$out/obj"
ghc "$optimization" "$@" -outputdir "$out/obj" engine/Engine.hs -o "$out/Engine"
test -x "$out/Engine"
