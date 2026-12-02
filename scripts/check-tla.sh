#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# check-tla.sh — the TLA+ gate for the engine model (HD-1, re-derived 2026-10-14).
#
#   1. TLC (tla2tools.jar) is fetched at a pinned release into _build/tools and
#      its SHA-256 checked; a mismatch deletes the jar and fails, never runs it;
#   2. Engine.cfg — the engine as it is — must model-check with no error:
#      TypeOK, Guarantee, MeasuresTheTarget, GuaranteeBound, Budget,
#      CompletedBounded and CompleteNeedsTotal as invariants, CompleteOnlyFromZeroCount and
#      StopTerminal as properties;
#   3. Original.cfg — the same model plus the root-commit engine's
#      caller-asserted `update <remaining>` — must FAIL with Guarantee
#      violated. That is the Incident as a counterexample, and the negative
#      control: a gate whose model cannot fail is not checking anything;
#   4. OtherTarget.cfg — the model plus `update <dir>` on a directory the
#      caller chose (the engine before 2026-11-09) — must FAIL with
#      GuaranteeBound violated: a real measured zero, but not the bound
#      target's. Guarantee alone does not see it.
#
# Needs java and curl (or a jar already in _build/tools). Exit 0 only when
# all three hold.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
ROOT="$PWD"

# v1.7.4 is a stable release; its asset never changes, so the hash below can
# hold. v1.8.0 was pinned until 2026-10-19, but it is the rolling pre-release:
# its tla2tools.jar is rebuilt in place, and the upstream rebuild broke this
# pin (sha256 0f56d6a8… became 15d103b7…). The check refused the new jar,
# as it should.
TLA_VERSION=v1.7.4
TLA_SHA256=936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88
jar="_build/tools/tla2tools-$TLA_VERSION.jar"
spec_dir=verification/proofs/tlaplus

JAVA="${JAVA:-java}"   # the pinned runtime in CI (scripts/assert-toolchain.sh java)
command -v "$JAVA" >/dev/null 2>&1 || { echo "FAIL: $JAVA not found; the TLA+ gate cannot be skipped." >&2; exit 1; }

if [ ! -f "$jar" ]; then
  mkdir -p _build/tools
  curl -sSfL --retry 3 -o "$jar.part" \
    "https://github.com/tlaplus/tlaplus/releases/download/$TLA_VERSION/tla2tools.jar"
  mv "$jar.part" "$jar"
fi
if ! echo "$TLA_SHA256  $jar" | sha256sum -c --status -; then
  rm -f "$jar"
  echo "FAIL: $jar does not match the pinned SHA-256; removed, not run." >&2
  exit 1
fi
echo "tla2tools $TLA_VERSION @ sha256:$TLA_SHA256"

meta="$(mktemp -d)"
trap 'rm -rf "$meta"' EXIT
# tlc <config> <log>: model-check Engine.tla under <config> with one worker,
# overwrite <log> with TLC's stdout and stderr, and print the command's exit
# code rather than returning it as this function's exit status. <config> is
# relative to verification/proofs/tlaplus; a relative <log> is resolved from
# the repository root. The caller decides what that code means: 0 for
# Engine.cfg, a violation for Original.cfg.
tlc() {
  set +e
  (cd "$spec_dir" && "$JAVA" -XX:+UseParallelGC -cp "$ROOT/$jar" tlc2.TLC \
     -config "$1" -workers 1 -metadir "$meta/$1" Engine.tla) >"$2" 2>&1
  echo $?
  set -e
}

echo
echo "=== Engine.cfg: the engine as it is ==="
log="$meta/engine.log"; rc="$(tlc Engine.cfg "$log")"
grep -E 'states generated|depth of the complete' "$log" | sed 's/^/  /'
if [ "$rc" -ne 0 ] || ! grep -q 'Model checking completed. No error has been found.' "$log"; then
  cat "$log"
  echo "FAIL: TLC found an error in the engine model (exit $rc)" >&2
  exit 1
fi
echo "  PASS: no error found"

echo
echo "=== Original.cfg: the root-commit engine (negative control) ==="
log="$meta/original.log"; rc="$(tlc Original.cfg "$log")"
if [ "$rc" -eq 0 ] || ! grep -q 'Invariant Guarantee is violated' "$log"; then
  cat "$log"
  echo "FAIL: the original engine was not refuted; the model cannot tell the engines apart" >&2
  exit 1
fi
sed -n '/The behavior up to this point is:/,/^$/p;/UpdateAsserted/,/^$/p' "$log" | sed 's/^/  /' | head -24
echo "  PASS: Guarantee violated, as it must be"

echo
echo "=== OtherTarget.cfg: update measuring a caller-chosen directory (negative control) ==="
log="$meta/othertarget.log"; rc="$(tlc OtherTarget.cfg "$log")"
if [ "$rc" -eq 0 ] || ! grep -q 'Invariant GuaranteeBound is violated' "$log"; then
  cat "$log"
  echo "FAIL: the caller-chosen target was not refuted; the model cannot see which directory was measured" >&2
  exit 1
fi
sed -n '/The behavior up to this point is:/,/^$/p;/UpdateOtherTarget/,/^$/p' "$log" | sed 's/^/  /' | head -24
echo "  PASS: GuaranteeBound violated, as it must be"

echo
echo "=== ZeroUpdate.cfg: update on a 0-item state (negative control, issue #61) ==="
log="$meta/zeroupdate.log"; rc="$(tlc ZeroUpdate.cfg "$log")"
if [ "$rc" -eq 0 ] || ! grep -q 'Invariant CompleteNeedsTotal is violated' "$log"; then
  cat "$log"
  echo "FAIL: an update on a 0-item state was not refuted; the model cannot see the zero-baseline guard" >&2
  exit 1
fi
sed -n '/The behavior up to this point is:/,/^$/p;/UpdateMeasured/,/^$/p' "$log" | sed 's/^/  /' | head -24
echo "  PASS: CompleteNeedsTotal violated, as it must be"
echo
echo "RESULT: PASS -- engine model checked; original engine, caller-chosen target and 0-item update refuted"
