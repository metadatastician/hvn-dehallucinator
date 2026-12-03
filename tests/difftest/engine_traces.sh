#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# engine_traces.sh <engine.hs> <out-file>
#
# Runs the REAL engine (compiled from <engine.hs>) over command sequences and
# records what it did. Every trace starts with `init 2`; then:
#   * all sequences of three tokens from the alphabet below (exhaustive);
#   * the same, but with a first token that sets the baseline to 1 or 3
#     (i1 i3 f1 f3), so that baselines 1, 2 and 3 are tried (a baseline of 0
#     is refused: `i0` and `f0` leave the state as it was);
#   * hand-written traces: the breaker at baselines 1, 2 and 3, regression,
#     refusal, demotion and recovery;
#   * traces from a hand-written 0-item state (0/0/0/RUNNING, no `init 2`):
#     `update` is refused there (exit 1, untouched; issue #61), `attempt` is
#     charged and can trip the breaker, and a reset leaves it;
#   * DIFF_RANDOM (default 300) seeded pseudo-random sequences of 14 tokens.
#
# Tokens:  i<n> init n | f<n> init-from, verifier counts n | ff init-from,
#          verifier fails | at attempt | u<n> update, verifier counts n |
#          uf update, verifier fails | un update, verifier prints -2 (no count) |
#          v<n> verify, verifier counts n | vf verify, verifier fails | st status
#          ix init 2 naming an unlisted verifier | fx init-from naming one (ADR 0004)
#          in init 2 with the needs-n verifier `claim` | fn init-from with it (refused) |
#          ue update, verifier echoes the wrong N | ve verify, the same (ADR 0004)
#
# The target is bound by the first token (`init 2 <target>`); every update and
# verify measures it. The exhaustive alphabet leaves out un and vf: un reaches
# the same model branch as uf, and both appear in the random and hand traces.
#
# Output, one line per trace:  tok tok ...|exit,total,completed,attempts,STATUS;...
# The verifier is a stub that prints the count in $HARVARD_ROOT/world, or exits 1
# when the file says `fail`: the harness, not the engine, controls the world.
set -euo pipefail
src="$1"; out="$2"
work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT
mkdir -p "$work/root/engine" "$work/root/state" "$work/target" "$work/o"
cp "$src" "$work/root/engine/Engine.hs"
cat > "$work/root/engine/verify_register.sh" <<'V'
#!/usr/bin/env bash
w="$(cat "$HARVARD_ROOT/world")"
[ "$w" = fail ] && { echo "stub verifier: told to fail" >&2; exit 1; }
# echo-wrong: a count of 0 against another N (ADR 0004 echo mismatch)
[ "$w" = echo-wrong ] && { echo "0 999"; exit 0; }
echo "$w${2:+ $2}"
V
chmod +x "$work/root/engine/verify_register.sh"
# One allowlisted name, declared needs-n, on the same stub (ADR 0004).
printf 'claim engine/verify_register.sh needs-n\n' > "$work/root/engine/verifiers.allow"
ghc -O0 -v0 -outputdir "$work/o" -o "$work/Engine" "$work/root/engine/Engine.hs"
export HARVARD_ROOT="$work/root"
root="$work/root"; T="$work/target"; E="$work/Engine"

ALPHABET=(i2 i0 f0 f2 ff at u0 u1 u2 u3 uf v1 st)
WEIGHTED=(i2 i0 i1 i3 ix fx in fn ue ve f0 f2 f1 f3 ff at at at at at u0 u0 u1 u2 u3 uf uf un v1 vf st)

run_token() { # run_token <token>; prints the exit code
  local t="$1" rc=0
  case "$t" in
    i[0-9]*) timeout 20 "$E" init "${t#i}" "$T" >/dev/null 2>&1 || rc=$? ;;
    f[0-9]*) echo "${t#f}" > "$root/world"; timeout 20 "$E" init-from "$T" >/dev/null 2>&1 || rc=$? ;;
    ff)      echo fail     > "$root/world"; timeout 20 "$E" init-from "$T" >/dev/null 2>&1 || rc=$? ;;
    ix)      timeout 20 "$E" init 2 "$T" --verifier nosuch >/dev/null 2>&1 || rc=$? ;;
    fx)      echo 2 > "$root/world"; timeout 20 "$E" init-from "$T" --verifier nosuch >/dev/null 2>&1 || rc=$? ;;
    in)      timeout 20 "$E" init 2 "$T" --verifier claim >/dev/null 2>&1 || rc=$? ;;
    fn)      echo 2 > "$root/world"; timeout 20 "$E" init-from "$T" --verifier claim >/dev/null 2>&1 || rc=$? ;;
    ue)      echo echo-wrong > "$root/world"; timeout 20 "$E" update >/dev/null 2>&1 || rc=$? ;;
    ve)      echo echo-wrong > "$root/world"; timeout 20 "$E" verify >/dev/null 2>&1 || rc=$? ;;
    at)      timeout 20 "$E" attempt >/dev/null 2>&1 || rc=$? ;;
    u[0-9]*) echo "${t#u}" > "$root/world"; timeout 20 "$E" update >/dev/null 2>&1 || rc=$? ;;
    uf)      echo fail     > "$root/world"; timeout 20 "$E" update >/dev/null 2>&1 || rc=$? ;;
    un)      echo -2       > "$root/world"; timeout 20 "$E" update >/dev/null 2>&1 || rc=$? ;;
    v[0-9]*) echo "${t#v}" > "$root/world"; timeout 20 "$E" verify >/dev/null 2>&1 || rc=$? ;;
    vf)      echo fail     > "$root/world"; timeout 20 "$E" verify >/dev/null 2>&1 || rc=$? ;;
    st)      timeout 20 "$E" status >/dev/null 2>&1 || rc=$? ;;
    *) echo "engine_traces: unknown token $t" >&2; exit 2 ;;
  esac
  echo "$rc"
}

trace() { trace_from i2 "$@"; }

# trace_from i2 <token>...: start with `init 2`. trace_from zero <token>...:
# start from a hand-written 0-item state, the models' start state
# (EngineCore: task 0 0 0 running; Engine.tla: Init with total = 0).
trace_from() {
  local from="$1"; shift
  local toks=("$@") obs="" rc L
  rm -f "$root/state/state.txt"
  if [ "$from" = i2 ]; then toks=("i2" "$@")
  else printf '0\n0\n0\nRUNNING\n%s\nrescript\n' "$T" > "$root/state/state.txt"; fi
  for t in "${toks[@]}"; do
    rc="$(run_token "$t")"
    mapfile -t L < "$root/state/state.txt"
    obs+="$rc,${L[0]},${L[1]},${L[2]},${L[3]};"
  done
  echo "${toks[*]}|${obs%;}" >> "$out"
}

: > "$out"
# 1. exhaustive, three tokens
for a in "${ALPHABET[@]}"; do for b in "${ALPHABET[@]}"; do for c in "${ALPHABET[@]}"; do
  trace "$a" "$b" "$c"
done; done; done
# 1b. exhaustive, three tokens, the first setting the baseline to 1 or 3
for a in i1 i3 f1 f3; do for b in "${ALPHABET[@]}"; do for c in "${ALPHABET[@]}"; do
  trace "$a" "$b" "$c"
done; done; done
# 2. hand-written: the breaker, regression, refusal, demotion and recovery
trace at at at at at at at at at at
trace i0 at at at at at at at at
trace u0 at at at at at at at at u0 i2 at u0
trace u0 u2 uf u0 uf at
trace f2 u0 uf uf u1 u0 at st v1
trace i0 u0 u0 u0 u0 u0 u0 u0 u0
# the breaker at baselines 1 and 3 (it trips on attempt total + 6)
trace i1 at at at at at at at at
trace f1 at at at at at at at at
trace i3 at at at at at at at at at at
trace f3 u1 at at at at at at at at at at i3 at
# a failed verify, and a negative count on update, in each status
trace vf u0 vf un vf
trace u1 un u0 un st vf
trace at at at at at at at at vf un vf
# 2b. from a hand-written 0-item state: update refused, attempt charged, the
# breaker at total 0, and the resets that leave it (issue #61)
trace_from zero u0 u1 uf un st v1 vf
trace_from zero at u0 at u3 st
trace_from zero i0 f0 u0 i2 u0
trace_from zero f0 ff u0 f2 u1 u0
trace_from zero at at at at at at u0 uf at i1 u0
# a baseline naming a verifier that is not on the allowlist is refused (ADR 0004)
trace ix u0
trace fx at u1
trace u0 ix u1 fx u0
trace_from zero ix fx u0
# declared arity and the echo check (ADR 0004)
trace in u1 u0 ue u0
trace fn u0
trace u0 ue ve u0 st
trace in fn ue at u0
# 3. seeded pseudo-random
seed=20261026; n="${DIFF_RANDOM:-300}"
for ((k = 0; k < n; k++)); do
  toks=()
  for ((j = 0; j < 14; j++)); do
    seed=$(( (seed * 1103515245 + 12345) % 2147483648 ))
    toks+=("${WEIGHTED[$(( (seed >> 8) % ${#WEIGHTED[@]} ))]}")
  done
  trace "${toks[@]}"
done
echo "engine_traces: $(wc -l < "$out") traces from $src" >&2
