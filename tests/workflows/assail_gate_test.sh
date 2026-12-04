#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Exercise the workflow entry point on the real scanner. The replay below
# deliberately injects broken transport, schema and policy evidence.
set -euo pipefail
unset GITHUB_OUTPUT GITHUB_STEP_SUMMARY
scanner=$(realpath -e -- "${1:?usage: assail_gate_test.sh PINNED_SCANNER}")
root=$(cd -- "$(dirname "$0")/../.." && pwd)
gate="$root/scripts/run-assail-gate.sh"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/input/.devcontainer" "$tmp/input/.github/workflows"
cp "$root/.devcontainer/devcontainer.json" "$tmp/input/.devcontainer/"
cp "$root/.github/workflows/container-build.yml" "$tmp/input/.github/workflows/"
pass=0
ok() { pass=$((pass + 1)); printf 'ok %s - %s\n' "$pass" "$1"; }
run() { bash "$gate" "$1" "$tmp/input" "$tmp/$2" >"$tmp/$2.log" 2>&1; }
reject() { if run "$1" "$2"; then echo "unexpected success: $2" >&2; exit 1; fi; }

run "$scanner" measured
jq -e '.status == "complete" and .analyzed_files == 2 and .candidate_files == 2' \
    "$tmp/measured/panic-attack-inventory.json" >/dev/null
ok 'genuine scanner analyzes the devcontainer and every container workflow run field'
reject "$scanner" measured
ok 'a previous report directory cannot stand in for new evidence'
reject "$tmp/missing-scanner" absent
test ! -f "$tmp/absent/panic-attack-findings.json"
ok 'missing executable blocks publication'

# A repository classification may annotate a finding. Its analyzed input must
# remain in the measured inventory, with the same content digest, and the
# annotated finding must remain in the published list.
printf '%s\n' 'module Historical where' '-- Previously used error "old"' 'value = 1' > "$tmp/input/Historical.hs"
run "$scanner" unclassified
jq -e 'any(.[]; .type == "PanicPath" and .file == "Historical.hs" and .suppressed == false)' \
    "$tmp/unclassified/panic-attack-findings.json" >/dev/null
printf '%s\n' '(assail-classifications (classification (file "Historical.hs") (category "PanicPath")))' \
    > "$tmp/input/.panic-attack-classifications.a2ml"
run "$scanner" classified
jq -e 'any(.[]; .type == "PanicPath" and .file == "Historical.hs" and .suppressed == true)' \
    "$tmp/classified/panic-attack-findings.json" >/dev/null
inventory='[.inputs[] | select(.status == "analyzed") | [.path,.content_blake3]]'
diff <(jq -c "$inventory" "$tmp/unclassified/panic-attack-inventory.json") \
     <(jq -c "$inventory" "$tmp/classified/panic-attack-inventory.json")
ok 'repository classification retains the finding and measured input digests'
rm -- "$tmp/input/Historical.hs" "$tmp/input/.panic-attack-classifications.a2ml"

printf '// JSONC only\n{}\n' > "$tmp/input/.devcontainer/devcontainer.json"
sed '/^    defaults:$/,+2d' "$root/.github/workflows/container-build.yml" > "$tmp/input/.github/workflows/container-build.yml"
printf 'main = putStrLn "hello"\n' > "$tmp/input/Main.hs"
reject "$scanner" partial
jq -e '.status == "partial" and .analyzed_files == 1 and
  ([.inputs[] | select(.status == "parse_error")] | length == 1) and
  ([.inputs[] | select(.status == "unsupported")] | length == 1)' "$tmp/partial/panic-attack-inventory.json" >/dev/null
ok 'real scanner rejects JSONC and an unresolved shell and preserves both gaps'

# Only the parser/policy controls use replay. No replay binary is installed.
export TEST_REPORT="$tmp/replay.json"
cat > "$tmp/replay" <<'SH'
#!/usr/bin/env bash
set -eu
[[ $1 == assail && $2 == --headless && $3 == --output-format && $4 == json && $5 == -o ]]
cp -- "$TEST_REPORT" "$6"
exit "${TEST_STATUS:-0}"
SH
chmod +x "$tmp/replay"
for mutation in '[]' '.schema_version="2.5"' '.program_path="wrong"' 'del(.weak_points)' \
  '.coverage.analyzed_files += 1' '.coverage.status="unknown"' \
  '.coverage.inputs[0].path="elsewhere"' '.coverage.inputs[0]=.coverage.inputs[1]' \
  '.coverage.inputs=[] | .coverage.candidate_files=0 | .coverage.analyzed_files=0' \
  '.weak_points=[{severity:"Severe",category:"test",description:"test"}]'; do
  jq "$mutation" "$tmp/measured/report.json" > "$TEST_REPORT"
  reject "$tmp/replay" "invalid-$pass"
  test ! -f "$tmp/invalid-$pass/panic-attack-findings.json"
  ok "rejects malformed contract ($mutation)"
done
for kind in empty malformed multiple; do
  case "$kind" in
    empty) : > "$TEST_REPORT" ;;
    malformed) printf '{' > "$TEST_REPORT" ;;
    multiple) cat "$tmp/measured/report.json" "$tmp/measured/report.json" > "$TEST_REPORT" ;;
  esac
  reject "$tmp/replay" "$kind"
  test ! -f "$tmp/$kind/panic-attack-findings.json"
  ok "rejects $kind report"
done
cp "$tmp/measured/report.json" "$TEST_REPORT"
TEST_STATUS=7 reject "$tmp/replay" crashed
test ! -f "$tmp/crashed/panic-attack-findings.json"
ok 'nonzero scanner exit blocks even when a report was written'
jq '.weak_points=[{category:"PolicyControl",severity:"Critical",description:"test\n::group::untrusted",file:"a,b",suppressed:true}]' \
    "$tmp/measured/report.json" > "$TEST_REPORT"
reject "$tmp/replay" critical
jq -e 'length == 1 and .[0].severity == "critical" and .[0].suppressed' "$tmp/critical/panic-attack-findings.json" >/dev/null
grep -q '^::error file=a%2Cb::\[panic-attack\] test%0A::group::untrusted$' "$tmp/critical.log"
ok 'critical stays visible and blocks despite suppression; workflow annotation data is escaped'
printf '1..%s\n' "$pass"
