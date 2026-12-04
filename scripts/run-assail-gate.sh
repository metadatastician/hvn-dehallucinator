#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Run a static scan in a fresh directory. Publish findings only after validating
# the actual report, even when the coverage or critical-finding policy blocks.
set -euo pipefail
[[ $# == 3 ]] || { echo "usage: $0 SCANNER TARGET NEW-OUTPUT-DIRECTORY" >&2; exit 2; }
scanner=$(realpath -e -- "$1")
target=$(realpath -e -- "$2")
filter=$(realpath -- "$(dirname "$0")/assail-findings.jq")
mkdir -m 700 -- "$3"
cd -- "$3"
"$scanner" assail --headless --output-format json -o report.json "$target"
jq -es --arg target "$target" -f "$filter" report.json > normalized.tmp
mv normalized.tmp panic-attack-findings.json
jq '.coverage' report.json > panic-attack-inventory.json

jq -r '
  def esc: gsub("%"; "%25") | gsub("\r"; "%0D") | gsub("\n"; "%0A");
  def prop: esc | gsub(":"; "%3A") | gsub(","; "%2C");
  .[] |
  (if .severity == "critical" or .severity == "high" then "error" else "warning" end) as $level |
  (if .file then " file=" + (.file | prop) + (if .line then ",line=" + (.line | tostring) else "" end) else "" end) as $at |
  "::" + $level + $at + "::[panic-attack] " + (.reason | esc)
' panic-attack-findings.json

if [[ -n ${GITHUB_OUTPUT:-} ]]; then echo "valid=true" >> "$GITHUB_OUTPUT"; fi
{
  jq -r '"Static assail coverage: " + .status + " (" + (.analyzed_files|tostring) + "/" + (.candidate_files|tostring) + " candidate files)."' panic-attack-inventory.json
  jq -r '. as $all | ["Critical", "High", "Medium", "Low"][] as $s |
    $s + ": " + ([$all[] | select(.severity == ($s|ascii_downcase))] | length | tostring)' panic-attack-findings.json
} | tee -a "${GITHUB_STEP_SUMMARY:-/dev/null}"
# Preserve all reported criticals, including any labelled as suppressed in repo
# configuration. A PR cannot silently grant itself a critical-finding waiver.
jq -e '.status == "complete"' panic-attack-inventory.json >/dev/null
jq -e 'all(.[]; .severity != "critical")' panic-attack-findings.json >/dev/null
