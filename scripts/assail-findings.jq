# SPDX-License-Identifier: MPL-2.0
# Read exactly one assail 2.6 report from the invocation's private output file.
def nonempty: type == "string" and length > 0;
def nat: type == "number" and . >= 0 and . == floor;
def valid_inventory:
  .mode == "static_assail" and (.inputs | type == "array") and
  (.inputs | length == (unique_by([.path, .path_bytes_hex]) | length)) and
  (.analyzed_files | nat and . > 0) and (.candidate_files | nat) and
  (.analyzed_files == ([.inputs[] | select(.status == "analyzed")] | length)) and
  (.candidate_files == ([.inputs[] | select(.kind == "file" and .status != "excluded")] | length)) and
  all(.inputs[]; (.status | nonempty) and (.path | nonempty and (. == $target or startswith($target + "/"))) and
    (if .status == "analyzed" then .kind == "file" and (.content_blake3 | type == "string" and test("^[0-9a-f]{64}$")) else true end)) and
  (.status == (if all(.inputs[]; .status == "analyzed" or .status == "excluded") then "complete" else "partial" end));
def valid_finding:
  type == "object" and (.category | nonempty) and (.description | nonempty) and
  (.severity | IN("Critical", "High", "Medium", "Low")) and
  (.file == null or (.file | nonempty)) and (.line == null or (.line | nat and . > 0)) and
  ((has("suppressed") | not) or (.suppressed | type == "boolean"));
if length != 1 then error("expected exactly one assail report") else .[0] end |
if .schema_version != "2.6" or .program_path != $target or (.coverage | valid_inventory | not) then
  error("incompatible, wrong-target or unmeasured assail report")
elif (.weak_points | type != "array") or (all(.weak_points[]; valid_finding) | not) then
  error("missing or malformed assail weak points")
else .weak_points | map({type: .category, reason: .description, file, line,
  severity: (.severity | ascii_downcase), suppressed: (.suppressed // false)})
end
