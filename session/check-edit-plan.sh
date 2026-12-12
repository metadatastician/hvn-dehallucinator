#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
# Validate the work plan before the session dispatcher records a change checkpoint.
set -euo pipefail

repo=$(cd -- "${1:?target checkout required}" && pwd -P)
root=$(git -C "$repo" rev-parse --show-toplevel)
[[ "$repo" == "$(cd -- "$root" && pwd -P)" ]] || { echo "edit-plan: expected the repository root" >&2; exit 1; }
head=$(git -C "$repo" rev-parse --verify HEAD)
session="$repo/.session"
plan="$session/PLAN.json"
for entry in "$session" "$plan" "$session/LAST-CANONICAL-COMMAND.md" "$session/local-hooks.log"; do
  if [[ -L "$entry" ]]; then
    echo "edit-plan: session paths must not be symlinks: $entry" >&2
    exit 1
  fi
done
[[ -f "$plan" ]] || { echo "edit-plan: write $plan before the first target edit" >&2; exit 1; }

# Emit paths from the same parsed document that was validated. Plan text is data.
steps=$(jq -ers --arg head "$head" '
  def text: type == "string" and test("[^[:space:]]");
  def file_path:
    text and (test("[[:cntrl:]]|[?*\\[\\]\\\\]") | not) and
    (split("/") | all(.[]; . != "" and . != "." and . != ".." and . != ".git" and . != ".session"));
  if length == 1 and (.[0] |
    .head == $head and
    (.steps | type == "array" and length > 0 and
      all(.[];
        (.method == "patch" or .method == "create") and
        (.path | file_path) and (.change | text) and (.check | text))))
  then .[0].steps[] | .method + "\t" + .path
  else error("expected the current HEAD and ordered steps with a method, literal path, change and check")
  end
' "$plan") || { echo "edit-plan: invalid plan for $head" >&2; exit 1; }

# Require the literal path, including every existing ancestor, to stay put.
while IFS=$'\t' read -r method path; do
  file="$repo/$path"
  resolved=$(realpath -m -- "$file")
  if [[ "$resolved" != "$file" || -L "$file" ]] ||
     [[ "$method" == patch && ! -f "$file" ]] ||
     [[ "$method" == create && -e "$file" ]]; then
    echo "edit-plan: expected a literal path to an existing file for patch or a new file for create: $path" >&2
    exit 1
  fi
done <<< "$steps"

printf 'edit-plan: checked the ordered plan for %s\n' "$head"
