#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
repo="$work/target checkout"
git init -q "$repo"
mkdir -p "$repo/.session" "$repo/lib"
printf 'original\n' > "$repo/lib/source file"
git -C "$repo" add lib
git -C "$repo" -c user.name=fixture -c user.email=fixture@example.invalid \
  -c commit.gpgsign=false commit -qm baseline
head=$(git -C "$repo" rev-parse HEAD)
plan="$repo/.session/PLAN.json"
record="$repo/.session/LAST-CANONICAL-COMMAND.md"
hooks="$repo/.session/local-hooks.log"
valid=$(jq -n --arg head "$head" '{head:$head,steps:[
  {method:"patch",path:"lib/source file",change:"Revise the label",check:"Read the updated label"},
  {method:"create",path:"new file",change:"Add an example",check:"Compare the example output"}]}')

checkpoint() { "$root/session/dispatch.sh" checkpoint change "$repo" >"$work/output" 2>&1; }
reject() {
  if checkpoint; then echo "FAIL: accepted $1" >&2; exit 1; fi
  [[ ! -e "$record" && ! -e "$hooks" ]]
  printf 'ok - refused %s before recording the checkpoint\n' "$1"
}
reject 'a missing plan'
printf '{\n' > "$plan"; reject 'malformed JSON'
for control in '.head = "old"' '.steps = []' '.steps[0].change = " "' \
  'del(.steps[0].method)' '.steps[0].method = "global-regex"' \
  '.steps[0].method = "create"' '.steps[1].method = "patch"' \
  '.steps[0].path = ".session/PLAN.json"' '.steps[1].path = "a\nb"' \
  'del(.steps[0].check)' '.steps[1].path = "../outside"' \
  '.steps[1].path = "/absolute"' '.steps[1].path = "lib"' \
  '.steps[1].path = "**/*.adoc"' '.steps[1].path = ".git/config"'; do
  jq "$control" <<< "$valid" > "$plan"
  reject "$control"
done
ln -s "$work" "$repo/link"
jq '.steps[1].path = "link/outside"' <<< "$valid" > "$plan"
reject 'a path through an external directory symlink'
ln -s .git "$repo/metadata"
jq '.steps[0].path = "metadata/config"' <<< "$valid" > "$plan"
reject 'a symlink into Git metadata'
printf '%s\n%s\n' "$valid" "$valid" > "$plan"
reject 'two concatenated plans'
printf '%s\n' "$valid" > "$work/external-plan"
ln -sf "$work/external-plan" "$plan"
reject 'a symlinked plan'
unlink "$plan"
printf '%s\n' "$valid" > "$plan"
mv "$repo/.session" "$work/outside"
ln -s "$work/outside" "$repo/.session"
reject 'a symlinked session directory'
unlink "$repo/.session"
mv "$work/outside" "$repo/.session"
for output in "$record" "$hooks"; do
  ln -s "$work/redirected" "$output"
  reject 'a symlinked checkpoint output'
  [[ ! -e "$work/redirected" ]]
  unlink "$output"
done
jq --arg payload "touch '$work/unexpected'" '.steps[0].check = $payload' <<< "$valid" > "$plan"
checkpoint
[[ ! -e "$work/unexpected" ]]
echo 'ok - plan text is never executed'
grep -Fq 'checkpoint change' "$record"
grep -Fq 'checkpoint change' "$hooks"
git -C "$repo" diff --exit-code
echo 'ok - ordered edits to an existing and a new file pass the normal dispatcher'

# A later refused change must leave the previous valid record and hooks intact.
cp "$record" "$work/last-record"
cp "$hooks" "$work/last-hooks"
jq '.head = "stale"' <<< "$valid" > "$plan"
if checkpoint; then echo 'FAIL: accepted a stale replacement plan' >&2; exit 1; fi
cmp "$record" "$work/last-record"
cmp "$hooks" "$work/last-hooks"
echo 'ok - a refused change preserves the previous successful checkpoint'

# Exercise the canonical dispatcher's other routes without picking up standards
# or local hooks from the developer's workspace.
consumer="$work/isolated/hvn"
mkdir -p "$consumer/session"
cp "$root/session/dispatch.sh" "$consumer/session/"
dispatch="$consumer/session/dispatch.sh"
cmp "$root/session/dispatch.sh" "$dispatch"
unset SESSION_STANDARDS_DIR
expect_usage() {
  local rc=0
  bash "$dispatch" "$@" > "$work/output" 2>&1 || rc=$?
  [[ $rc == 2 ]]
  printf 'ok - rejected unsupported invocation (%s)\n' "$*"
}
expect_usage
expect_usage verify unknown "$repo"
expect_usage intake repo "$work/missing-directory"

while read -r verb object protocol; do
  bash "$dispatch" "$verb" "$object" "$repo" > "$work/output" 2>&1
  grep -Fxq -- "- Protocol path: $protocol" "$record"
  grep -Fxq -- "mapped protocol: $protocol" "$work/output"
  printf 'ok - %s %s resolves its protocol with a stale edit plan\n' "$verb" "$object"
done <<'ROUTES'
intake repo continuity/repo-intake
verify maintenance verify/maintenance-sweep
verify substantial verify/substantial-completion
verify release verify/release-audit
close planned continuity/planned-session-close
close urgent continuity/emergency-termination
recover repo continuity/recovery-operation
handover full handover/full-transfer
handover split handover/collaborative-transfer
handover model handover/model-transfer
handover human handover/human-transfer
ROUTES

for standards in "$consumer/standards" "$consumer/../standards"; do
  expected="$standards/session-management-standards/continuity/repo-intake"
  mkdir -p "$expected"
  bash "$dispatch" intake repo "$repo" > "$work/output" 2>&1
  grep -Fxq -- "standard: $expected" "$work/output"
  echo 'ok - intake resolves the installed session standards'
done
