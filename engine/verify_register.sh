#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Counts surviving ReScript artefacts under a target tree.
#
# This is the ONLY authority on progress. Engine.hs derives `remaining` from
# this script's output; no caller may assert it. See README "The Guarantee".
#
# Usage: verify_register.sh <target> [N]. Output (ADR 0004): `<remaining> <N>`
# when the engine passes the baseline N, `<remaining>` alone when it does not
# (init-from, which sets the baseline). The echo lets the engine check that the
# count was taken against its own baseline.
#
# Exit codes: 0 = counted (count on stdout) | 2 = usage, target or scan error
set -uo pipefail

TARGET_DIR="${1:-}"
if [ -z "$TARGET_DIR" ]; then
    echo "Usage: $0 <target_directory>" >&2
    exit 2
fi
if [ ! -d "$TARGET_DIR" ]; then
    echo "Not a directory: $TARGET_DIR" >&2
    exit 2
fi

# Binding canonicalizes the target. If a symlink replaces that directory,
# find's default traversal would skip the link and report a false zero.
if [ -L "$TARGET_DIR" ]; then
    echo "Bound target is a symlink: $TARGET_DIR" >&2
    exit 2
fi

# -prune (not -not -path): stops find DESCENDING into excluded trees rather
# than walking them and discarding the output. On this estate that is the
# difference between >120s and ~3s per call.
#
# Pruned:
#   node_modules, .git          - vendored/plumbing, never first-party source
#   */developer-ecosystem/rescript-ecosystem
#                               - vendored sub-ecosystem (~14,162 files)
#   */{repos,hyper-repos}/proven
#                               - the `proven` repo itself. Anchored to the
#                                 repo-root level ON PURPOSE: a bare
#                                 `-name proven` also swallows first-party
#                                 src/proven and integrations/proven trees,
#                                 which MUST be counted.
# Count one NUL per file even when a path contains a newline. With pipefail,
# a failed traversal must not emit a partial count.
count=$(find "$TARGET_DIR" \
    \( -type d \( \
           -name node_modules \
        -o -name .git \
        -o -path "*/developer-ecosystem/rescript-ecosystem" \
        -o -path "*/repos/proven" \
        -o -path "*/hyper-repos/proven" \
       \) -prune \) \
    -o \( -type f \( \
           -name "*.res" \
        -o -name "*.resi" \
        -o -name "bsconfig.json" \
        -o -name "rescript.json" \
       \) -print0 \) | LC_ALL=C tr -cd '\000' | wc -c) || exit 2
printf '%s\n' "$count${2:+ $2}"
