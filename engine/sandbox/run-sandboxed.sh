#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# run-sandboxed.sh -- run a verifier script on a COPY of the target inside a
# GNU Guix container (docs/decisions/0004-verifier-bound-at-baseline.adoc,
# "Sandbox requirement"). This is what lets a verifier that executes the
# target's code (a build, a test suite) be trusted to measure.
#
#   run-sandboxed.sh [--pkg <guix-package>]... [--timeout <s>] [--cpu <s>]
#                    [--mem-mb <n>] [--fsize-mb <n>] [--max-out <bytes>]
#                    <target> <verifier-script> [<arg>...]
#   run-sandboxed.sh --probe [options]   checks only that a container can
#                    start here (exit 0), or not (exit 2); the engine probes
#                    before binding a `sandboxed` verifier (ADR 0004)
#
# The verifier script is run as `bash /run/verifier.sh /work/target <arg>...`
# inside the container. Only the first line of its stdout comes back, at most
# --max-out bytes (plus a trailing newline), and the wrapper's exit status is the verifier's (124 on a
# timeout). Everything else is discarded.
#
# What the container gives the verifier (each is a must-hold test in
# tests/sandbox_test.sh, not a promise):
#   * no network: `guix shell --container` has none unless asked, and this
#     script never asks (`--network` is not passed);
#   * the target only as a read-only copy at /work/target, never the original;
#     the copy keeps symlinks as symlinks (cp -a, never -L), so a link in the
#     target cannot pull a host file into the copy;
#   * a scratch directory at /scratch that is discarded on every exit;
#   * no access to the engine root, the state file, or the caller's home: the
#     only host paths in the container are the two above, the verifier script
#     (read-only) and the Guix store (read-only);
#   * a clean environment (`--pure`): no caller credentials, no proxy settings;
#   * bounds: wall clock (--timeout, default 120), CPU seconds (--cpu, default
#     = timeout), address space (--mem-mb, default 1024), file size
#     (--fsize-mb, default 64), open files (256), output (--max-out, default
#     4096).
# Known gap, stated rather than hidden: the number of processes is bounded only
# by the wall-clock timeout, which ends the whole container (a PID namespace);
# there is no cgroup here.
#
# Fails loudly: with no `guix`, or no running Guix daemon, it exits 2 and says
# so. It never falls back to running the verifier outside a container.
set -uo pipefail

die() { echo "run-sandboxed: $*" >&2; exit 2; }

pkgs=(bash coreutils); probe=""
timeout_s=120; cpu_s=""; mem_mb=1024; fsize_mb=64; max_out=4096
while [ $# -gt 0 ]; do
  case "$1" in
    --probe)     probe=1; shift ;;
    --pkg)       [ $# -ge 2 ] || die "--pkg needs a value"; pkgs+=("$2"); shift 2 ;;
    --timeout)   [ $# -ge 2 ] || die "--timeout needs a value"; timeout_s="$2"; shift 2 ;;
    --cpu)       [ $# -ge 2 ] || die "--cpu needs a value"; cpu_s="$2"; shift 2 ;;
    --mem-mb)    [ $# -ge 2 ] || die "--mem-mb needs a value"; mem_mb="$2"; shift 2 ;;
    --fsize-mb)  [ $# -ge 2 ] || die "--fsize-mb needs a value"; fsize_mb="$2"; shift 2 ;;
    --max-out)   [ $# -ge 2 ] || die "--max-out needs a value"; max_out="$2"; shift 2 ;;
    --) shift; break ;;
    -*) die "unknown option: $1" ;;
    *) break ;;
  esac
done
[ -n "$cpu_s" ] || cpu_s="$timeout_s"

nat() { [[ "$1" =~ ^[1-9][0-9]{0,6}$ ]]; }
for v in "$timeout_s" "$cpu_s" "$mem_mb" "$fsize_mb" "$max_out"; do
  nat "$v" || die "a limit must be a positive integer, got '$v'"
done
for p in "${pkgs[@]}"; do
  [[ "$p" =~ ^[a-z0-9][a-zA-Z0-9._:+@-]*$ ]] || die "malformed package name: '$p'"
done

if [ -n "$probe" ]; then
  command -v guix >/dev/null 2>&1 || die "guix not found; the sandbox cannot be skipped"
  guix build --version >/dev/null 2>&1 || die "guix is not usable (is guix-daemon running?)"
  exit 0
fi

target="${1:-}"; script="${2:-}"
[ $# -ge 2 ] || die "usage: run-sandboxed.sh [options] <target> <verifier-script> [arg...]"
shift 2
[ -d "$target" ] || die "target is not a directory: $target"
[ -f "$script" ] || die "verifier script not found: $script"

command -v guix >/dev/null 2>&1 || die "guix not found; the sandbox cannot be skipped"
# A running daemon answers a store query; without one `guix shell` cannot start.
guix build --version >/dev/null 2>&1 || die "guix is not usable (is guix-daemon running?)"

scratch="$(mktemp -d "${TMPDIR:-/tmp}/hvn-sandbox.XXXXXXXX")" || die "cannot create a scratch directory"
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/copy" "$scratch/work" || die "cannot create scratch subdirectories"
# cp -a keeps symlinks as symlinks; nothing here ever dereferences one.
cp -a "$target/." "$scratch/copy/" || die "cannot copy the target"
cp -- "$script" "$scratch/verifier.sh" || die "cannot copy the verifier script"

mem_kb=$((mem_mb * 1024)); fsize_kb=$((fsize_mb * 1024))   # bash ulimit -v and -f count 1024-byte units
out="$scratch/stdout"

# shellcheck disable=SC2016  # the single-quoted script must expand INSIDE the container
timeout --kill-after=5 "$timeout_s" \
  guix shell --container --pure --no-cwd "${pkgs[@]}" \
    --expose="$scratch/copy=/work/target" \
    --expose="$scratch/verifier.sh=/run/verifier.sh" \
    --share="$scratch/work=/scratch" \
    -- bash -c 'export HOME=/scratch TMPDIR=/scratch; ulimit -t "$1" -v "$2" -f "$3" -n 256; shift 3; exec bash /run/verifier.sh /work/target "$@"' \
       sandbox "$cpu_s" "$mem_kb" "$fsize_kb" "$@" \
  >"$out" 2>/dev/null
rc=$?

# Only the first line, bounded, comes back.
head -n 1 "$out" | head -c "$max_out"
echo
exit "$rc"
