#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# run-bwrap.sh -- run a verifier script on a COPY of the target inside a
# bubblewrap sandbox (docs/decisions/0004-verifier-bound-at-baseline.adoc,
# "Sandbox requirement"; owner ruling 2026-12-07: bubblewrap is the default
# backend, run-sandboxed.sh (GNU Guix) the alternative). Same interface and
# same output contract as run-sandboxed.sh, so tests/sandbox_test.sh checks
# both (HVN_SANDBOX=engine/sandbox/run-bwrap.sh).
#
#   run-bwrap.sh [--probe] [--bwrap <path>] [--ro <dir>]... [--pkg <name>]...
#                [--timeout <s>] [--cpu <s>] [--mem-mb <n>] [--fsize-mb <n>]
#                [--max-out <bytes>] <target> <verifier-script> [<arg>...]
#
# The verifier script is run as `bash /run/verifier.sh /work/target <arg>...`
# inside the sandbox. Only the first line of its stdout comes back, at most
# --max-out bytes (plus a trailing newline), and the wrapper's exit status is
# the verifier's (124 on a timeout).
#
# What the sandbox gives the verifier (each is a must-hold check in
# tests/sandbox_test.sh):
#   * no network: a fresh network namespace (--unshare-all) holds only loopback;
#   * the target only as a read-only copy at /work/target, never the original;
#     the copy keeps symlinks as symlinks (cp -a, never -L);
#   * a scratch directory at /scratch, discarded on every exit;
#   * no engine root, no state file, no home, no host /tmp, no host /etc: the
#     only host paths mounted are /usr (and the /bin, /lib* views of it), the
#     two /etc files the dynamic linker and `alternatives` need, the --ro
#     toolchain directories (read-only), the copy, scratch and the script;
#   * a cleared environment; uid nobody; no capabilities; its own PID namespace;
#   * bounds: wall clock (--timeout, default 120), CPU seconds (--cpu, default
#     = timeout), address space (--mem-mb, default 1024), file size
#     (--fsize-mb, default 64), open files (256), output (--max-out, 4096).
# --pkg names are validated as for the Guix backend and otherwise unused: the
# sandbox sees the host's /usr, plus the --ro directories, not a package set.
# Known gap, as for the Guix backend: no cgroup, so the number of processes is
# bounded only by the wall clock, which ends the whole sandbox.
#
# bubblewrap is run from a fixed path (default /usr/bin/bwrap, or --bwrap),
# never looked up on PATH, which the caller controls. With no usable
# bubblewrap it exits 2 and says so; it never runs the verifier outside the
# sandbox. --probe checks only that the sandbox can start (exit 0) or not (2).
set -uo pipefail

die() { echo "run-bwrap: $*" >&2; exit 2; }

bwrap=/usr/bin/bwrap; probe=""; ro=(); pkgs=()
timeout_s=120; cpu_s=""; mem_mb=1024; fsize_mb=64; max_out=4096
while [ $# -gt 0 ]; do
  case "$1" in
    --probe)     probe=1; shift ;;
    --bwrap)     [ $# -ge 2 ] || die "--bwrap needs a value"; bwrap="$2"; shift 2 ;;
    --ro)        [ $# -ge 2 ] || die "--ro needs a value"; ro+=("$2"); shift 2 ;;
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
absdir() { [[ "$1" == /* ]] && [[ "$1" != / ]] && [[ "/$1/" != */../* ]] && [ -d "$1" ]; }
for d in "${ro[@]}"; do absdir "$d" || die "--ro must be an existing absolute directory, not /: '$d'"; done

usable() { [[ "$bwrap" == /* ]] && [ -x "$bwrap" ] && [ -f "$bwrap" ]; }

# The arguments every run uses. Only /usr and two /etc files come from the host.
base=( --unshare-all --unshare-user --uid 65534 --gid 65534 --cap-drop ALL
       --die-with-parent --new-session --clearenv
       --ro-bind /usr /usr
       --ro-bind-try /bin /bin --ro-bind-try /sbin /sbin
       --ro-bind-try /lib /lib --ro-bind-try /lib64 /lib64
       --ro-bind-try /etc/ld.so.cache /etc/ld.so.cache
       --ro-bind-try /etc/alternatives /etc/alternatives
       --proc /proc --dev /dev --tmpfs /tmp )

if [ -n "$probe" ]; then
  usable || die "bubblewrap is not an executable file at '$bwrap'; the sandbox cannot be skipped"
  "$bwrap" "${base[@]}" /usr/bin/true >/dev/null 2>&1 \
    || die "bubblewrap at '$bwrap' cannot start a sandbox here (on Ubuntu 24.04: kernel.apparmor_restrict_unprivileged_userns=0, or an AppArmor profile for bwrap)"
  exit 0
fi

target="${1:-}"; script="${2:-}"
[ $# -ge 2 ] || die "usage: run-bwrap.sh [options] <target> <verifier-script> [arg...]"
shift 2
[ -d "$target" ] || die "target is not a directory: $target"
[ -f "$script" ] || die "verifier script not found: $script"
usable || die "bubblewrap is not an executable file at '$bwrap'; the sandbox cannot be skipped"

scratch="$(mktemp -d "${TMPDIR:-/tmp}/hvn-sandbox.XXXXXXXX")" || die "cannot create a scratch directory"
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/copy" "$scratch/work" || die "cannot create scratch subdirectories"
# cp -a keeps symlinks as symlinks; nothing here ever dereferences one.
cp -a "$target/." "$scratch/copy/" || die "cannot copy the target"
cp -- "$script" "$scratch/verifier.sh" || die "cannot copy the verifier script"
chmod -R a+rX "$scratch/copy" "$scratch/verifier.sh" 2>/dev/null
chmod a+rwx "$scratch/work"

mem_kb=$((mem_mb * 1024)); fsize_kb=$((fsize_mb * 1024))   # bash ulimit -v and -f count 1024-byte units
path=""; binds=()
for d in "${ro[@]}"; do binds+=(--ro-bind "$d" "$d"); [ -d "$d/bin" ] && path+="$d/bin:"; done
path+="/usr/local/bin:/usr/bin:/bin"
out="$scratch/stdout"

# shellcheck disable=SC2016  # the single-quoted script must expand INSIDE the sandbox
/usr/bin/timeout --kill-after=5 "$timeout_s" \
  "$bwrap" "${base[@]}" "${binds[@]}" \
    --setenv PATH "$path" --setenv HOME /scratch --setenv TMPDIR /scratch --setenv LANG C.UTF-8 \
    --ro-bind "$scratch/copy" /work/target \
    --ro-bind "$scratch/verifier.sh" /run/verifier.sh \
    --bind "$scratch/work" /scratch \
    /usr/bin/bash -c 'ulimit -t "$1" -v "$2" -f "$3" -n 256; shift 3; exec bash /run/verifier.sh /work/target "$@"' \
       sandbox "$cpu_s" "$mem_kb" "$fsize_kb" "$@" \
  >"$out" 2>/dev/null
rc=$?

# Only the first line, bounded, comes back.
head -n 1 "$out" | head -c "$max_out"
echo
exit "$rc"
