#!/usr/bin/env bash
# Runs a command that uses the GPU while holding the lock every worktree of this
# repository shares, so that two units do not run device programs at the same time.
# The gate takes the same lock for what it runs; use this for a probe run by hand.
#
#   scripts/gpu.sh python3 scripts/probes/sub.py
set -euo pipefail
dir="$(git rev-parse --git-common-dir)"
case "$dir" in /*) ;; *) dir="$(git rev-parse --show-toplevel)/$dir" ;; esac
exec flock "$dir/ptxlean-gpu.lock" "$@"
