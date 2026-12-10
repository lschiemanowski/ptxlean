#!/bin/bash
# The stack pass and the merge (docs/protocol.md, section 3, step 7).
#
#   pass.sh WORKTREE PR "S1=REF1,S2=REF2,..."
#
# Runs main's `gate.py --stack` in the integration worktree; if it is ok and the pull
# request is at the commit that passed, merges the pull request, brings the main worktree
# up to date and lets it take the build. Run from the main worktree, under a memory cap:
#   systemd-run --user --scope -q -p MemoryMax=48G -p MemorySwapMax=0 bash scripts/stack/pass.sh ...
# The gate's output is kept in WORKTREE/.gate/stack-pass.out.
M=$(git -C "$(dirname "$(readlink -f "$0")")" rev-parse --show-toplevel)
W=$(readlink -f "$1"); PR=$2; STACK=$3
cd "$W" || exit 2
git fetch -q origin
mkdir -p .gate
python3 "$M/scripts/gate.py" --stack "$STACK" > .gate/stack-pass.out 2>&1; rc=$?
grep -E '^---|^gate|^unit|^full|^stack|FAIL' .gate/stack-pass.out | cut -c1-140
[ $rc -ne 0 ] && { echo "stack pass failed: not merged"; exit 1; }
head=$(git rev-parse HEAD); prhead=$(cd "$M" && gh pr view "$PR" --json headRefOid -q .headRefOid)
[ "$head" != "$prhead" ] && { echo "the pull request is at $prhead, the tree at $head: not merged"; exit 1; }
cd "$M" && gh pr merge "$PR" --merge 2>&1 | tail -1
git pull -q --ff-only origin main && git log --oneline -1 | cut -c1-80
bash scripts/worktree.sh --take-build "$W"
python3 scripts/gate.py --status
