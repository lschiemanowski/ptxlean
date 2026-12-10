#!/bin/bash
# The merger's merge of one unit into the integration branch of a stack (docs/protocol.md,
# section 3, step 7). Run in the integration worktree.
#
#   integrate.sh BRANCH              merge origin/BRANCH without committing, resolve the
#                                    conflicts of the shared files (resolve.py) and show
#                                    every resolution and what is left for the merger
#   integrate.sh --finish "MESSAGE"  check what was resolved (resolve.py --check, gating.py),
#                                    set the case count of the gating probe, commit, and
#                                    compare the commit with what the unit added (audit.py)
#
# Between the two the merger reads the resolutions and resolves by hand what is left.
HERE=$(dirname "$(readlink -f "$0")")
if [ "$1" = "--finish" ]; then
  [ -f "$(git rev-parse --git-dir)/MERGE_HEAD" ] || { echo "no merge in progress"; exit 2; }
  python3 "$HERE/gating.py" check || exit 1
  python3 "$HERE/gating.py" markers
  U=$(git diff --name-only --diff-filter=U)
  if [ -n "$U" ] && grep -ln '<<<<<<< ours\|>>>>>>> theirs\||||||||| base' $U 2>/dev/null; then
    echo "markers left in the files above"; exit 1
  fi
  [ -n "$U" ] && python3 "$HERE/resolve.py" --check $U
  python3 "$HERE/gating.py" count
  git add -A && git commit -q -m "$2" && git log --oneline -1 && python3 "$HERE/audit.py" HEAD
  exit
fi
case "$1" in origin/*) ref="$1";; *) ref="origin/$1";; esac
git merge --no-ff --no-commit "$ref" 2>&1 | grep -E 'CONFLICT|Already|fatal'
U=$(git diff --name-only --diff-filter=U)
[ -z "$U" ] && { echo "no conflicts"; exit 0; }
python3 "$HERE/resolve.py" $U
grep -n -A12 '<<<<<<< ours' $U | cut -c1-260
