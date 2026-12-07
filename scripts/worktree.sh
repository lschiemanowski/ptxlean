#!/usr/bin/env bash
# Prepares a git worktree of this repository for work on a unit (docs/protocol.md).
#
# A fresh worktree has no build and no dependencies. This gives it both without fetching
# or compiling them again:
#   * .lake/packages is a link to that of the main worktree. It is shared and only read:
#     never run `lake update` or `lake exe cache get` in a worktree, and do not build the
#     two libraries over the reals there (they compile into the shared directory);
#   * .lake/build is a copy of that of the main worktree, so that the first build
#     compiles only what the worktree changes;
#   * spec/ is a link to that of the main worktree (the spec is not committed).
#
#   scripts/worktree.sh        run in the root of the new worktree
#
# After a merge, the other way round: the build of the worktree that was checked is the
# build of the merged tree, so the main worktree takes it and compiles nothing again.
#
#   scripts/worktree.sh --take-build PATH    run in the main worktree, after it has the
#                                            merge; PATH is the worktree of the unit
set -euo pipefail
here="$(git rev-parse --show-toplevel)"
main="$(git worktree list --porcelain | sed -n '1s/^worktree //p')"
if [[ "${1:-}" == "--take-build" ]]; then
  from="${2:?usage: worktree.sh --take-build PATH}"
  if [[ "$here" != "$main" ]]; then echo "run this in the main worktree"; exit 1; fi
  if [[ "$(git -C "$from" rev-parse 'HEAD^{tree}')" != "$(git rev-parse 'HEAD^{tree}')" ]]; then
    echo "the tree of $from is not the tree of this worktree; nothing taken"; exit 1
  fi
  rsync -a --delete "$from/.lake/build/" "$here/.lake/build/"
  echo "build taken from $from"
  exit 0
fi
if [[ "$here" == "$main" ]]; then echo "this is the main worktree; nothing to do"; exit 0; fi
if [[ ! -d "$main/.lake/packages" ]]; then echo "the main worktree has no .lake/packages: build there first"; exit 1; fi
mkdir -p "$here/.lake"
[[ -e "$here/.lake/packages" ]] || ln -s "$main/.lake/packages" "$here/.lake/packages"
[[ -e "$here/.lake/build" ]] || cp -a "$main/.lake/build" "$here/.lake/build"
[[ -e "$here/spec" ]] || ln -s "$main/spec" "$here/spec"
echo "worktree ready: packages and spec linked from $main, build copied"
