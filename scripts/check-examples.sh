#!/usr/bin/env bash
# Checks the examples of a test file with the evaluator before they are built.
#
# Every `example : P := by decide +kernel` of the file is turned into `#eval decide (P)`,
# and the examples that are false, or cannot be evaluated, are listed.
#
# Why: a `decide +kernel` that is false makes Lean explain where the reduction stopped.
# For an example that runs a machine this explanation can use all the memory there is
# (observed: 0.5 GB per second, until the out-of-memory killer took the desktop session
# down). An example that is true is checked in a fraction of a second. So evaluate first,
# and build under a memory cap:
#
#   systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 lake build
#
#   check-examples.sh Tests/Core/Step.lean
set -uo pipefail
src="${1:?usage: check-examples.sh FILE}"
tmp="$(mktemp -d)"
python3 - "$src" "$tmp/Eval.lean" <<'P'
import re, sys
s = open(sys.argv[1]).read()
s = re.sub(r'^module\n', '', s, count=1)
s = s.replace('@[expose] public section\n', '')
s = re.sub(r'^(public |meta )?import ', 'import ', s, flags=re.M)
n = 0
def f(m):
    global n; n += 1
    line = s.count('\n', 0, m.start()) + 1
    # The statement keeps its column, so that a `do` block in it stays aligned.
    return f'#eval ("example at line {line}", decide (\n          {m.group(1)}))'
s = re.sub(r'^example : ((?:(?!:= by).)*?) := by\s+decide \+kernel', f, s, flags=re.S | re.M)
open(sys.argv[2], 'w').write(s)
print(n, "examples with `decide +kernel`")
P
cap=()
if command -v systemd-run >/dev/null; then
  cap=(systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0)
fi
out="$("${cap[@]}" timeout 600 lake env lean "$tmp/Eval.lean" 2>&1)"
bad="$(grep -v ', true)$' <<<"$out")"
rm -rf "$tmp"
if [[ -n "$bad" ]]; then echo "$bad"; echo "FAIL: examples that are false or cannot be evaluated"; exit 1; fi
echo "ok: all true"
