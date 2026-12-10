#!/usr/bin/env python3
"""A reference computation for `clmad` (9.7.1.5), not a probe of the device.

`clmad` is from PTX 9.3, which the ptxas of CUDA 13.2 does not know, so nothing can be run
on the GPU. This script computes the block of the section in Python, on integers without a
bound (`tmp ^= b << i`, then the low or the high 64 bits, then `^ c`), and compares it with
the values `Tests/Instructions/Clmad.lean` asserts of the model:

* every example `both A B C ... = ((LO, HI) ...)`, the `.lo` and `.hi` results of the
  operands, in the order they are written;
* the results of the stepped kernel (`results = some [...]`), recomputed from its body.

It needs no GPU and no Lean. Run from the root of the repository:

    python3 scripts/probes/clmad-reference.py

It prints a line `ok ...` for each value that agrees, `FAIL ...` for one that does not, and
exits with 1 if any failed or if it found no examples.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TESTS = os.path.join(ROOT, "Tests", "Instructions", "Clmad.lean")
M = (1 << 64) - 1


def block(hi, a, b, c):
    """The semantics of the section, as written: a 128-bit tmp, b shifted into it."""
    a, b, c = a & M, b & M, c & M
    tmp = 0
    for i in range(64):
        if a & (1 << i):
            tmp ^= b << i
    d = (tmp >> 64) & M if hi else tmp & M
    return d ^ c


NUM = r"(0x[0-9a-fA-F]+|\d+)"
fails = 0
checked = 0


def report(ok, what):
    global fails, checked
    checked += 1
    if not ok:
        fails += 1
    print(("ok    " if ok else "FAIL  ") + what)


text = open(TESTS).read()

# The examples about `both`: the calls on the left of `=`, the pairs on the right.
for ex in re.findall(r"example :(.*?):= by", text, re.S):
    if "both " not in ex:
        continue
    lhs, rhs = ex.split("=", 1)
    calls = [tuple(int(x, 0) for x in m) for m in re.findall(rf"both {NUM} {NUM} {NUM}", lhs)]
    pairs = [tuple(int(x, 0) for x in m) for m in re.findall(rf"\(\s*{NUM},\s*{NUM}\s*\)", rhs)]
    if len(calls) != len(pairs):
        report(False, f"cannot read the example {ex.strip()[:60]}")
        continue
    for (a, b, c), (lo, hi) in zip(calls, pairs):
        want = (block(False, a, b, c), block(True, a, b, c))
        report(want == (lo, hi),
               f"clmad a={a:#x} b={b:#x} c={c:#x}: model asserted lo={lo:#x} hi={hi:#x},"
               f" block lo={want[0]:#x} hi={want[1]:#x}")

# The stepped kernel: %a, %b, %c, %d, %e, %f after its body (see the test file).
a, b = 0x0123456789abcdef, 0xfedcba9876543210
kernel = [a, b,
          block(False, a, b, 0xdeadbeefcafef00d),
          block(True, a, b, 0xdeadbeefcafef00d),
          block(True, -1, a, 0),
          block(False, b, 1, a)]
m = re.search(r"example : results = some \[(.*?)\] := by", text, re.S)
if not m:
    report(False, "the results of the stepped kernel are not in the test file")
else:
    got = [int(x, 0) for x in re.findall(rf"some {NUM}", m.group(1))]
    for name, w, g in zip(["%a", "%b", "%c", "%d", "%e", "%f"], kernel, got):
        report(w == g, f"kernel {name}: model asserted {g:#x}, block {w:#x}")
    if len(got) != len(kernel):
        report(False, f"kernel: {len(got)} registers asserted, {len(kernel)} computed")

if checked == 0:
    print("FAIL  no examples found")
    sys.exit(1)
sys.exit(1 if fails else 0)
