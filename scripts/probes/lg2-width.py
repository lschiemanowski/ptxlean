#!/usr/bin/env python3
"""The width of the enclosure of `log2` (`Enclosure.log2`, `PTXLean/Instructions/Enclosure.lean`),
measured on every positive number of single precision.

Run by hand; needs no GPU and is not checked by the gate. A copy of the integer steps of
`Enclosure.log2` (`enclosure`, below: the same reduction, the same 32 terms, the same
roundings), not the Lean definition itself; `scripts/probes/lg2-width.lean` runs the
definition on a sample of the same arguments, and the two print the same numbers there
(`--sample`).

Why every `m` is every positive number: `a = m * 2^e` with `1 <= m < 2`, and the enclosure is
`e + [fLo, fHi] / 2^96` with `fLo` and `fHi` computed from `m` alone; `e` is added exactly.
So the absolute width `(fHi - fLo) / 2^96` is a function of `m`, and the `m` of the positive
numbers of single precision, normal and subnormal, are the `2^23` numbers
`1 + k * 2^-23`, `0 <= k < 2^23` (a subnormal number is such an `m` times a power of two too).
The relative width `(hi - lo) / min(|lo|, |hi|)` depends on `e` as well: it is largest where
`|log2 a|` is smallest, which is for `e = 0` (`1 <= a < 2`) and `e = -1` (`1/2 <= a < 1`);
for every other `e`, `|log2 a| >= 1` and the relative width is at most the absolute one. So
the script measures the absolute width for every `m`, and the relative width for every `m`
with `e = 0` and with `e = -1`.

What it printed on 2026-12-09:

    8388608 fractions m = 1 + k * 2^-23
    absolute width: at most 111 units of 2^-96 (floor log2 of the width: -90), first at k = 6924193 (m = 0x3fe9a7a1)
    relative width for e = 0: floor log2 = -67, at a = 0x3f800001
    relative width for e = -1: floor log2 = -66, at a = 0x3f7fffff

(in 138 s). With `--sample` it prints what `lg2-width.lean` prints.

  lg2-width.py            every m (about three minutes)
  lg2-width.py --sample   the sample of lg2-width.lean
"""
import sys
from fractions import Fraction

PREC = 96
ONE = 1 << PREC
LN2PREC = 112
LN2LO = 3599025928123676973540407451845618
LN2HI = LN2LO + 1
TERMS = 32


def divup(a, b):
    return (a + b - 1) // b


def atanh_lo(z):
    z2, p, acc = z * z // ONE, z, 0
    for k in range(TERMS):
        p, acc = p * z2 // ONE, acc + p // (2 * k + 1)
    return acc


def atanh_hi(z):
    z2, p, acc = divup(z * z, ONE), z, 0
    for k in range(TERMS):
        p, acc = divup(p * z2, ONE), acc + divup(p, 2 * k + 1)
    return acc + p


def enclosure(M):
    """`(fLo, fHi)` for `m = M / 2^23`, `2^23 <= M < 2^24`: `ln m / ln 2` lies in
    `[fLo, fHi] / 2^96`, as `Enclosure.log2` computes it."""
    num, den = (M - (1 << 23)) * ONE, M + (1 << 23)
    zlo, zhi = num // den, divup(num, den)
    flo = 2 * atanh_lo(zlo) * (1 << LN2PREC) // LN2HI
    fhi = divup(2 * atanh_hi(zhi) * (1 << LN2PREC), LN2LO)
    return flo, fhi


def sample():
    """The fractions of the sample of `lg2-width.lean`: every multiple of `2^7`, and every
    fraction within 4,096 of 0 and of `2^23` (the numbers next to 1 and next to 2)."""
    ks = set(range(0, 1 << 23, 1 << 7)) | set(range(0, 4097)) | set(range((1 << 23) - 4096, 1 << 23))
    return sorted(ks)


def floor_log2(q):
    q = Fraction(q)
    e = q.numerator.bit_length() - q.denominator.bit_length()
    return e if Fraction(2) ** e <= q else e - 1


def main():
    ks = sample() if "--sample" in sys.argv else range(1 << 23)
    wmax, wk = -1, None
    rel = {0: (Fraction(0), None), -1: (Fraction(0), None)}
    n = 0
    for k in ks:
        flo, fhi = enclosure((1 << 23) + k)
        n += 1
        w = fhi - flo
        if w > wmax:
            wmax, wk = w, k
        if w == 0:
            continue
        # e = 0: [flo, fhi] / 2^96, both ends positive (k > 0).
        r0 = Fraction(w, flo)
        if r0 > rel[0][0]:
            rel[0] = (r0, k)
        # e = -1: -1 + [flo, fhi] / 2^96; the end of the smaller magnitude is the upper one.
        hi = ONE - fhi
        lo = ONE - flo
        r1 = Fraction(w, min(abs(hi), abs(lo))) if min(abs(hi), abs(lo)) > 0 else None
        if r1 is not None and r1 > rel[-1][0]:
            rel[-1] = (r1, k)
    print(f"{n} fractions m = 1 + k * 2^-23")
    print(f"absolute width: at most {wmax} units of 2^-96 (floor log2 of the width: "
          f"{floor_log2(Fraction(wmax, ONE))}), first at k = {wk} (m = {0x3f800000 + wk:#010x})")
    for e in (0, -1):
        r, k = rel[e]
        print(f"relative width for e = {e}: floor log2 = {floor_log2(r)}, at "
              f"a = {0x3f800000 + (e << 23) + k:#010x}")


if __name__ == "__main__":
    main()
