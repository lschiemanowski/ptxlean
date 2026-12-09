#!/usr/bin/env python3
"""Rows for a check of the enclosure of `log2` (`Enclosure.log2`,
`PTXLean/Instructions/Enclosure.lean`) against two other computations of it.

Writes `Tests/Instructions/Lg2Enclosure.lean`. Each row is an argument `a > 0` and an
interval that holds `log2 a`, computed here and not from the model, twice:

* with Python's `decimal` module at 80 significant digits, as `ln(a) / ln(2)` (`ln` of
  `decimal` is correctly rounded; the conversion of `a` to 80 digits, the two logarithms and
  the quotient lose a few units of the 80th digit relative to `a`, which moves `ln a` by
  below `10^-78` absolutely and `log2 a` by below `10^-78 · (1 + |log2 a|)`), widened by
  `10^-70 · (1 + |log2 a|)` (`decimal_interval`);
* with `mpmath` at 400 bits, as `log(a, 2)` with `a` given exactly where it is a dyadic
  rational and to 400 bits otherwise, widened by `2^-330 · (1 + |log2 a|)`
  (`mpmath_interval`);

except at a power of two `2^e`, where neither library is asked: both functions return the
exact integer `[e, e]` from the same test (`power_of_two`). So the rows are of two kinds,
and the script counts them: at a power of two (278 rows: `2^-149` to `2^127`, and
`2^-1000`) a row is the exact value, a check of the enclosure against an integer and not
against two libraries; at every other argument (1,807 rows) it is computed by both
libraries. The script stops if the two intervals do not overlap (they did on every such
argument). The row is the smallest interval that contains both, rounded outward to a
multiple of a power of two with about 200 significant bits. So an example that says the
model's enclosure contains a row says, at a power of two, that it contains the exact
integer, and elsewhere that it contains the value of `decimal` and that of `mpmath`.

The examples also say that the enclosure is at most `2^-89` wide, absolutely: the measure of
the bound inside `(0.5, 2)`, and above the relative width outside it, where `|log2 a| >= 1`.

The arguments, chosen to cover the positive numbers of single precision and the edges of
`lg2`: every power of two from `2^-149` to `2^127` (exact); the numbers of the format next to
1 (64 on either side), next to 0.5 and next to 2 (16 on either side), where the bound
changes from absolute to relative; a grid of `m = 1 + j/512` for `1/2 <= a < 2` (where the
bound is absolute and `log2 a` passes through zero) and of `m = 1 + j/64` times other powers
of two; subnormal numbers (the smallest ones, the largest, others), the smallest normal
number and the largest number; 400 positive numbers of single precision of pseudo-random
bits; and rationals that are not numbers of the format (`1/3`, `10`, `1 + 2^-100`, `2^-1000`,
`3^200`).

Nothing is random and no date is written: a rerun reproduces the file exactly, which the gate
of the unit checks (`units/9.7.3.20.unit`, `vectors`). It needs no GPU.

Usage: scripts/probes/lg2-enclosure-vectors.py
"""
import os, random, struct, sys
from decimal import Decimal, Context, ROUND_HALF_EVEN
from fractions import Fraction

import mpmath

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Instructions", "Lg2Enclosure.lean")

BITS = 200
CTX = Context(prec=80, rounding=ROUND_HALF_EVEN, Emax=10 ** 6, Emin=-10 ** 6)
DEC_MARGIN = Fraction(1, 10 ** 70)
MP_BITS = 400
MP_MARGIN = Fraction(1, 2 ** 330)


def floor_log2(q):
    q = Fraction(q)
    e = q.numerator.bit_length() - q.denominator.bit_length()
    return e if Fraction(2) ** e <= q else e - 1


def power_of_two(a):
    """`e` if `a = 2^e`, else None."""
    e = floor_log2(a)
    return e if Fraction(2) ** e == a else None


def decimal_interval(a):
    e = power_of_two(a)
    if e is not None:
        return Fraction(e), Fraction(e)
    d = CTX.divide(Decimal(a.numerator), Decimal(a.denominator))
    y = Fraction(CTX.divide(CTX.ln(d), CTX.ln(Decimal(2))))
    w = DEC_MARGIN * (1 + abs(y))
    return y - w, y + w


def mp_fraction(x):
    sign, man, exp, _ = x._mpf_
    v = Fraction(man) * Fraction(2) ** exp
    return -v if sign else v


def mpmath_interval(a):
    e = power_of_two(a)
    if e is not None:
        return Fraction(e), Fraction(e)
    with mpmath.workprec(MP_BITS):
        x = mpmath.mpf(a.numerator) / a.denominator
        y = mp_fraction(mpmath.log(x, 2))
    w = MP_MARGIN * (1 + abs(y))
    return y - w, y + w


def outward(lo, hi):
    """`(L, H, k)` with `L * 2^-k <= lo` and `hi <= H * 2^-k`, about BITS bits each."""
    big = max(abs(lo), abs(hi))
    if big == 0:
        return 0, 0, 0
    k = BITS - floor_log2(big)
    s = Fraction(2) ** k
    a, b = lo * s, hi * s
    return a.numerator // a.denominator, -((-b.numerator) // b.denominator), k


def f32(bits):
    """The positive number of single precision with these bits (finite, not zero)."""
    e, m = bits >> 23 & 0xff, bits & 0x7fffff
    if e == 0:
        return Fraction(m, 2 ** 149)
    return Fraction(0x800000 + m) * Fraction(2) ** (e - 150)


def args():
    two = Fraction(2)
    out = [two ** e for e in range(-149, 128)]
    for c, n in [(0x3f800000, 64), (0x3f000000, 16), (0x40000000, 16)]:
        out += [f32(c + d) for d in range(-n, n + 1) if d != 0]
    out += [Fraction(512 + j, 512) for j in range(512)]
    out += [Fraction(512 + j, 1024) for j in range(512)]
    for e in (-149, -127, -126, -100, -3, -2, 1, 2, 10, 64, 126, 127):
        out += [Fraction(64 + j, 64) * two ** e for j in range(0, 64, 4)]
    out += [f32(b) for b in (1, 2, 3, 0x7fffff, 0x400000, 0x123456, 0x000a5a5a, 0x800000, 0x7f7fffff)]
    rng = random.Random(2026120920)
    n = 0
    while n < 400:
        b = rng.getrandbits(31)
        if b == 0 or b >= 0x7f800000:
            continue
        out.append(f32(b))
        n += 1
    out += [Fraction(1, 3), Fraction(10), Fraction(1, 10), Fraction(7, 5), 1 + two ** -100,
            1 - two ** -100, two ** -1000, Fraction(3) ** 200, Fraction(1, 3) ** 200]
    return list(dict.fromkeys(out))


HEAD = '''module

import PTXLean.Core
import PTXLean.Instructions

/-!
# The enclosure of `log2` against `decimal` and `mpmath` (generated)

Generated by `scripts/probes/lg2-enclosure-vectors.py`; do not edit. Each row is an argument
`a > 0` and an interval `[lo · 2^-k, hi · 2^-k]` that holds `log2 a`: at a power of two the
exact integer, and otherwise `log2 a` as Python's `decimal` module computes it (80 digits)
and as `mpmath` computes it (400 bits), each widened by its error and the two joined,
rounded outward (about `2^-200` wide relative to the value). An example says, for each of its rows, that the enclosure of the model (`Enclosure.log2`)
contains the interval of the row, and that it is at most `2^-89` wide. The script says which
arguments there are and why.
-/

namespace PTX.Tests.Instructions.Lg2Enclosure

open PTX.Instructions

/-- The enclosure `e` holds `[lo · 2^-k, hi · 2^-k]` and is at most `2^-89` wide. -/
def holds (e : Rat × Rat) (lo hi : Int) (k : Int) : Bool :=
  decide (e.1 ≤ (lo : Rat) * pow2 (-k)) && decide ((hi : Rat) * pow2 (-k) ≤ e.2) &&
    decide (e.2 - e.1 ≤ pow2 (-89))

/-- Rows `(p, q, lo, hi, k)`: the argument `a = p / q`, and `log2 a` in
`[lo · 2^-k, hi · 2^-k]`. -/
def log2Rows (rows : List (Nat × Nat × Int × Int × Int)) : Bool :=
  rows.all fun (p, q, lo, hi, k) => holds (Enclosure.log2 ((p : Rat) / (q : Rat))) lo hi k
'''


def chunks(rows, n=16):
    for i in range(0, len(rows), n):
        yield rows[i:i + n]


def main():
    out = [HEAD]
    rows, exact = [], 0
    for a in args():
        exact += power_of_two(a) is not None
        dlo, dhi = decimal_interval(a)
        mlo, mhi = mpmath_interval(a)
        if dhi < mlo or mhi < dlo:
            sys.exit(f"FAIL  decimal and mpmath disagree on log2 {a}: [{float(dlo)}, {float(dhi)}] "
                     f"and [{float(mlo)}, {float(mhi)}]")
        L, H, k = outward(min(dlo, mlo), max(dhi, mhi))
        rows.append(f"({a.numerator}, {a.denominator}, {L}, {H}, {k})")
    out.append(f"\n/-! ### `Enclosure.log2`: {len(rows)} arguments, {exact} of them powers of two "
               f"(the exact integer), {len(rows) - exact} against `decimal` and `mpmath` -/\n")
    for c in chunks(rows):
        out.append("\nexample : log2Rows [\n" + ",\n".join(f"    {x}" for x in c) +
                   "] = true := by\n  decide +kernel\n")
    out.append("\nend PTX.Tests.Instructions.Lg2Enclosure\n")
    open(OUT, "w").write("".join(out))
    print(f"ok    {len(rows)} arguments of log2: {exact} powers of two, checked against the exact "
          f"integer, and {len(rows) - exact} against decimal and mpmath, agreeing on each; written to "
          f"{os.path.relpath(OUT, ROOT)}")


if __name__ == "__main__":
    main()
