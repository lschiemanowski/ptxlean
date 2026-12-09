#!/usr/bin/env python3
"""Rows for a check of the enclosures of the sine and the cosine
(`PTXLean/Instructions/Enclosure.lean`, the section on the trigonometric functions) against
another computation of them.

Writes `Tests/Instructions/SinEnclosure.lean`. Each row is an argument and an interval that
holds the exact value, `sin x` for `Enclosure.sin`, `cos x` for `Enclosure.cos`, `sin (2πx)`
for `Enclosure.sinCycles` and `cos (2πx)` for `Enclosure.cosCycles`, computed here and not
from the model:

* with `mpmath` at 400 bits: `mpmath.sin`, `mpmath.cos` of `x`, and `mpmath.sinpi`,
  `mpmath.cospi` of `2f`, where `f = x - ⌊x⌋` is `x` modulo a whole turn, taken exactly in
  rationals (`sinpi` and `cospi` take `π` in themselves, so `2πf` is not rounded first); the
  argument, a rational, is converted to 400 bits (exactly, for every argument here but
  `1/3`, `22/7`, `355/113`, `103993/33102`, `1/7`, `1/12` and `10^6 + 1/3`, where the
  conversion is off by `2^-400` relative); the result is widened by `2^-350` outward, far
  more than the error of either (`mpmath` evaluates these to the precision asked, with its
  argument reduction at the precision it needs);
* every value is computed a second time with `mpmath` at 600 bits, and the script stops if
  the two are more than `2^-380` apart (a check of `mpmath` against itself, not a second
  library: Python's `decimal` has no sine, cosine or `π`);
* where the argument in cycles is a multiple of a quarter turn the exact value is `0`, `1`
  or `-1`, and so it is at the argument `0` in radians (`sin 0 = 0`, `cos 0 = 1`; at no other
  rational argument is the sine or the cosine rational); there the row holds that point and
  no interval around it, and the script stops if `mpmath` does not give exactly that value
  at both precisions. The model's enclosure there is the point itself (the reduction is
  exact), and a row widened around it would not be contained in it.

The interval is then rounded outward to the grid `2^-200` (`[lo · 2^-200, hi · 2^-200]`, with
integers `lo` and `hi` that can be negative), which is what the row holds; it is about
`2^-199` wide, far narrower than the enclosure. The examples of the file say that the
enclosure contains the row's interval, and that it is at most `2^-88` wide (absolutely: the
bounds of `sin` and `cos` are absolute). So they check the enclosures against `mpmath` at
every argument of the rows, and their width; they do not prove it for other arguments.

The arguments, the same for the sine and the cosine of each kind (`radians`, `cycles`):

* in radians: every eighth from -8 to 8; the numbers of single precision nearest to every
  fifth multiple of `π/2` from `-100π` to `100π`, and the numbers next to them (where the
  reduction changes its integer, and where the sine or the cosine is near 0); the four
  numbers of single precision on either side of `2π` and of `100π`, both signs (the ends of
  the ranges of `sin.approx`); tiny arguments of both signs (the smallest subnormal number,
  the smallest normal one, `2^-30`, `2^-10`); rationals near `π` that are not numbers of the
  format (`22/7`, `355/113`, `103993/33102`) and `1/3`, `1 - 2^-100`; 100 numbers of single
  precision of pseudo-random bits in `[-100π, 100π]`; and large ones, `2^20`, `10^6` and
  `2^32`, both signs, beyond the ranges of the instruction;
* in cycles: every sixteenth from -4 to 4 (multiples of a quarter turn among them); the
  numbers of single precision next to every seventh multiple of a quarter from -50 to 50;
  the four numbers on either side of `1` and of `50`, both signs; the same tiny arguments;
  `1/3`, `1/7`, `1/12`; 100 numbers of pseudo-random bits in `[-50, 50]`; and `2^20 + 1/8`,
  `10^6 + 1/3`, `2^32` (a multiple of a turn), both signs.

Nothing is random and no date is written: a rerun reproduces the file exactly, which the gate
of the unit checks (`units/9.7.3.18.unit`, `vectors`). It needs no GPU.

Usage: scripts/probes/sin-enclosure-vectors.py
"""
import math, os, random, struct
from fractions import Fraction
import mpmath

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Instructions", "SinEnclosure.lean")

GRID = 200
MARGIN = Fraction(1, 2 ** 350)
AGREE = Fraction(1, 2 ** 380)


def frac(v):
    """An `mpmath` number as a Fraction, exactly."""
    sign, m, e, _ = mpmath.mpf(v)._mpf_
    return (-1 if sign else 1) * Fraction(m) * Fraction(2) ** e


def value(fn, x, prec):
    """`fn` of the rational `x` at `prec` bits, as a Fraction."""
    with mpmath.workprec(prec):
        a = mpmath.mpf(x.numerator) / x.denominator
        if fn == "sin":
            v = mpmath.sin(a)
        elif fn == "cos":
            v = mpmath.cos(a)
        else:
            f = x - math.floor(x)
            a = mpmath.mpf(f.numerator) / f.denominator
            v = mpmath.sinpi(2 * a) if fn == "sinCycles" else mpmath.cospi(2 * a)
        return frac(v)


def interval(fn, x):
    """Rationals `lo <= value <= hi`, as described in the header."""
    x = Fraction(x)
    v, w = value(fn, x, 400), value(fn, x, 600)
    if abs(v - w) > AGREE:
        raise SystemExit(f"mpmath disagrees with itself on {fn} {x}")
    if fn.endswith("Cycles") and (4 * x).denominator == 1:
        q = int(4 * x) % 4
        exact = [0, 1, 0, -1][q] if fn == "sinCycles" else [1, 0, -1, 0][q]
        if v != exact or w != exact:
            raise SystemExit(f"mpmath does not give {exact} for {fn} {x}")
        return Fraction(exact), Fraction(exact)
    if x == 0:
        exact = 0 if fn == "sin" else 1
        if v != exact or w != exact:
            raise SystemExit(f"mpmath does not give {exact} for {fn} 0")
        return Fraction(exact), Fraction(exact)
    return v - MARGIN, v + MARGIN


def row(fn, x):
    lo, hi = interval(fn, x)
    s = Fraction(2) ** GRID
    l, h = lo * s, hi * s
    return (Fraction(x), math.floor(l), math.ceil(h))


def single(b):
    return Fraction(struct.unpack("<f", struct.pack("<I", b))[0])


def bits(x):
    """The bits of the number of single precision nearest to `x` (finite, not too large)."""
    return struct.unpack("<I", struct.pack("<f", float(x)))[0]


def neighbours(c, k):
    """The `k` numbers of single precision on either side of the irrational or rational `c`
    (positive), as rationals."""
    b = bits(c)
    while single(b) > c:
        b -= 1
    while single(b + 1) <= c:
        b += 1
    return [single(b - i) for i in range(k)] + [single(b + 1 + i) for i in range(k)]


def pi_value():
    with mpmath.workprec(400):
        return frac(+mpmath.pi)


def radians():
    pi = pi_value()
    out = [Fraction(k, 8) for k in range(-64, 65)]
    for n in range(-200, 201, 5):
        b = bits(pi * n / 2)
        out += [single(b - 1), single(b), single(b + 1)] if n else [Fraction(0)]
    for c in (2 * pi, 100 * pi):
        for v in neighbours(c, 4):
            out += [v, -v]
    for v in [Fraction(1, 2 ** 149), Fraction(1, 2 ** 126), Fraction(1, 2 ** 30), Fraction(1, 2 ** 10)]:
        out += [v, -v]
    out += [Fraction(22, 7), Fraction(355, 113), Fraction(103993, 33102), Fraction(1, 3),
            1 - Fraction(1, 2 ** 100)]
    rng = random.Random(97318)
    got = 0
    while got < 100:
        v = struct.unpack("<f", struct.pack("<I", rng.getrandbits(32)))[0]
        if v == v and abs(v) <= 314.159:
            out.append(Fraction(v))
            got += 1
    for v in [Fraction(2 ** 20), Fraction(10 ** 6), Fraction(2 ** 32)]:
        out += [v, -v]
    return list(dict.fromkeys(out))


def cycles():
    out = [Fraction(k, 16) for k in range(-64, 65)]
    for j in range(-200, 201, 7):
        b = bits(Fraction(j, 4))
        if j:
            out += [single(b - 1), single(b + 1)]
    for c in (Fraction(1), Fraction(50)):
        for v in neighbours(c - Fraction(1, 2 ** 60), 4):
            out += [v, -v]
    for v in [Fraction(1, 2 ** 149), Fraction(1, 2 ** 126), Fraction(1, 2 ** 30), Fraction(1, 2 ** 10)]:
        out += [v, -v]
    out += [Fraction(1, 3), Fraction(1, 7), Fraction(1, 12)]
    rng = random.Random(97319)
    got = 0
    while got < 100:
        v = struct.unpack("<f", struct.pack("<I", rng.getrandbits(32)))[0]
        if v == v and abs(v) <= 50:
            out.append(Fraction(v))
            got += 1
    for v in [Fraction(2 ** 20) + Fraction(1, 8), Fraction(10 ** 6) + Fraction(1, 3), Fraction(2 ** 32)]:
        out += [v, -v]
    return list(dict.fromkeys(out))


HEAD = '''module

import PTXLean.Core
import PTXLean.Instructions

/-!
# The enclosures of the sine and the cosine against `mpmath` (generated)

Generated by `scripts/probes/sin-enclosure-vectors.py`; do not edit. Each row is an argument
and an interval `[lo · 2^-200, hi · 2^-200]` that holds the exact value, computed by that
script with `mpmath` at 400 bits (checked against 600 bits) and rounded outward, or the exact
value `0`, `1` or `-1` at a multiple of a quarter turn. An example says, for each of its rows,
that the enclosure of the model contains the interval of the row (`Enclosure.sin`,
`Enclosure.cos` for an argument in radians; `Enclosure.sinCycles`, `Enclosure.cosCycles` for
one in cycles), and that it is at most `2^-88` wide. The script says which arguments there are
and why.
-/

namespace PTX.Tests.Instructions.SinEnclosure

open PTX.Instructions

/-- The enclosure `e` holds `[lo · 2^-200, hi · 2^-200]` and is at most `2^-88` wide. -/
def holds (e : Rat × Rat) (lo hi : Int) : Bool :=
  decide (e.1 ≤ (lo : Rat) * pow2 (-200)) && decide ((hi : Rat) * pow2 (-200) ≤ e.2) &&
    decide (e.2 - e.1 ≤ pow2 (-88))

/-- Rows `(p, q, lo, hi)` of the function `f`: the argument `p / q`, and the value in
`[lo · 2^-200, hi · 2^-200]`. -/
def rows (f : Rat → Rat × Rat) (rs : List (Int × Nat × Int × Int)) : Bool :=
  rs.all fun (p, q, lo, hi) => holds (f ((p : Rat) / (q : Rat))) lo hi
'''


def main():
    out = [HEAD]
    total = 0
    for fn, args in (("sin", radians()), ("cos", radians()), ("sinCycles", cycles()),
                     ("cosCycles", cycles())):
        rs = [row(fn, x) for x in args]
        total += len(rs)
        out.append(f"\n/-! ### `Enclosure.{fn}`: {len(rs)} arguments -/\n")
        for i in range(0, len(rs), 16):
            body = ",\n".join(f"    ({x.numerator}, {x.denominator}, {l}, {h})" for x, l, h in rs[i:i + 16])
            out.append(f"\nexample : rows Enclosure.{fn} [\n{body}] = true := by\n  decide +kernel\n")
    out.append("\nend PTX.Tests.Instructions.SinEnclosure\n")
    open(OUT, "w").write("".join(out))
    print(f"ok    {total} rows written to {os.path.relpath(OUT, ROOT)}")


if __name__ == "__main__":
    main()
