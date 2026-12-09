#!/usr/bin/env python3
"""Rows for a check of the enclosures of the cosine (`Enclosure.cos`, `Enclosure.cosCycles` in
`PTXLean/Instructions/Enclosure.lean`, the section on the trigonometric functions) against two
other computations of it, for `cos.approx` (9.7.3.19).

Writes `Tests/Instructions/CosEnclosure.lean`. Each row is an argument and an interval that
holds the exact value, `cos x` for `Enclosure.cos` and `cos (2πx)` for `Enclosure.cosCycles`,
computed here and not from the model, in two independent ways; both run on every argument:

* **`mpmath`** at 400 bits: `mpmath.cos` of `x`, and `mpmath.cospi` of `2f`, where
  `f = x - ⌊x⌋` is `x` modulo a whole turn, taken exactly in rationals (`cospi` takes `π` in
  itself, so `2πf` is not rounded first); the argument, a rational, is converted to 400 bits
  (exactly for every number of single precision; with an error of `2^-400` relative for the
  other rationals). Every value is computed a second time at 600 bits, and the script stops
  if the two are more than `2^-380` apart. The row's interval is the 400-bit value widened by
  `2^-350` outward.
* **Python's `decimal`**, which has no cosine and no `π`: here, at 140 significant digits,
  `π` by the algorithm of Gauss and Legendre (with `Decimal.sqrt`), the argument reduced by
  the nearest multiple of `π/2` (in cycles: `2πf`, with `f` as above), and the series of `cos`
  or `sin` of the rest, summed until a term is below `10^-150`. The script stops if this
  value is more than `2^-340` from the interval of `mpmath`: so the interval of each row is
  checked by a second computation that shares no code with the first.

The tolerances the script enforces are those: `2^-380` between `mpmath` at 400 and at 600 bits,
`2^-340` between `decimal` and the interval of `mpmath` (which is the 400-bit value widened by
`2^-350`). It prints the largest discrepancy it saw of each kind, with the argument where it
is; on 2026-12-09 both were `2^-399.0`, at `cosCycles (-(10^6 + 1/3))`, whose argument modulo a
turn, `2/3`, is not a binary number and is rounded when converted at 400 bits; far below what
is enforced.

Where the argument in cycles is a multiple of a quarter turn the exact value is `1`, `0` or
`-1`, and so it is at the argument `0` in radians (`cos 0 = 1`; at no other rational argument
is the cosine rational): there the row holds that point and no interval around it, the
script stops if `mpmath` does not give exactly that value at both precisions, and the value
of `decimal` must be within `2^-340` of it (it computes `cos` of a rounded `π/2` there, which
is not exactly 0). The model's enclosure there is the point itself (the reduction is exact),
and a row widened around it would not be contained in it.

The interval is then rounded outward to the grid `2^-200` (`[lo · 2^-200, hi · 2^-200]`, with
integers `lo` and `hi` that can be negative), which is what the row holds. The examples of the
file say that the enclosure contains the row's interval, and that it is at most `2^-88` wide
(absolutely: the bounds of `cos` are absolute). So they check the enclosures at every
argument of the rows, and their width there; they do not prove it for other arguments.

The arguments:

* in radians: every eighth from -8 to 8; the number of single precision nearest to every
  multiple `n · π/2` with `|n| <= 200`, the whole range `[-100π, 100π]`, and the one on either
  side of it, and for odd `n` (the zeros of `cos`, where its value is near `0`) the second on
  either side too; the four numbers of single precision on either side of `2π` and of `100π`,
  both signs (the ends of the ranges of `cos.approx`); `0`, and tiny arguments of both signs
  (the smallest and the largest subnormal number, the smallest normal one, `2^-30`, `2^-20`,
  `2^-12`, `2^-10`), where `cos` is next to `1`; rationals near `π/2` and `π` that are not
  numbers of the format (`11/7`, `355/226`, `22/7`, `355/113`, `103993/33102`), `1/3` and
  `1 - 2^-100`; 150 numbers of single precision of pseudo-random bits in `[-100π, 100π]` and
  50 in `[-2π, 2π]`; and large ones, `2^20`, `10^6` and `2^32`, both signs, beyond the ranges;
* in cycles: every sixteenth from -4 to 4; every multiple of a quarter turn from -50 to 50
  (exact points), the number of single precision on either side of each, and for odd
  multiples (the zeros of `cos (2πx)`) the second on either side too; `1` and `50` and the four
  numbers on either side of each, both signs; tiny arguments as in radians;
  `1/3`, `1/6`, `1/7`, `1/12`; 150 numbers of pseudo-random bits in `[-50, 50]` and 50 in
  `[-1, 1]`; and `2^20 + 1/8`, `10^6 + 1/3`, `2^32` (a multiple of a turn), both signs.

The script prints how many rows each function has, how many of them are exact points, and
for how many arguments each of the two computations ran. Nothing is random and no date is
written: a rerun reproduces the file exactly, which the gate of the unit checks
(`units/9.7.3.19.unit`, `vectors`). It needs no GPU.

Usage: scripts/probes/cos-enclosure-vectors.py
"""
import decimal, math, os, random, struct
from fractions import Fraction
import mpmath

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Instructions", "CosEnclosure.lean")

GRID = 200
MARGIN = Fraction(1, 2 ** 350)
AGREE = Fraction(1, 2 ** 380)
DEC_AGREE = Fraction(1, 2 ** 340)

RAN = {"mpmath": 0, "decimal": 0}
# The largest discrepancies seen, each with its function and argument: `mpmath` at 400 bits
# against 600 bits, and `decimal` against `mpmath` at 400 bits.
WORST = {"mpmath 400 against 600": (Fraction(0), None), "decimal against mpmath": (Fraction(0), None)}


def note(kind, d, fn, x):
    if d > WORST[kind][0]:
        WORST[kind] = (d, (fn, x))


def log2(d):
    """`log2 d` for a positive rational, as a float (also below the range of floats)."""
    return math.log2(d.numerator) - math.log2(d.denominator)


def frac(v):
    """An `mpmath` number as a Fraction, exactly."""
    sign, m, e, _ = mpmath.mpf(v)._mpf_
    return (-1 if sign else 1) * Fraction(m) * Fraction(2) ** e


def reduced(fn, x):
    """`x - ⌊x⌋` for cycles, exactly; `x` for radians."""
    return x - math.floor(x) if fn == "cosCycles" else x


def mp_value(fn, x, prec):
    """`fn` of the rational `x` at `prec` bits with `mpmath`, as a Fraction."""
    with mpmath.workprec(prec):
        f = reduced(fn, x)
        a = mpmath.mpf(f.numerator) / f.denominator
        v = mpmath.cos(a) if fn == "cos" else mpmath.cospi(2 * a)
        return frac(v)


# --- The second computation, in `decimal` ------------------------------------------------------

DEC = decimal.Context(prec=140)


def dec_pi():
    """`π` by the algorithm of Gauss and Legendre, at the precision of `DEC`."""
    with decimal.localcontext(DEC):
        a, b, t, p = decimal.Decimal(1), 1 / decimal.Decimal(2).sqrt(), decimal.Decimal(1) / 4, decimal.Decimal(1)
        for _ in range(12):
            an = (a + b) / 2
            b = (a * b).sqrt()
            t -= p * (a - an) ** 2
            a = an
            p *= 2
        return (a + b) ** 2 / (4 * t)


PI_DEC = dec_pi()


def dec_series(r, even):
    """`cos r` (`even`) or `sin r` by its series, for `|r| <= 1`."""
    with decimal.localcontext(DEC):
        term = decimal.Decimal(1) if even else r
        k = 0 if even else 1
        total = decimal.Decimal(0)
        tiny = decimal.Decimal(10) ** -150
        while abs(term) > tiny:
            total += term
            term = -term * r * r / ((k + 1) * (k + 2))
            k += 2
        return total


def dec_value(fn, x):
    """`fn` of the rational `x` in `decimal`, as a Fraction."""
    with decimal.localcontext(DEC):
        f = reduced(fn, x)
        a = decimal.Decimal(f.numerator) / decimal.Decimal(f.denominator)
        if fn == "cosCycles":
            a = 2 * PI_DEC * a
        half = PI_DEC / 2
        n = int((a / half).to_integral_value(rounding=decimal.ROUND_HALF_EVEN))
        r = a - n * half
        # cos (n · π/2 + r)
        q = n % 4
        if q == 0:
            v = dec_series(r, True)
        elif q == 1:
            v = -dec_series(r, False)
        elif q == 2:
            v = -dec_series(r, True)
        else:
            v = dec_series(r, False)
        return Fraction(v)


def exact_point(fn, x):
    """The exact value where it is rational: `cos 0 = 1`, and in cycles at a multiple of a
    quarter turn; else None."""
    if fn == "cos":
        return Fraction(1) if x == 0 else None
    if (4 * x).denominator == 1:
        return Fraction([1, 0, -1, 0][int(4 * x) % 4])
    return None


def interval(fn, x):
    """Rationals `lo <= value <= hi`, as described in the header."""
    x = Fraction(x)
    v, w = mp_value(fn, x, 400), mp_value(fn, x, 600)
    RAN["mpmath"] += 1
    note("mpmath 400 against 600", abs(v - w), fn, x)
    if abs(v - w) > AGREE:
        raise SystemExit(f"mpmath disagrees with itself on {fn} {x}")
    d = dec_value(fn, x)
    RAN["decimal"] += 1
    note("decimal against mpmath", abs(d - v), fn, x)
    e = exact_point(fn, x)
    if e is not None:
        if v != e or w != e:
            raise SystemExit(f"mpmath does not give {e} for {fn} {x}")
        if abs(d - e) > DEC_AGREE:
            raise SystemExit(f"decimal gives {float(d)} for {fn} {x}, not {e}")
        return e, e
    lo, hi = v - MARGIN, v + MARGIN
    if d < lo - DEC_AGREE or d > hi + DEC_AGREE:
        raise SystemExit(f"decimal and mpmath disagree on {fn} {x}: {float(d - v)}")
    return lo, hi


def row(fn, x):
    lo, hi = interval(fn, x)
    s = Fraction(2) ** GRID
    l, h = lo * s, hi * s
    return (Fraction(x), math.floor(l), math.ceil(h))


def single(b):
    return Fraction(struct.unpack("<f", struct.pack("<I", b))[0])


def bits(x):
    """The bits of the number of single precision nearest to `x` (positive, finite)."""
    return struct.unpack("<I", struct.pack("<f", float(x)))[0]


def around(c, k):
    """The `k` numbers of single precision below `c` and the `k` above it, and `c` itself
    where it is one, as rationals (negative where `c` is)."""
    neg = c < 0
    c = abs(c)
    b = bits(c)
    while single(b) >= c:
        b -= 1
    while single(b + 1) < c:
        b += 1
    # single(b) < c <= single(b + 1)
    up = b + 1
    out = [single(b - i) for i in range(k)]
    if single(up) == c:
        out.append(c)
        up += 1
    out += [single(up + i) for i in range(k)]
    return [-v for v in out] if neg else out


def tiny():
    out = [Fraction(0)]
    for v in [Fraction(1, 2 ** 149), Fraction(2 ** 23 - 1, 2 ** 149), Fraction(1, 2 ** 126),
              Fraction(1, 2 ** 30), Fraction(1, 2 ** 20), Fraction(1, 2 ** 12), Fraction(1, 2 ** 10)]:
        out += [v, -v]
    return out


def pseudo(seed, counts):
    rng = random.Random(seed)
    out = []
    for count, top in counts:
        got = 0
        while got < count:
            v = struct.unpack("<f", struct.pack("<I", rng.getrandbits(32)))[0]
            if v == v and abs(v) <= top:
                out.append(Fraction(v))
                got += 1
    return out


def pi_value():
    with mpmath.workprec(400):
        return frac(+mpmath.pi)


def radians():
    pi = pi_value()
    out = [Fraction(k, 8) for k in range(-64, 65)]
    for n in range(-200, 201):
        if n == 0:
            continue
        c = pi * n / 2
        out += around(c, 2 if n % 2 else 1)
    for c in (2 * pi, 100 * pi):
        for v in around(c, 4):
            out += [v, -v]
    out += tiny()
    out += [Fraction(11, 7), Fraction(355, 226), Fraction(22, 7), Fraction(355, 113),
            Fraction(103993, 33102), Fraction(1, 3), 1 - Fraction(1, 2 ** 100)]
    out += pseudo(973190, [(150, 314.159), (50, 6.283)])
    for v in [Fraction(2 ** 20), Fraction(10 ** 6), Fraction(2 ** 32)]:
        out += [v, -v]
    return list(dict.fromkeys(out))


def cycles():
    out = [Fraction(k, 16) for k in range(-64, 65)]
    for j in range(-200, 201):
        if j == 0:
            continue
        out += around(Fraction(j, 4), 2 if j % 2 else 1)
    for c in (Fraction(1), Fraction(50)):
        for v in around(c, 4):
            out += [v, -v]
    out += tiny()
    out += [Fraction(1, 3), Fraction(1, 6), Fraction(1, 7), Fraction(1, 12)]
    out += pseudo(973191, [(150, 50.0), (50, 1.0)])
    for v in [Fraction(2 ** 20) + Fraction(1, 8), Fraction(10 ** 6) + Fraction(1, 3), Fraction(2 ** 32)]:
        out += [v, -v]
    return list(dict.fromkeys(out))


HEAD = '''module

import PTXLean.Core
import PTXLean.Instructions

/-!
# The enclosures of the cosine against `mpmath` and `decimal` (generated)

Generated by `scripts/probes/cos-enclosure-vectors.py`; do not edit. Each row is an argument
and an interval `[lo · 2^-200, hi · 2^-200]` that holds the exact value, computed by that
script with `mpmath` at 400 bits (checked against 600 bits, and against a computation of its
own in Python's `decimal`) and rounded outward, or the exact value `1`, `0` or `-1` at `0` and
at a multiple of a quarter turn. An example says, for each of its rows, that the enclosure of
the model contains the interval of the row (`Enclosure.cos` for an argument in radians,
`Enclosure.cosCycles` for one in cycles), and that it is at most `2^-88` wide. The script
says which arguments there are and why.
-/

namespace PTX.Tests.Instructions.CosEnclosure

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
    for fn, args in (("cos", radians()), ("cosCycles", cycles())):
        before = dict(RAN)
        rs = [row(fn, x) for x in args]
        exact = sum(1 for x in args if exact_point(fn, Fraction(x)) is not None)
        total += len(rs)
        print(f"ok    Enclosure.{fn}: {len(rs)} rows, {exact} of them exact points; mpmath ran on "
              f"{RAN['mpmath'] - before['mpmath']} arguments, decimal on {RAN['decimal'] - before['decimal']}")
        out.append(f"\n/-! ### `Enclosure.{fn}`: {len(rs)} arguments -/\n")
        for i in range(0, len(rs), 16):
            body = ",\n".join(f"    ({x.numerator}, {x.denominator}, {l}, {h})" for x, l, h in rs[i:i + 16])
            out.append(f"\nexample : rows Enclosure.{fn} [\n{body}] = true := by\n  decide +kernel\n")
    out.append("\nend PTX.Tests.Instructions.CosEnclosure\n")
    open(OUT, "w").write("".join(out))
    print(f"ok    {total} rows written to {os.path.relpath(OUT, ROOT)}")
    for kind, limit in (("mpmath 400 against 600", "2^-380"), ("decimal against mpmath", "2^-340")):
        d, where = WORST[kind]
        size = f"2^{log2(d):.1f}" if d else "0"
        print(f"ok    the largest discrepancy, {kind}: {size}" +
              (f" ({where[0]} {where[1]})" if where else "") + f"; the script stops above {limit}")


if __name__ == "__main__":
    main()
