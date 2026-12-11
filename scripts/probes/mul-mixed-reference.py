#!/usr/bin/env python3
"""The values that Tests/Instructions/MulMixed.lean asserts for mul.rz.bf16x2.f32x2.f32x2,
computed from the section (9.7.5.4) without the model: in each element the exact product of
the two singles, "convert(a[0:31] * c[0:31]); // Apply rz for output", rounded toward zero
to .bf16 (8 bits of exponent, 7 of fraction, 5.2.3), with exact fractions. Needs no device;
run by hand: python3 scripts/probes/mul-mixed-reference.py. Prints a line beginning with ok
for each case, and fails if a case differs from the tests.
"""
import sys
from fractions import Fraction

NAN = "nan"


def f32(bits):
    """The value of a single-precision encoding: a Fraction, a signed infinity, or NAN."""
    s = -1 if bits >> 31 else 1
    e = (bits >> 23) & 0xff
    m = bits & 0x7fffff
    if e == 0xff:
        return NAN if m else ("inf", s)
    if e == 0:
        return ("zero", s) if m == 0 else s * Fraction(m, 1 << 149)
    return s * Fraction((1 << 23) | m, 1) * Fraction(2) ** (e - 150)


def neg(x):
    return x < 0


def mul(x, y):
    """The exact product, with the signs of zeros and infinities of IEEE 754."""
    if x == NAN or y == NAN:
        return NAN
    sx = x[1] if isinstance(x, tuple) else (-1 if neg(x) else 1)
    sy = y[1] if isinstance(y, tuple) else (-1 if neg(y) else 1)
    s = sx * sy
    xi = isinstance(x, tuple) and x[0] == "inf"
    yi = isinstance(y, tuple) and y[0] == "inf"
    xz = isinstance(x, tuple) and x[0] == "zero"
    yz = isinstance(y, tuple) and y[0] == "zero"
    if (xi and yz) or (xz and yi):
        return NAN
    if xi or yi:
        return ("inf", s)
    if xz or yz:
        return ("zero", s)
    return x * y


def bf16_rz(v):
    """The .bf16 encoding of a value rounded toward zero, or None for a NaN."""
    if v == NAN:
        return None
    if isinstance(v, tuple):
        sign = 0x8000 if v[1] < 0 else 0
        return sign | (0x7f80 if v[0] == "inf" else 0)
    sign = 0x8000 if v < 0 else 0
    a = abs(v)
    # The largest exponent e with 2^e <= a.
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if Fraction(2) ** e > a:
        e -= 1
    if e > 127:
        return sign | 0x7f7f            # beyond the range: the largest finite number
    if e < -126:                        # subnormal: steps of 2^-133
        return sign | int(a / Fraction(2) ** -133)
    frac = int((a / Fraction(2) ** e - 1) * 128)
    return sign | ((e + 127) << 7) | frac


def out(a, c):
    els = []
    for i in range(2):
        r = bf16_rz(mul(f32((a >> 32 * i) & 0xffffffff), f32((c >> 32 * i) & 0xffffffff)))
        if r is None:
            return None
        els.append(r)
    return els[0] | els[1] << 16


# The cases of `out` in Tests/Instructions/MulMixed.lean, with what the tests assert.
CASES = [
    (0x400000003f800000, 0x404000003f800000, 0x40c03f80),
    (0xbf8080003f808000, 0x3f8000003f800000, 0xbf803f80),
    (0x7f7fffff3f7fffff, 0x400000003f7fffff, 0x7f7f3f7f),
    (0xff7fffff80000000, 0x400000003f800000, 0xff7f8000),
    (0x8080000000800000, 0x3a8000003e800000, 0x80000020),
    (0x3f8000007f800000, 0x3f80000040000000, 0x3f807f80),
    (0x7f8000007f800000, 0x0000000040000000, None),
]

bad = 0
for a, c, want in CASES:
    got = out(a, c)
    show = lambda x: "NaN" if x is None else f"{x:#010x}"
    if got == want:
        print(f"ok    {a:#018x} * {c:#018x} = {show(got)}")
    else:
        print(f"FAIL  {a:#018x} * {c:#018x}: reference {show(got)}, tests {show(want)}")
        bad = 1
sys.exit(bad)
