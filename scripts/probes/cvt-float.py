#!/usr/bin/env python3
"""`cvt` with a floating-point type on the device (PTX ISA 9.7.10.24, the first two lines).

```
cvt{.irnd}{.ftz}{.sat}.dtype.atype         d, a;  // integer rounding
cvt{.frnd}{.ftz}{.sat}.dtype.atype         d, a;  // fp rounding

.irnd   = { .rni, .rzi, .rmi, .rpi };
.frnd   = { .rn,  .rz,  .rm,  .rp  };
.dtype = .atype = { .u8, .u16, .u32, .u64, .s8, .s16, .s32, .s64, .bf16, .f16, .f32, .f64 };
```

This runs every form of these two lines with a floating-point type that the model defines
(`forms`, which says which modifiers each pair of types takes; the conversions between two
integer types are `scripts/probes/cvt.py`'s) on the local GPU, the module assembled by
`ptxas -O0`, which is the toolchain the model is of, and compares every result with what the
section says.

**The reference** is computed here, from the text of the spec, with no code of the model, in
exact arithmetic (`fractions`). An operand is decoded into a `Fraction`, a zero with its sign,
an infinity or a NaN by the helpers of `scripts/probes/add-float.py`, with the formats of
`.f16` (5 exponent bits, 10 of fraction) and `.bf16` (8 and 7) added to its two. The rules
taken from the section (`convert`):

* a floating-point number to an integer: rounded to an integer in the mode of `.irnd`
  (Integer Notes: `.rni` to nearest, a tie to even; `.rzi` toward zero; `.rmi` toward minus
  infinity; `.rpi` toward plus infinity), and "clamped to the destination range by default",
  so `.sat` changes nothing; an infinity is the end of the range on its side, a negative
  number below the range of an unsigned type is 0. A NaN is 0, "Otherwise
  1 << (BitWidth(dst) - 1)" where the source is `.f64` or the destination is `.s64` or
  `.u64`;
* an integer to a floating-point number: the integer rounded once in the mode of `.frnd`;
  zero is `+0`; beyond the largest number of the format, the infinity or the largest
  number as the mode says (IEEE 754);
* between floating-point types: with `.frnd` the value rounded once (a narrowing, or between
  `.f16` and `.bf16`), with `.irnd` (the same type) rounded to an integer in the format, a
  zero keeping the sign of the source ("The result is an integral value, stored in
  floating-point format"; IEEE 754 roundToIntegral), and without either the value itself (a
  widening, or the same type); zeros and infinities keep their sign; a NaN gives a NaN, of
  which the section gives no encoding: the result must be some NaN of the format, and what
  the device gives is printed;
* `.ftz` "applies only to single precision (`.f32`) inputs and results": a subnormal `.f32`
  source is a zero of its sign; an `.f32` result below the smallest normal number is a zero
  of its sign. When an `.f32` result is below the smallest normal number the section does
  not say: by its exact value, after rounding in the format, or after rounding to 24 bits
  without a lower bound on the exponent. This reference takes the last, the reading of the
  model (`roundFtz` of `PTXLean/Instructions/Floats.lean`), so here it is not independent
  of the model; the device decides it, and the cases of the source `0x380fffffe0000000`
  (`2^-126 - 2^-150`, which rounds to the smallest normal number in the format) in
  `cvt.rnd.ftz.f32.f64` show that it flushes there in every mode. An `.f16` or `.bf16`
  result is not flushed, nor an `.f16` source;
* `.sat` to a floating-point type "limits the result to the range [0.0, 1.0]. NaN results
  are flushed to positive zero": also `-0` is `+0`;
* a destination register wider than the type: "sign-extended to the destination register
  width for signed integers, and ... zero-extended ... for unsigned, bit-size, and
  floating-point types"; a source register wider than the type: its low bits.

**What is run.** For every form (`forms`, 694 of them) the operands of its source type
(`operands`): zeros, infinities, quiet and signalling NaNs of either sign with payloads, the
smallest and largest subnormal and normal numbers, ties of every rounding to an integer and
beside them, each end of each integer range and beyond it (with `2^63` and `2^64` and their
neighbours), ties of the narrowing to each smaller format and beside them, a double-rounding
trap (`.f64` numbers that round to a tie of `.f16` or `.bf16` when rounded to `.f32` first),
overflow and underflow of a narrowing, subnormal numbers with `.ftz` and without, integers
of 64 bits with many digits to lose, and pseudo-random bits from a fixed seed. These are
run in one data-parallel kernel: thread `i` converts the `i`-th operand of every form.

The forms the inference engine uses are run denser (`DENSE`): `cvt.rn.f32.{s8,u8,s32,u32}`,
`cvt.rzi.s32.f32`, `cvt.rni.s32.f32`, `cvt.f32.f16`, `cvt.rn.f16.f32`, `cvt.f64.f32` and
`cvt.rn.f32.f64`, and `cvt.f32.bf16`, `cvt.rn.f16.s8`, `cvt.rn.bf16.f32`, `cvt.rni.s32.f16`
and `cvt.sat.f32.f32` (which the library's `expf` uses):
every operand of 8 bits, and of 16 bits for `cvt.f32.f16` and `cvt.f32.bf16`; for the wider
sources tens of thousands of operands at the boundaries that matter: top fraction patterns of
every exponent near the range of the narrower format with the bits that are cut off at a
tie, beside it, at zero and full (`.f32` to `.f16`, `.f64` to `.f32`), every exponent of
`.f32` and the integers up to 300 with their halves and quarters (to `.s32`, `.f64` and with
`.sat` to `.f32`), and
integers of every bit length with patterns of low bits (`.s32`, `.u32` to `.f32`).

The operand kinds (`SHAPES`, a kernel of one thread): constants (`0f`, `0d`, a decimal
number, an integer), registers of the bit-size type and wider registers as the source and
as the destination, a special register as the source, components of a vector register as
the source and as the destination (with and without `.sat`), a 128-bit register as the
destination, a guard that holds and one that does not, also where the destination is the
source.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes
it; a case of D3 is also `ok` where the device gives what the section says, which it does on
some runs of the same binary (below, at `DEVIATES`). These are D1 (a component under a guard that does not hold gets the value of the first
one), D2 (`.sat` to a floating-point type with a component as destination is not limited)
and D3 (a signed result of less than 64 bits in a `.b128` register), as for the conversions
between integer types; and D23, the forms of `UNSUPPORTED`: `cvt.rm.ftz.f16.f32`,
`cvt.rp.ftz.f16.f32` and `cvt.rp.ftz.sat.f16.f32` do not flush a subnormal source, and give
on every operand what the form without `.ftz` gives. That differs from the section on a
positive subnormal source under `.rp` and a negative one under `.rm`, and on no other operand
(also not for `cvt.rm.ftz.sat.f16.f32`); the model refuses exactly those operands.

Not run: the registers on which `ptxas` fails (`Cvt.assemblerFails`), which no module can
have, and a special register as the source, which `ptxas` rejects.

  cvt-float.py            compare with the section; exit status 1 on a difference
  cvt-float.py --record   print the shapes with what the device gives beside the section
  cvt-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, random, re, struct, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
af.FMT["f16"] = (5, 10)
af.FMT["bf16"] = (8, 7)
FMT = {"f16": af.F("f16"), "bf16": af.F("bf16"), "f32": af.F32, "f64": af.F64}
decode, encode, round_to, flush, floor_log2 = af.decode, af.encode, af.round_to, af.flush, af.floor_log2

INTS = ["u8", "u16", "u32", "u64", "s8", "s16", "s32", "s64"]
FLOATS = ["bf16", "f16", "f32", "f64"]
TYPES = INTS + FLOATS
IRND = ["rni", "rzi", "rmi", "rpi"]
FRND = ["rn", "rz", "rm", "rp"]
WIDTH = {"u8": 8, "s8": 8, "u16": 16, "s16": 16, "u32": 32, "s32": 32, "u64": 64, "s64": 64,
         "bf16": 16, "f16": 16, "f32": 32, "f64": 64}


def signed(t): return t.startswith("s")
def is_int(t): return t in INTS


def int_range(t):
    w = WIDTH[t]
    return (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed(t) else (0, (1 << w) - 1)


# --- Which forms there are --------------------------------------------------------------------

def valid(d, a, rnd, ftz, sat):
    """The modifiers a pair of types takes, by the Integer and Floating Point Notes, and
    where `ptxas` is narrower than the text, as it is (the header of `Cvt.lean` says which).
    At least one of the types is a floating-point type."""
    if is_int(d) and is_int(a):
        return False
    if ftz and "f32" not in (d, a):
        return False
    if sat and "bf16" in (d, a):        # ptxas: .sat with .bf16 on either side
        return False
    if is_int(d):                         # a floating-point number to an integer
        return rnd in IRND
    if is_int(a):                         # an integer to a floating-point number
        return rnd in FRND
    if d == a:                            # the same type: as it is, or to an integer
        return rnd is None or rnd in IRND
    wd, wa = WIDTH[d], WIDTH[a]
    if wd == wa:                          # .f16 and .bf16: precision is lost both ways
        return rnd in FRND
    if wd < wa:                           # a narrowing
        return rnd in FRND
    return rnd is None                    # a widening


def forms():
    out = []
    for d in TYPES:
        for a in TYPES:
            for rnd in [None] + IRND + FRND:
                for ftz in (False, True):
                    for sat in (False, True):
                        if valid(d, a, rnd, ftz, sat):
                            out.append((d, a, rnd, ftz, sat))
    return out


def text(f):
    d, a, rnd, ftz, sat = f
    return "cvt." + ".".join(x for x in [rnd, "ftz" if ftz else None, "sat" if sat else None, d, a] if x)


# --- The reference ----------------------------------------------------------------------------

def int_round(x, mode):
    """The Fraction `x` rounded to an integer in the mode of `.irnd`."""
    fl = x.numerator // x.denominator
    if mode == "rzi":
        return fl if x >= 0 else -((-x.numerator) // x.denominator)
    if mode == "rmi":
        return fl
    if mode == "rpi":
        return -((-x.numerator) // x.denominator)
    frac = x - fl
    if frac < Fraction(1, 2):
        return fl
    if frac > Fraction(1, 2):
        return fl + 1
    return fl if fl % 2 == 0 else fl + 1


def round_ftz32(x, mode):
    """`.ftz` on an `.f32` result: tiny after rounding to 24 bits without a lower bound on
    the exponent is a zero of its sign."""
    f = FMT["f32"]
    a = abs(x)
    e = floor_log2(a)
    q = Fraction(2) ** (e - f.m)
    n = a / q
    lo = n.numerator // n.denominator
    rem = n - lo
    neg = x < 0
    if rem == 0:
        k = lo
    elif mode == "rn":
        k = lo + 1 if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and lo % 2 == 1) else lo
    elif mode == "rz":
        k = lo
    elif mode == "rm":
        k = lo + 1 if neg else lo
    else:
        k = lo if neg else lo + 1
    if k * q < f.minnorm:
        return ("zero", neg)
    return round_to(f, x, mode)


def as_int(t, bits):
    bits &= (1 << WIDTH[t]) - 1
    if signed(t) and bits >> (WIDTH[t] - 1):
        return bits - (1 << WIDTH[t])
    return bits


def convert(f, x):
    """What the section gives for the form `f` and the source bits `x`: the bits of the
    result in the width of the destination type, or None for a NaN (any NaN)."""
    d, a, rnd, ftz, sat = f
    x &= (1 << WIDTH[a]) - 1
    if is_int(a):
        n = as_int(a, x)
        v = ("zero", False) if n == 0 else ("num", Fraction(n))
    else:
        v = decode(FMT[a], x)
        if ftz and a == "f32":
            v = flush(FMT["f32"], v)
    if is_int(d):
        lo, hi = int_range(d)
        w = WIDTH[d]
        if v[0] == "nan":
            r = (1 << (w - 1)) if (a == "f64" or d in ("u64", "s64")) else 0
        elif v[0] == "inf":
            r = lo if v[1] else hi
        elif v[0] == "zero":
            r = 0
        else:
            r = max(lo, min(hi, int_round(v[1], rnd)))
        return r & ((1 << w) - 1)
    fd = FMT[d]
    if v[0] in ("nan", "inf", "zero"):
        r = v
    elif rnd in IRND:
        k = int_round(v[1], rnd)
        r = ("zero", v[1] < 0) if k == 0 else ("num", Fraction(k))
    elif rnd in FRND:
        r = round_ftz32(v[1], rnd) if (ftz and d == "f32") else round_to(fd, v[1], rnd)
    else:
        r = v
    if ftz and d == "f32":
        r = flush(fd, r)
    if sat:
        if r[0] in ("nan", "zero") or (r[0] == "inf" and r[1]) or (r[0] == "num" and r[1] < 0):
            r = ("zero", False)
        elif r[0] == "inf" or r[1] > 1:
            r = ("num", Fraction(1))
    if r[0] == "nan":
        return None
    return encode(fd, r)


def widen(t, bits, w):
    """A result of type `t` in a register of `w` bits."""
    tw = WIDTH[t]
    if signed(t) and is_int(t) and bits >> (tw - 1):
        bits |= ((1 << w) - 1) ^ ((1 << tw) - 1)
    return bits


def is_nan(t, bits):
    return decode(FMT[t], bits & ((1 << WIDTH[t]) - 1))[0] == "nan"


# --- The operands ---------------------------------------------------------------------------

def num_bits(t, x):
    """The bits of the number `x` of the format `t` (which must hold it)."""
    return af.num(FMT[t], x)


def near(t, x):
    """`x` and, where it is a number of the format, its two neighbours; else the two numbers
    of the format around it. As bits, finite ones only."""
    f = FMT[t]
    out = []
    for mode in ("rz", "rp", "rm"):
        r = round_to(f, Fraction(x), mode) if x != 0 else ("zero", False)
        if r[0] != "inf":
            out.append(encode(f, r))
    b = out[0]
    # The neighbours of a number of the format: one step up and down in magnitude.
    if (b & ((1 << (f.w - 1)) - 1)) != 0:
        out.append(b - 1)
    if ((b + 1) >> f.m) & ((1 << f.e) - 1) != (1 << f.e) - 1:
        out.append(b + 1)
    return out


def float_operands(t, rng, many=False):
    """The operands of a floating-point source type, as bits."""
    f = FMT[t]
    two = Fraction(2)
    S = f.sign
    out = [0, S, f.inf, f.inf | S, 1, 1 | S, (1 << f.m) - 1, ((1 << f.m) - 1) | S,
           num_bits(t, f.minnorm), num_bits(t, f.minnorm) | S,
           num_bits(t, f.maxf), num_bits(t, f.maxf) | S]
    # NaNs: quiet and signalling, of either sign, with payloads.
    q = f.inf | (1 << (f.m - 1))
    out += [q, q | S, q | 1, q | S | ((1 << (f.m - 1)) - 1), f.inf | 1, f.inf | S | 1,
            f.inf | (1 << (f.m - 2)), f.inf | ((1 << f.m) - 1) | S]
    # Ties of a rounding to an integer and beside them; small numbers.
    for x in [Fraction(1, 2), Fraction(3, 2), Fraction(5, 2), Fraction(1), Fraction(2),
              Fraction(1, 4), Fraction(3, 4), Fraction(7, 2), Fraction(2 ** min(f.p, 60) - 1, 2)]:
        for s in (1, -1):
            out += near(t, s * x)
    # Each end of each integer range, and beyond it, with neighbours.
    for e in [7, 8, 15, 16, 31, 32, 63, 64]:
        for x in [two ** e, two ** e - 1, two ** e + 1]:
            if x < f.maxf:
                out += near(t, x)
                out += [b | S for b in near(t, x)]
    # Integers with a fraction, of every size; the largest integer with a fraction.
    for x in [Fraction(2 ** (f.m - 1) + 1, 2), Fraction(2 ** f.m + 1, 2), two ** f.m, two ** f.p]:
        if x < f.maxf:
            out += near(t, x) + [b | S for b in near(t, x)]
    # Subnormal numbers: the smallest, beside it, half the smallest normal.
    out += [2, 2 | S, 3, (1 << (f.m - 1)), (1 << (f.m - 1)) | S, ((1 << (f.m - 1)) + 1) | S]
    # Ties of a narrowing to each smaller format, beside them; overflow and underflow there.
    for u in FLOATS:
        g = FMT[u]
        if WIDTH[u] > WIDTH[t] or u == t or (g.p >= f.p and g.e >= f.e):
            continue
        for s in (1, -1):
            ulp = two ** -g.m
            for x in [1 + ulp / 2, 1 + 3 * ulp / 2, 1 + ulp / 4, 1 + 3 * ulp / 4]:
                if Fraction(x) <= f.maxf:
                    out += [b | (S if s < 0 else 0) for b in near(t, x)]
            # Overflow of the narrowing: the largest number, the tie above it, beyond.
            top = g.maxf
            for x in [top, top + two ** (g.emax - g.p), top + two ** (g.emax - g.p + 1), 2 * top]:
                if x <= f.maxf:
                    out += [b | (S if s < 0 else 0) for b in near(t, x)]
            # Underflow: the smallest subnormal number of the smaller format, half of it, beside.
            for x in [g.minsub, g.minsub / 2, g.minsub * Fraction(3, 2), g.minsub * Fraction(3, 4),
                      g.minnorm, g.minnorm - g.minsub / 2, g.minnorm - g.minsub]:
                if x >= f.minsub:
                    out += [b | (S if s < 0 else 0) for b in near(t, x)]
    # A double-rounding trap: `.f64` numbers just above a tie of `.f16` or `.bf16` that
    # round to that tie in `.f32`, and just below.
    if t == "f64":
        for u in ("f16", "bf16"):
            g = FMT[u]
            for b in [Fraction(1), Fraction(5, 4), two ** -14 if u == "f16" else two ** -126]:
                tie = b * (1 + two ** -(g.m + 1))
                for dlt in [two ** -40, -two ** -40, two ** -30]:
                    out += [num_bits("f64", round_to(f, tie * (1 + dlt), "rn")[1])]
                    out += [num_bits("f64", round_to(f, tie * (1 + dlt), "rn")[1]) | S]
    # Pseudo-random bits.
    for _ in range(300 if many else 16):
        out.append(rng.getrandbits(f.w))
    return list(dict.fromkeys(b & ((1 << f.w) - 1) for b in out))


def int_operands(t, rng, many=False):
    """The operands of an integer source type, as bits: zero, small numbers, the ends of the
    range, every power of two and its neighbours, numbers with more significant bits than
    `.bf16`, `.f16`, `.f32` and `.f64` hold (at a tie of each and beside it), and
    pseudo-random bits."""
    w = WIDTH[t]
    lo, hi = int_range(t)
    vals = [0, 1, 2, 3, lo, hi, lo + 1, hi - 1, -1, -2]
    for e in range(1, w):
        vals += [1 << e, (1 << e) - 1, (1 << e) + 1, -(1 << e), -((1 << e) - 1)]
    for p in (8, 11, 24, 53):            # the precision of each format
        for e in range(p, w):
            k = e - p                       # the bits below the last one the format keeps
            for x in [(1 << e) | (1 << k), (1 << e) | (1 << k) | 1, (1 << e) | (3 << k),
                      (1 << e) | ((1 << k) - 1), (1 << e) | (1 << (k + 1)) | (1 << k)]:
                vals += [x, -x]
            if not many and e > p + 2 and e < w - 2:
                break
    vals += [rng.getrandbits(w) for _ in range(200 if many else 16)]
    return list(dict.fromkeys(v & ((1 << w) - 1) for v in vals))


_BASE = {}


def operands(t, rng=None, many=False):
    """The operands of a source type; without `many` the same list for every form."""
    if many:
        return int_operands(t, rng, True) if is_int(t) else float_operands(t, rng, True)
    if t not in _BASE:
        r = random.Random(sum(ord(c) for c in t) * 7919)
        _BASE[t] = int_operands(t, r) if is_int(t) else float_operands(t, r)
    return _BASE[t]


def all_bits(w):
    return list(range(1 << w))


def dense_f32_for_f16():
    """`.f32` numbers near the range of `.f16`: every top fraction pattern of 6 bits, the
    two lowest bits `.f16` keeps, and the 13 bits it cuts off at zero, at a tie, beside it
    and full, for every exponent from below the smallest subnormal `.f16` number to above
    the largest, of either sign."""
    out = []
    lows = [0x0000, 0x1000, 0x0fff, 0x1001, 0x1fff, 0x0001, 0x0800, 0x1800]
    for s in (0, 1):
        for e in range(96, 146):
            for top in range(0, 64, 8):
                for keep in range(4):
                    for low in lows:
                        out.append((s << 31) | (e << 23) | (top << 17) | (keep << 13) | low)
    return out


def dense_f64_for_f32():
    """`.f64` numbers near the range of `.f32`, in the same way: 29 bits cut off."""
    out = []
    lows = [0, 1 << 28, (1 << 28) - 1, (1 << 28) + 1, (1 << 29) - 1, 1, 1 << 27, 3 << 27]
    for s in (0, 1):
        for e in list(range(1023 - 152, 1023 - 120)) + list(range(1023 - 4, 1023 + 4)) + \
                list(range(1023 + 120, 1023 + 130)):
            for top in range(0, 32, 4):
                for keep in range(4):
                    for low in lows:
                        out.append((s << 63) | (e << 52) | (top << 47) | (keep << 29) | low)
    return out


def dense_ints(t, rng):
    """Integers of every bit length with patterns of low bits, for a 32-bit source."""
    w = WIDTH[t]
    out = []
    for e in range(w):
        for low in range(64):
            x = (1 << e) | (low & ((1 << e) - 1)) | (rng.getrandbits(e) & ~63 if e > 6 else 0)
            out += [x, (-x) & ((1 << w) - 1)]
            y = (1 << e) | ((low << max(0, e - 30)) & ((1 << e) - 1))
            out += [y, (-y) & ((1 << w) - 1)]
    out += [rng.getrandbits(w) for _ in range(4000)]
    return list(dict.fromkeys(out))


def dense_f32_for_int(rng):
    """`.f32` numbers for a conversion to `.s32`: around every integer up to 2^24, ties of
    rounding to an integer, and every exponent."""
    f = FMT["f32"]
    out = []
    for e in range(0, 256):
        for top in range(0, 16, 3):
            for low in [0, 1, (1 << 19) - 1, 1 << 18]:
                out += [(e << 23) | (top << 19) | low, (1 << 31) | (e << 23) | (top << 19) | low]
    for k in range(-300, 301):
        for x in [Fraction(k), Fraction(2 * k + 1, 2), Fraction(4 * k + 1, 4), Fraction(4 * k + 3, 4)]:
            if x != 0:
                out.append(num_bits("f32", x))
    for e in range(10, 32):
        for k in range(-3, 4):
            for x in [Fraction(2 ** e + k * 2 ** max(0, e - 23)), Fraction(2 ** e + k) / 2]:
                if x != 0 and abs(x) < f.maxf:
                    out.append(encode(f, round_to(f, x, "rn")))
                    out.append(encode(f, round_to(f, -x, "rn")))
    out += [rng.getrandbits(32) for _ in range(1000)]
    return list(dict.fromkeys(out))


# The forms the inference engine uses, with their operands.
def dense_operands(f, rng):
    d, a, rnd, ftz, sat = f
    if a in ("u8", "s8") or f in [("f32", "f16", None, False, False), ("f32", "bf16", None, False, False)]:
        return all_bits(WIDTH[a])
    if f == ("f16", "f32", "rn", False, False):
        return dense_f32_for_f16() + operands("f32", rng, True)
    if f == ("f32", "f64", "rn", False, False):
        return dense_f64_for_f32() + operands("f64", rng, True)
    if f == ("f64", "f32", None, False, False):
        return dense_f32_for_int(rng) + operands("f32", rng, True)
    if a in ("s32", "u32"):
        return dense_ints(a, rng)
    if a == "f32":
        return dense_f32_for_int(rng) + operands("f32", rng, True)
    return operands(a, rng, True)


DENSE = [("f32", "s8", "rn", False, False), ("f32", "u8", "rn", False, False),
         ("f32", "s32", "rn", False, False), ("f32", "u32", "rn", False, False),
         ("s32", "f32", "rzi", False, False), ("s32", "f32", "rni", False, False),
         ("f32", "f16", None, False, False), ("f16", "f32", "rn", False, False),
         ("f64", "f32", None, False, False), ("f32", "f64", "rn", False, False),
         # Also every operand of 8 and 16 bits in these.
         ("f32", "bf16", None, False, False), ("f16", "s8", "rn", False, False),
         ("bf16", "f32", "rn", False, False), ("s32", "f16", "rni", False, False),
         # `cvt.sat.f32.f32`, which the library's `expf` uses.
         ("f32", "f32", None, False, True)]


def runs():
    """Each form with its operands: [(form, [bits])], the same on every run."""
    out = []
    for f in forms():
        rng = random.Random(hash_form(f))
        ops = dense_operands(f, rng) if f in DENSE else operands(f[1])
        out.append((f, ops))
    return out


def hash_form(f):
    """A seed for the form that does not depend on Python's hash."""
    return sum(ord(c) * 31 ** i for i, c in enumerate(text(f))) % (2 ** 31)


# --- The device: every form on its operands -----------------------------------------------------

def reg_of(t):
    """The register of the kernel for a type: its own, `.b16` for `.bf16`, and for a
    destination of 8 bits a register of 32 (wider, which `cvt` allows)."""
    return "b16" if t == "bf16" else t


def dst_reg(t, a=None):
    """With `.bf16` on either side `ptxas` takes no register wider than the types."""
    if a == "bf16" or t == "bf16":
        return reg_of(t)
    return {"u8": "u32", "s8": "s32"}.get(t, reg_of(t))


def reg_width(r):
    return int(re.sub(r"\D", "", r))


def bulk_kernel(batch):
    """One module for a batch of (form, operands): thread `i` converts the `i`-th operand of
    every form that has one. The operands are an array of the module, 8 bytes each; every
    result has 8 bytes of the buffer."""
    n_all = sum(len(ops) for _, ops in batch)
    data = [x for _, ops in batch for x in ops]
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             f".global .align 8 .b64 inp[{n_all}] = {{" + ", ".join(str(x) for x in data) + "};",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf, %in, %i64, %ia, %io; .reg .u32 %i, %t, %c; .reg .pred %p;"]
    regs = sorted({reg_of(f[1]) for f, _ in batch} | {dst_reg(f[0], f[1]) for f, _ in batch})
    for r in regs:
        lines.append(f" .reg .{r} %s_{r}, %d_{r};")
    lines += [" ld.param.u64 %buf, [pbuf]; mov.u64 %in, inp;",
              " mov.u32 %t, %tid.x; mov.u32 %c, %ctaid.x;",
              " mad.lo.u32 %i, %c, 256, %t;", " cvt.u64.u32 %i64, %i;", " shl.b64 %i64, %i64, 3;"]
    at = 0
    places = []
    for j, (f, ops) in enumerate(batch):
        d, a = f[0], f[1]
        n = len(ops)
        ra, rd = reg_of(a), dst_reg(d, a)
        places.append(at)
        wa, wd = reg_width(ra), reg_width(rd)
        ld = "u8" if wa == 8 else f"b{wa}"
        st = "u8" if wd == 8 else f"b{wd}"
        lines += [f" setp.lt.u32 %p, %i, {n};", f" @!%p bra skip{j};",
                  f" add.u64 %ia, %in, {8 * at}; add.u64 %ia, %ia, %i64;",
                  f" ld.global.{ld} %s_{ra}, [%ia];",
                  f" {text(f)} %d_{rd}, %s_{ra};",
                  f" add.u64 %io, %buf, {8 * at}; add.u64 %io, %io, %i64;",
                  f" st.global.{st} [%io], %d_{rd};",
                  f"skip{j}:"]
        at += n
    lines += [" ret;", "}"]
    return "\n".join(lines) + "\n", places, 8 * at


def run_bulk(batch, opt, runner):
    src, image = os.path.join(TMP, "bulk.ptx"), os.path.join(TMP, "bulk.o")
    code, places, size = bulk_kernel(batch)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    n = max(len(ops) for _, ops in batch)
    blocks = (n + 255) // 256
    res = subprocess.run([runner, image, "k", "", str(size), str(blocks), "1", "1",
                          "256", "1", "1"], capture_output=True, text=True, check=True).stdout
    buf = bytes.fromhex("".join(res.split()))
    got = []
    for (f, ops), at in zip(batch, places):
        w = reg_width(dst_reg(f[0], f[1]))
        got.append([v & ((1 << w) - 1) for v in struct.unpack_from(f"<{len(ops)}Q", buf, 8 * at)])
    return got


def build_runner():
    runner = os.path.join(TMP, "ptxrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "ptxrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    return runner


def bulk(opt="-O0", todo=None):
    """Every form on its operands: [(form, operands, results)]. A module has at most 90,000
    operands, so that its image fits the runner (1 MB)."""
    runner = build_runner()
    todo = runs() if todo is None else todo
    out, batch, size = [], [], 0
    for item in todo + [None]:
        if item is not None and (not batch or size + len(item[1]) <= 90000):
            batch.append(item)
            size += len(item[1])
            continue
        if batch:
            for (f, ops), res in zip(batch, run_bulk(batch, opt, runner)):
                out.append((f, ops, res))
        batch, size = ([item], len(item[1])) if item is not None else ([], 0)
    return out


def agrees(f, x, got):
    """The device's bits in the register of the destination are what the section gives:
    the result widened to the register, and for a NaN some NaN, zero-extended."""
    d = f[0]
    want = convert(f, x)
    if want is None:
        return got >> WIDTH[d] == 0 and is_nan(d, got)
    return got == widen(d, want, reg_width(dst_reg(d, f[1])))


# --- The operand kinds: a kernel of one thread ------------------------------------------------

BEFORE = {8: 0x0a, 16: 0x0b0a, 32: 0x0d0c0b0a, 64: 0x0d0c0b0a0d0c0b0a, 128: (0x0d0c0b0a0d0c0b0a << 64) | 0x0d0c0b0a0d0c0b0a}
OTHER = {16: 0x1111, 32: 0x11111111, 64: 0x1111111111111111}


def shape(form, src, dst="reg", guard=None, rs=None, rd=None):
    """One instruction of a form with an operand kind: `src` is ("reg", bits), ("comp",
    bits, comp, vec), ("const", text) or ("sreg", name); `dst` is "reg", "same" (the register
    of the source), ("comp", comp, vec) or "b128"; `rs`, `rd` the types of the registers."""
    d, a = form[0], form[1]
    return {"form": form, "src": src, "dst": dst, "guard": guard,
            "rs": rs or reg_of(a), "rd": rd or ("b128" if dst == "b128" else dst_reg(d, a))}


def shape_name(k):
    f = k["form"]
    s = k["src"]
    src = {"reg": lambda: f"{s[1]:#x}", "comp": lambda: f"{s[1]:#x} in .{s[2]} of a .{s[3]}",
           "const": lambda: f"const {s[1]}", "sreg": lambda: s[1]}[s[0]]()
    dst = k["dst"]
    where = "" if dst == "reg" else " to the source" if dst == "same" else \
        " to a .b128 register" if dst == "b128" else f" to .{dst[1]} of a .{dst[2]}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    regs = ""
    if k["rs"] != reg_of(f[1]) or (k["rd"] != dst_reg(f[0], f[1]) and dst != "b128"):
        regs = f" with registers .{k['rd']}, .{k['rs']}"
    return f"{text(f)} {src}{where}{g}{regs}"


def const_value(a, c):
    """What the instruction reads for a constant of the source type `a`. A `0f` constant is
    its 32 bits, a `0d` constant its 64 bits; a decimal one is a double, converted to the
    nearest number of a single-precision type; an integer constant is its low bits."""
    if c.startswith("0f"):
        return int(c[2:], 16)
    if c.startswith("0d"):
        d = int(c[2:], 16)
        return d if a == "f64" else af.const_bits("f32", ("0d", c))
    if re.fullmatch(r"-?(\d+|0x[0-9a-f]+)", c):
        return int(c, 0) & ((1 << WIDTH[a]) - 1)
    return af.const_bits(a, ("dec", c))


def source_bits(k):
    s = k["src"]
    a = k["form"][1]
    if s[0] in ("reg", "comp"):
        return s[1] & ((1 << WIDTH[a]) - 1)
    if s[0] == "const":
        return const_value(a, s[1])
    return {"%laneid": 0, "%tid.x": 0, "%lanemask_ge": 0xffffffff}[s[1]] & ((1 << WIDTH[a]) - 1)


def expected(k):
    """What the section gives in the destination register, or None for a NaN."""
    w = reg_width(k["rd"])
    if k["guard"] is False:
        if k["dst"] == "same":
            return k["src"][1]
        return BEFORE[w]
    r = convert(k["form"], source_bits(k))
    return None if r is None else widen(k["form"][0], r, w)


def shape_kernel(cases):
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32; .reg .b64 %o64; .reg .b128 %o128;"]
    regs = sorted({k["rs"] for k in cases} | {k["rd"] for k in cases})
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
        if t not in ("b128", "u8", "s8"):
            lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
            if reg_width(t) <= 32:
                lines.append(f" .reg .v4 .{t} %w_{t}, %wa_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    for i, k in enumerate(cases):
        f = k["form"]
        s = k["src"]
        ws, wd = reg_width(k["rs"]), reg_width(k["rd"])
        if s[0] == "const":
            src = s[1]
        elif s[0] == "sreg":
            src = s[1]
        else:
            reg = f"%a_{k['rs']}"
            ld = "u8" if ws == 8 else f"b{ws}"
            if ws == 128:
                body.append(f" ld.global.b64 %o64, [%buf+{slot(s[1] & (2 ** 64 - 1))}]; mov.b128 {reg}, {{%o64, %o64}};")
            else:
                body.append(f" ld.global.{ld} {reg}, [%buf+{slot(s[1])}];")
            if s[0] == "comp":
                comp, vec = s[2], s[3]
                v = f"%{'va' if vec == 'v2' else 'wa'}_{k['rs']}"
                for c in (["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]):
                    if c != comp:
                        body.append(f" mov.b{ws} {v}.{c}, {OTHER[ws]};")
                body.append(f" mov.b{ws} {v}.{comp}, {reg};")
                src = f"{v}.{comp}"
            else:
                src = reg
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] == "same":
            dst = src
        elif k["dst"] == "reg":
            dst = f"%d_{k['rd']}"
            body.append(f" mov.b{wd} {dst}, {BEFORE[wd]};")
        elif k["dst"] == "b128":
            dst = f"%d_{k['rd']}"
            body.append(f" mov.b64 %o64, {BEFORE[64]}; mov.b128 {dst}, {{%o64, %o64}};")
        else:
            _, comp, vec = k["dst"]
            v = f"%{'v' if vec == 'v2' else 'w'}_{k['rd']}"
            comps = ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]
            # Each component starts with a value of its own.
            for j, c in enumerate(comps):
                if c != comp:
                    val = OTHER[wd] * (j + 1) & ((1 << wd) - 1)
                    body.append(f" mov.b{wd} {v}.{c}, {val};")
                    others.append((f"{v}.{c}", val))
            dst = f"{v}.{comp}"
            body.append(f" mov.b{wd} {dst}, {BEFORE[wd]};")
        body.append(f" {guard}{text(f)} {dst}, {src};")
        base = 48 * i
        if wd == 128:
            body.append(f" st.global.b128 [%buf+OUT+{base}], {dst};")
        else:
            body.append(f" mov.b{wd} %o{wd}, {dst}; st.global.b{wd} [%buf+OUT+{base}], %o{wd};")
        for j, (o, _) in enumerate(others):
            body.append(f" mov.b{wd} %o{wd}, {o}; st.global.b{wd} [%buf+OUT+{base + 16 + 8 * j}], %o{wd};")
    out = 8 * len(mem)
    out = (out + 15) // 16 * 16
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run_shapes(cases, opt):
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for c0 in range(0, len(cases), 400):
        part = cases[c0:c0 + 400]
        src, image = os.path.join(TMP, "shapes.ptx"), os.path.join(TMP, "shapes.o")
        code, mem, out = shape_kernel(part)
        open(src, "w").write(code)
        subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
        size = out + 48 * len(part)
        hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
        res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                             capture_output=True, text=True, check=True).stdout
        data = bytes(int(x, 16) for x in res.split())
        for i, k in enumerate(part):
            wd = reg_width(k["rd"])
            lo, hi = struct.unpack_from("<QQ", data, out + 48 * i)
            v = lo | (hi << 64) if wd == 128 else lo & ((1 << wd) - 1)
            oth = [struct.unpack_from("<Q", data, out + 48 * i + 16 + 8 * j)[0] & ((1 << wd) - 1)
                   for j in range(3)]
            got.append((v, oth))
    return got


def F(d, a, rnd=None, ftz=False, sat=False):
    f = (d, a, rnd, ftz, sat)
    assert valid(*f), f
    return f


def n(t, x):
    """The number of the format `t` nearest to `x`, as bits."""
    x = Fraction(x)
    return 0 if x == 0 else encode(FMT[t], round_to(FMT[t], x, "rn"))


def build_shapes():
    out = []
    # Constants as the source.
    for f, cs in [(F("f32", "s32", "rn"), ["5", "-5", "2147483647", "0x80000000"]),
                  (F("f32", "u8", "rn"), ["300", "-1"]),
                  (F("f64", "u64", "rn"), ["18446744073709551615"]),
                  (F("s32", "f32", "rzi"), ["0f3fc00000", "0fbfc00000", "0f7fc00000", "0f4f000000",
                                           "0d3ff8000000000000", "0d41e0000000200000", "1.5", "0.1", "-2.5"]),
                  (F("s32", "f32", "rni"), ["0f40200000", "0f3f000000", "2.5"]),
                  (F("f64", "f32"), ["0f3dcccccd", "0d3fb999999999999a", "0.1", "0f7f800001"]),
                  (F("f16", "f32", "rn"), ["0f3f801000", "0f47800000", "0.1"]),
                  (F("f32", "f64", "rn"), ["0d3fb999999999999a", "0.1", "0d7ff0000000000001"]),
                  (F("s64", "f64", "rzi"), ["0d43e0000000000000", "-1e300"]),
                  (F("f32", "f32", "rni"), ["0f40200000", "2.5"])]:
        for c in cs:
            out.append(shape(f, ("const", c)))
    # Registers of the bit-size type, and wider registers.
    out += [shape(F("f32", "s32", "rn"), ("reg", 0xfffffffb), rs="b32", rd="b32"),
            shape(F("f32", "s32", "rn"), ("reg", 0x00000007fffffffb), rs="b64", rd="b64"),
            shape(F("f32", "s8", "rn"), ("reg", 0x12345680), rs="s32"),
            shape(F("f32", "u8", "rn"), ("reg", 0x12345680), rs="b64"),
            shape(F("s32", "f32", "rzi"), ("reg", n("f32", -7.5)), rs="b32", rd="b32"),
            shape(F("s32", "f32", "rzi"), ("reg", 0x12345678c0f00000), rs="b64", rd="b64"),
            shape(F("s8", "f32", "rzi"), ("reg", n("f32", -7.5)), rd="s32"),
            shape(F("s8", "f32", "rzi"), ("reg", n("f32", -7.5)), rd="u32"),
            shape(F("s8", "f32", "rzi"), ("reg", n("f32", -7.5)), rd="b64"),
            shape(F("u8", "f32", "rzi"), ("reg", n("f32", 300)), rd="u16"),
            shape(F("s16", "f64", "rni"), ("reg", n("f64", -2.5)), rd="s32"),
            shape(F("f16", "f32", "rn"), ("reg", n("f32", -1.5)), rd="b32"),
            shape(F("f16", "f32", "rn"), ("reg", n("f32", -1.5)), rd="b64"),
            shape(F("f32", "f16"), ("reg", 0x1234bc00), rs="b32"),
            shape(F("f32", "f16"), ("reg", 0xbc00), rs="b16", rd="b64"),
            shape(F("f64", "f32"), ("reg", 0x1234567840490fdb), rs="b64"),
            shape(F("f32", "f64", "rn"), ("reg", n("f64", 0.1)), rs="b64", rd="b64"),
            shape(F("bf16", "f32", "rn"), ("reg", n("f32", 0.1)), rs="b32"),
            shape(F("f32", "bf16"), ("reg", 0xbfc0)),
            shape(F("s16", "bf16", "rni"), ("reg", 0xc2fe), rd="s16"),
            shape(F("bf16", "u32", "rn"), ("reg", 0x01000001), rs="b32"),
            # As `nvcc -ptx` writes them: the operands in registers of the bit-size types.
            shape(F("f32", "u32", "rn"), ("reg", 0xffffffff), rs="b32", rd="b32"),
            shape(F("f32", "s32", "rn"), ("reg", 0x80000001), rs="b32", rd="b32"),
            shape(F("f16", "f32", "rn"), ("reg", n("f32", 0.1)), rs="b32", rd="b16"),
            shape(F("f32", "f16"), ("reg", 0x3555), rs="b16", rd="b32"),
            shape(F("f32", "f32", None, False, True), ("reg", n("f32", 1.5)), rs="b32", rd="b32"),
            shape(F("f32", "f32", None, False, True), ("reg", 0xbf000000), rs="b32", rd="b32"),
            shape(F("f32", "f32", None, False, True), ("reg", 0x80000000), rs="b32", rd="b32"),
            shape(F("f32", "f32", None, False, True), ("reg", 0xffc00000), rs="b32", rd="b32"),
            # A `.b128` register as the source: its low bits.
            shape(F("f32", "s32", "rn"), ("reg", 0x100000001), rs="b128"),
            shape(F("f32", "f64", "rn"), ("reg", n("f64", 0.1)), rs="b128"),
            shape(F("s32", "f32", "rzi"), ("reg", 0x12345678c0200000), rs="b128")]
    # Components of a vector register as the source.
    for f, x, rs in [(F("f32", "s32", "rn"), 0xfffffff9, "s32"), (F("s32", "f32", "rni"), n("f32", 2.5), "f32"),
                     (F("f64", "f32"), n("f32", 0.1), "f32"), (F("f32", "f64", "rn"), n("f64", 0.1), "f64"),
                     (F("f32", "f16"), 0x3555, "f16")]:
        out += [shape(f, ("comp", x, "y", "v2"), rs=rs), shape(f, ("comp", x, "x", "v2"), rs=rs)]
        if WIDTH[f[1]] <= 32:
            out += [shape(f, ("comp", x, "z", "v4"), rs=rs)]
    # Components of a vector register as the destination, without a guard and under one;
    # `.sat` with a component; a result out of the range of the integer type.
    comp_forms = [(F("f32", "s32", "rn"), [0x7fffffff, 0xfffffff9]),
                  (F("s32", "f32", "rzi"), [n("f32", 3e9), n("f32", -2.5), 0x7fc00000]),
                  (F("s32", "f32", "rni"), [n("f32", -3e9), n("f32", 2.5), 0x7fc00000]),
                  (F("u32", "f32", "rzi"), [n("f32", -2.5), n("f32", 5e9), 0x7fc00000]),
                  (F("u16", "f32", "rni"), [n("f32", 70000), n("f32", -1), 0x7fc00000]),
                  (F("s16", "f64", "rzi"), [n("f64", 40000), n("f64", -40000), 0x7ff8000000000000]),
                  (F("f32", "f16"), [0x3555, 0x7c01]),
                  (F("f16", "f32", "rn"), [n("f32", 1e6), n("f32", 0.1)]),
                  (F("f64", "f32"), [n("f32", 0.1)]),
                  (F("f32", "f64", "rn"), [n("f64", 0.1), n("f64", 1e300)]),
                  (F("f32", "f32", "rni", True), [n("f32", 2.5), 0x00400000]),
                  (F("s32", "f32", "rzi", False, True), [n("f32", 3e9), n("f32", -3e9), 0x7fc00000]),
                  (F("u32", "f32", "rzi", False, True), [n("f32", -2.5), n("f32", 5e9), 0x7fc00000]),
                  (F("u16", "f32", "rni", False, True), [n("f32", 70000), n("f32", -1), 0x7fc00000]),
                  (F("s16", "f16", "rpi", False, True), [0x7bff, 0xfbff, 0x7e00]),
                  (F("u64", "f64", "rmi", False, True), [n("f64", -0.5), n("f64", 2 ** 65), 0x7ff8000000000000]),
                  (F("s64", "f32", "rni", False, True), [n("f32", -2 ** 70), n("f32", 2 ** 63), 0x7fc00000]),
                  (F("u16", "f64", "rzi", False, True), [n("f64", 65535.9), n("f64", 65536), 0x7ff8000000000000]),
                  (F("s32", "f32", "rzi", True, True), [0x80000001, n("f32", 2 ** 31), 0x7fc00000]),
                  (F("f32", "s32", "rn", False, True), [5, 0xfffffff9]),
                  (F("f32", "f32", None, False, True), [n("f32", 1.5), n("f32", -0.5), 0x7fc00000]),
                  (F("f16", "f32", "rn", False, True), [n("f32", 1.5), n("f32", -0.5), 0x7fc00000]),
                  (F("f64", "f32", None, False, True), [n("f32", 2.5), n("f32", -0.5)])]
    for f, xs in comp_forms:
        rd = reg_of(f[0])
        for x in xs:
            for comp, vec in [("y", "v2"), ("x", "v2")] + ([("w", "v4")] if WIDTH[f[0]] <= 32 else []):
                for g in (None, True, False):
                    out.append(shape(f, ("reg", x), dst=("comp", comp, vec), guard=g, rd=rd))
    # A 128-bit register as the destination (D3).
    for f, x in [(F("s32", "f32", "rzi"), n("f32", -2.5)), (F("s16", "f32", "rni"), n("f32", -2.5)),
                 (F("s64", "f64", "rzi"), n("f64", -2.5)), (F("u32", "f32", "rzi"), n("f32", 2.5)),
                 (F("f32", "s32", "rn"), 0xfffffff9), (F("f64", "f32"), n("f32", -0.1)),
                 (F("f16", "f32", "rn"), n("f32", -0.1)), (F("s64", "f32", "rzi"), n("f32", -2.5)),
                 (F("u8", "f64", "rni"), n("f64", 300)), (F("f16", "u64", "rn"), 7),
                 (F("f64", "f16"), 0xbc00), (F("u64", "f32", "rpi"), 0x00000001)]:
        out += [shape(f, ("reg", x), dst="b128")]
    # The boundary of `.ftz` on an `.f32` result: `2^-126 - 2^-150`, which rounds to the
    # smallest normal number in the format and is below it rounded to 24 bits without a
    # lower bound on the exponent (`round_ftz32`), in each mode, with `.ftz` and without.
    for rnd in FRND:
        for ftz in (False, True):
            out.append(shape(F("f32", "f64", rnd, ftz), ("reg", 0x380fffffe0000000)))
            out.append(shape(F("f32", "f64", rnd, ftz), ("reg", 0xb80fffffe0000000)))
    # A guard that holds and one that does not, also where the destination is the source.
    for f, x in [(F("f32", "s32", "rn"), 0xfffffff9), (F("s32", "f32", "rzi"), n("f32", -2.5)),
                 (F("f16", "f32", "rn"), n("f32", 0.1)), (F("f64", "f32"), n("f32", 0.1))]:
        out += [shape(f, ("reg", x), guard=True), shape(f, ("reg", x), guard=False)]
    for f, x in [(F("f32", "f32", "rni"), n("f32", 2.5)), (F("f64", "f64", "rzi"), n("f64", -2.5)),
                 (F("f32", "f32", None, True), 0x00000001)]:
        out += [shape(f, ("reg", x), dst="same"), shape(f, ("reg", x), dst="same", guard=False),
                shape(f, ("reg", x), dst="same", guard=True)]
    names = [shape_name(k) for k in out]
    assert len(names) == len(set(names)), [x for x in names if names.count(x) > 1]
    return out


SHAPES = build_shapes()


def deviates(k):
    """What the device was seen to give where it does not do what the section says, with the
    entry of `docs/deviations.md`; None elsewhere."""
    return DEVIATES.get(shape_name(k))


# What the device was seen to give (2026-12-09), and the entry of `docs/deviations.md`:
# D1, a component under a guard that does not hold gets the value of the first one; D2,
# `.sat` to a floating-point type with a component as destination does not limit the
# result; D3, a signed result of less than 64 bits in a `.b128` register is extended by its
# sign to 64 bits and by zeros from there.
#
# The upper half of D3 is not the same on every run: in one run of the full check on
# 2026-12-10 both cases gave ones there, which is what the section says, and in eight other
# runs of the same day, of the same binary (`ptxas -O0`), zeros. The conversions between
# integer types do the same (`scripts/probes/cvt.py`, 6 of 120 runs). So a case of D3 is
# `ok` with either result, and the line says which the run gave.
DEVIATES = {
    'cvt.rni.s32.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.s32.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.u32.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.u32.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.u16.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rni.u16.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.s16.f64 0x7ff8000000000000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.s16.f64 0x7ff8000000000000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.sat.u32.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.u32.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.sat.u16.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rni.sat.u16.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rni.sat.s64.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.rzi.sat.u16.f64 0x7ff8000000000000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.sat.u16.f64 0x7ff8000000000000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.ftz.sat.s32.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.ftz.sat.s32.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.f32.s32 0x7fffffff to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.f32.s32 0x7fffffff to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.f32.s32 0xfffffff9 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.f32.s32 0xfffffff9 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.s32.f32 0x4f32d05e to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.s32.f32 0x4f32d05e to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.s32.f32 0xc0200000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.s32.f32 0xc0200000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.s32.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.s32.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.s32.f32 0xcf32d05e to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.s32.f32 0xcf32d05e to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.s32.f32 0x40200000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.s32.f32 0x40200000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.u32.f32 0xc0200000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.u32.f32 0xc0200000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.u32.f32 0x4f9502f9 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.u32.f32 0x4f9502f9 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.u16.f32 0x4788b800 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rni.u16.f32 0x4788b800 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rni.u16.f32 0xbf800000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rni.u16.f32 0xbf800000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.s16.f64 0x40e3880000000000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.s16.f64 0x40e3880000000000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.s16.f64 0xc0e3880000000000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.s16.f64 0xc0e3880000000000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.f32.f16 0x3555 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.f32.f16 0x3555 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.f32.f16 0x7c01 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.f32.f16 0x7c01 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.f16.f32 0x49742400 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rn.f16.f32 0x49742400 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rn.f16.f32 0x3dcccccd to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rn.f16.f32 0x3dcccccd to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.f64.f32 0x3dcccccd to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.rn.f32.f64 0x3fb999999999999a to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.f32.f64 0x3fb999999999999a to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.f32.f64 0x7e37e43c8800759c to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.f32.f64 0x7e37e43c8800759c to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.ftz.f32.f32 0x40200000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.ftz.f32.f32 0x40200000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.ftz.f32.f32 0x400000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.ftz.f32.f32 0x400000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.s32.f32 0x4f32d05e to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.s32.f32 0x4f32d05e to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.s32.f32 0xcf32d05e to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.s32.f32 0xcf32d05e to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.s32.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.s32.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.u32.f32 0xc0200000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.u32.f32 0xc0200000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.u32.f32 0x4f9502f9 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.sat.u32.f32 0x4f9502f9 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rni.sat.u16.f32 0x4788b800 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rni.sat.u16.f32 0x4788b800 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rni.sat.u16.f32 0xbf800000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rni.sat.u16.f32 0xbf800000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rpi.sat.s16.f16 0x7bff to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rpi.sat.s16.f16 0x7bff to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rpi.sat.s16.f16 0xfbff to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rpi.sat.s16.f16 0xfbff to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rpi.sat.s16.f16 0x7e00 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rpi.sat.s16.f16 0x7e00 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rmi.sat.u64.f64 0xbfe0000000000000 to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.rmi.sat.u64.f64 0x4400000000000000 to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.rmi.sat.u64.f64 0x7ff8000000000000 to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.rni.sat.s64.f32 0xe2800000 to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.rni.sat.s64.f32 0x5f000000 to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.rzi.sat.u16.f64 0x40effffccccccccd to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.sat.u16.f64 0x40effffccccccccd to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.sat.u16.f64 0x40f0000000000000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.sat.u16.f64 0x40f0000000000000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rzi.ftz.sat.s32.f32 0x80000001 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.ftz.sat.s32.f32 0x80000001 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.ftz.sat.s32.f32 0x4f000000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rzi.ftz.sat.s32.f32 0x4f000000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.sat.f32.s32 0x5 to .y of a .v2': (0x40a00000, 'D2'),
    'cvt.rn.sat.f32.s32 0x5 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.sat.f32.s32 0x5 to .x of a .v2': (0x40a00000, 'D2'),
    'cvt.rn.sat.f32.s32 0x5 to .w of a .v4': (0x40a00000, 'D2'),
    'cvt.rn.sat.f32.s32 0x5 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.sat.f32.s32 0xfffffff9 to .y of a .v2': (0xc0e00000, 'D2'),
    'cvt.rn.sat.f32.s32 0xfffffff9 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.sat.f32.s32 0xfffffff9 to .x of a .v2': (0xc0e00000, 'D2'),
    'cvt.rn.sat.f32.s32 0xfffffff9 to .w of a .v4': (0xc0e00000, 'D2'),
    'cvt.rn.sat.f32.s32 0xfffffff9 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.sat.f32.f32 0x3fc00000 to .y of a .v2': (0x3fc00000, 'D2'),
    'cvt.sat.f32.f32 0x3fc00000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.sat.f32.f32 0x3fc00000 to .x of a .v2': (0x3fc00000, 'D2'),
    'cvt.sat.f32.f32 0x3fc00000 to .w of a .v4': (0x3fc00000, 'D2'),
    'cvt.sat.f32.f32 0x3fc00000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.sat.f32.f32 0xbf000000 to .y of a .v2': (0xbf000000, 'D2'),
    'cvt.sat.f32.f32 0xbf000000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.sat.f32.f32 0xbf000000 to .x of a .v2': (0xbf000000, 'D2'),
    'cvt.sat.f32.f32 0xbf000000 to .w of a .v4': (0xbf000000, 'D2'),
    'cvt.sat.f32.f32 0xbf000000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.sat.f32.f32 0x7fc00000 to .y of a .v2': (0x7fffffff, 'D2'),
    'cvt.sat.f32.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x11111111, 'D1'),
    'cvt.sat.f32.f32 0x7fc00000 to .x of a .v2': (0x7fffffff, 'D2'),
    'cvt.sat.f32.f32 0x7fc00000 to .w of a .v4': (0x7fffffff, 'D2'),
    'cvt.sat.f32.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x11111111, 'D1'),
    'cvt.rn.sat.f16.f32 0x3fc00000 to .y of a .v2': (0x3e00, 'D2'),
    'cvt.rn.sat.f16.f32 0x3fc00000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rn.sat.f16.f32 0x3fc00000 to .x of a .v2': (0x3e00, 'D2'),
    'cvt.rn.sat.f16.f32 0x3fc00000 to .w of a .v4': (0x3e00, 'D2'),
    'cvt.rn.sat.f16.f32 0x3fc00000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rn.sat.f16.f32 0xbf000000 to .y of a .v2': (0xb800, 'D2'),
    'cvt.rn.sat.f16.f32 0xbf000000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rn.sat.f16.f32 0xbf000000 to .x of a .v2': (0xb800, 'D2'),
    'cvt.rn.sat.f16.f32 0xbf000000 to .w of a .v4': (0xb800, 'D2'),
    'cvt.rn.sat.f16.f32 0xbf000000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.rn.sat.f16.f32 0x7fc00000 to .y of a .v2': (0x7fff, 'D2'),
    'cvt.rn.sat.f16.f32 0x7fc00000 to .y of a .v2 under a false guard': (0x1111, 'D1'),
    'cvt.rn.sat.f16.f32 0x7fc00000 to .x of a .v2': (0x7fff, 'D2'),
    'cvt.rn.sat.f16.f32 0x7fc00000 to .w of a .v4': (0x7fff, 'D2'),
    'cvt.rn.sat.f16.f32 0x7fc00000 to .w of a .v4 under a false guard': (0x1111, 'D1'),
    'cvt.sat.f64.f32 0x40200000 to .y of a .v2': (0x4004000000000000, 'D2'),
    'cvt.sat.f64.f32 0x40200000 to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.sat.f64.f32 0x40200000 to .x of a .v2': (0x4004000000000000, 'D2'),
    'cvt.sat.f64.f32 0xbf000000 to .y of a .v2': (0xbfe0000000000000, 'D2'),
    'cvt.sat.f64.f32 0xbf000000 to .y of a .v2 under a false guard': (0x1111111111111111, 'D1'),
    'cvt.sat.f64.f32 0xbf000000 to .x of a .v2': (0xbfe0000000000000, 'D2'),
    'cvt.rzi.s32.f32 0xc0200000 to a .b128 register': (0xfffffffffffffffe, 'D3'),
    'cvt.rni.s16.f32 0xc0200000 to a .b128 register': (0xfffffffffffffffe, 'D3'),
}


def kept_others(k, others):
    """The other components of a vector register keep their values."""
    dst = k["dst"]
    if not isinstance(dst, tuple):
        return True
    wd = reg_width(k["rd"])
    comps = ["x", "y"] if dst[2] == "v2" else ["x", "y", "z", "w"]
    want = [OTHER[wd] * (j + 1) & ((1 << wd) - 1) for j, c in enumerate(comps) if c != dst[1]]
    return others[:len(want)] == want


def shape_agrees(k, want, got):
    if want is None:
        d = k["form"][0]
        return got >> WIDTH[d] == 0 and is_nan(d, got)
    return got == want


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail = 0
    # Every form on its operands.
    total, nans = 0, {}
    for f, ops, res in bulk(opt):
        bad = [(x, g) for x, g in zip(ops, res) if not agrees(f, x, g)]
        total += len(ops)
        for x, g in zip(ops, res):
            if convert(f, x) is None:
                nans.setdefault((f[0], f[1]), set()).add(g)
        if f in UNSUPPORTED:
            # The device gives what the same form without `.ftz` gives: the source is not
            # flushed. That differs from the section on exactly the operands of `refused`,
            # which the model does not define; on every other operand the form is defined.
            entry, refused = UNSUPPORTED[f]
            plain = (f[0], f[1], f[2], False, f[4])
            off = [x for x, g in zip(ops, res) if not agrees(plain, x, g)]
            want = [x for x in ops if refused(x)]
            if not off and [x for x, _ in bad] == want:
                sub = [x for x in ops if subnormal32(x)]
                print(f"ok    {text(f)}: {len(ops)} operands; as {text(plain)} on every one; "
                      f"differs from the section on the {len(want)} of the {len(sub)} subnormal "
                      f"sources the model refuses, and on no other ({entry})")
            else:
                print(f"FAIL  {text(f)}: {len(off)} operands differ from {text(plain)}, "
                      f"{len(bad)} from the section, {len(want)} refused ({entry})")
                fail = 1
        elif bad:
            print(f"FAIL  {text(f)}: {len(bad)} of {len(ops)} operands differ, e.g. " +
                  ", ".join(f"{x:#x} gives {g:#x}" for x, g in bad[:4]))
            fail = 1
        elif not record:
            print(f"ok    {text(f)}: {len(ops)} operands")
    print(f"{'ok' if not fail else 'FAIL'}    {total} conversions in {len(forms())} forms")
    for (d, a), gs in sorted(nans.items()):
        print(f"ok    (an observation) NaN results of cvt.{d}.{a} on the device: " +
              ", ".join(f"{g:#x}" for g in sorted(gs)[:6]) + (" ..." if len(gs) > 6 else ""))
    # The operand kinds.
    seen = set()
    for k, (got, others) in zip(SHAPES, run_shapes(SHAPES, opt)):
        nm = shape_name(k)
        want = expected(k)
        good = shape_agrees(k, want, got) and kept_others(k, others)
        show = "a NaN" if want is None else f"{want:#x}"
        if record:
            print(f"    {nm!r}: {got:#x},   the section gives {show}" +
                  ("" if kept_others(k, others) else f"; the others are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
            continue
        dev = deviates(k)
        if dev is not None:
            rec, entry = dev
            if got == rec and kept_others(k, others):
                print(f"ok    {nm}   (the device gives {got:#x}, the section {show}: {entry})")
            elif entry == "D3" and good:
                print(f"ok    {nm}   (on this run the device gives what the section gives, {show}; "
                      f"recorded was {rec:#x}: {entry}, the upper half is not the same on every run)")
            else:
                print(f"FAIL  {nm}: the device gives {got:#x}, recorded was {rec:#x}")
                fail = 1
        elif good:
            print(f"ok    {nm}" + (f"   (the device's NaN: {got:#x})" if want is None else ""))
        else:
            print(f"FAIL  {nm}: the device gives {got:#x}, the section gives {show}" +
                  ("" if kept_others(k, others) else f"; the others are {[hex(o) for o in others]}"))
            fail = 1
    return fail


def subnormal32(x):
    return (x >> 23) & 0xff == 0 and x & 0x7fffff != 0


# Forms where the device does not do what the section says on some operands, with the entry
# of `docs/deviations.md` and the operands on which it differs: a subnormal `.f32` source
# that rounding up (`.rp`) or down (`.rm`) takes away from zero, a positive one under `.rp`
# and a negative one under `.rm`. The model does not define those operands (`Cvt.unflushed`).
# A negative subnormal source under `.rp` and a positive one under `.rm` give a zero of the
# sign without flushing too; with `.rm` and `.sat` a negative result is `+0` either way.
UNSUPPORTED = {
    F("f16", "f32", "rm", True): ("D23", lambda x: subnormal32(x) and x >> 31 == 1),
    F("f16", "f32", "rp", True): ("D23", lambda x: subnormal32(x) and x >> 31 == 0),
    F("f16", "f32", "rp", True, True): ("D23", lambda x: subnormal32(x) and x >> 31 == 0),
    F("f16", "f32", "rm", True, True): ("D23", lambda x: False),
}


if __name__ == "__main__":
    sys.exit(main())
