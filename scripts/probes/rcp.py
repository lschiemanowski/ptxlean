#!/usr/bin/env python3
"""`rcp` on the device (PTX ISA 9.7.3.13).

```
rcp.approx{.ftz}.f32  d, a;  // fast, approximate reciprocal
rcp.rnd{.ftz}.f32     d, a;  // IEEE 754 compliant rounding
rcp.rnd.f64           d, a;  // IEEE 754 compliant rounding

.rnd = { .rn, .rz, .rm, .rp };
```

"Compute 1/a, store result in d." This runs each of the 14 forms of the section on the local
GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is of, and
compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model, in
exact arithmetic: an operand is decoded into a `Fraction` (or a zero with its sign, an
infinity, a NaN) by the helpers of `scripts/probes/add-float.py`, its reciprocal is the
`Fraction` `1/x`, and that is rounded once by `round_to` of the same file, which finds the two
neighbours in the format and picks one as the mode says. A check of this code against the
host comes first (`check_reference`: double precision to nearest against the host's `1.0 / x`,
on the operands of the probe and 20,000 more). The rules taken from the spec:

* the rounding modes (the section's table): `.rn` to nearest, a tie to even; `.rz` toward
  zero; `.rm` toward minus infinity; `.rp` toward plus infinity. "IEEE 754 compliant", so a
  reciprocal beyond the largest number is an infinity, or the largest number of its sign
  where the mode rounds toward zero from there. The reciprocal of a number of the format is
  never a tie (`1/x` is a midpoint only if `x` is a power of two whose reciprocal is half the
  smallest subnormal number, and no number of the format is); the probe has the operands
  whose reciprocals come nearest to a midpoint, and those nearest to a number of the format,
  found by a search (`nearest`): in single precision over every significand of `[1, 2)` and
  of `[2^127, 2^128)`, in double precision over the 65,536 at either end of the two binades,
  which are not the nearest of the binade;
* the table of the section for the special operands: `-Inf` gives `-0`, `-0` gives `-Inf`,
  `+0` gives `+Inf`, `+Inf` gives `+0`, a NaN a NaN. With a rounding modifier the same, from
  IEEE 754;
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": a subnormal operand
  is a zero of its sign, whose reciprocal is the infinity of that sign; a result is flushed
  if it is below the smallest normal number after rounding with no lower bound on the
  exponent, as `Instructions/Floats.lean` says of every instruction (`roundFtz`). For `rcp`
  the two readings ("after rounding" and "the exact value") never differ: the reciprocal of
  the smallest number above `2^126` is about `2^-149` below `2^-126`, two units of the
  precision there, so no rounding brings it up to `2^-126`;
* `rcp.approx.f32`: "The maximum ulp error is 1 across the full range of inputs." A result
  is allowed if it is within one unit in the last place of the exact `1/x`, as the pilot
  reads it (`withinUlps` in `Instructions/Floats.lean`): the unit is the larger of the one at
  `1/x` and the one at the result, an infinity counts as `2^128` and is allowed where `1/x`
  is at most one unit below it or above it, a zero or an infinity has the sign of `x`, a NaN
  is not allowed. With `.ftz` the operand is flushed, no result is subnormal, and the zero of
  the sign of `x` is allowed where a subnormal number would be within the bound
  (`|1/x| <= 2^-126`). The special operands follow the table. The largest error seen is
  printed, in units in the last place at the exact reciprocal (a line of observation: it
  begins with `ok` and says that it is not a check), where the result is a number: a zero
  that `.ftz` gives for a flushed result, and an infinity, are not measured;
* a NaN result: "Single-precision instructions return an unspecified NaN", and "NaN payloads
  are supported for double-precision instructions" (9.7.3); the model says only that the
  result is a NaN. So a NaN result must be some NaN of the format; what the device gives is
  printed beside it;
* a constant: `0f` and `0d` are the bits they spell; a decimal constant is a double; a double
  constant "is converted to the appropriate floating-point size" (4.5.2), to the nearest
  single for `.f32`.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does,
in every form:

* reciprocals that are exact (powers of two, also where the reciprocal is the smallest normal
  number or subnormal), and operands whose reciprocal is nearest a midpoint between two numbers
  of the format or nearest a number of it, in a normal binade and in the subnormal range;
* the smallest and the largest number, the smallest normal number, subnormal operands (whose
  reciprocals are beyond the format, at `2^128` exactly, just below and just above the
  largest number, or normal), large operands whose reciprocals are subnormal, with `.ftz` and
  without;
* both zeros, both infinities, negative numbers;
* quiet and signalling NaNs of either sign, with payloads;
* operands of pseudo-random bits from a fixed seed;

and for some forms of each type:

* constants: `0f` and `0d` constants of special values, decimal ones, a double constant that
  is not a single (0.1) for `.f32`;
* registers of the bit-size type of the size as the source and as the destination;
* components of vector registers as the source (`.v2` and `.v4`);
* a guard that holds and one that does not, on a register destination, also where the
  destination is the source;
* a component of a vector register as destination: the first and the second of a `.v2`, the
  third and the fourth of a `.v4` for `.f32`, without a guard, with a guard that holds and
  with one that does not (`docs/deviations.md`, D1), with a NaN result too; each component
  starts with a value of its own (`other`), so that a value that is written shows where it
  came from. Not for `rcp.{rz,rm,rp}.f64`, where `ptxas` takes no component, as destination
  or as source.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component through a
scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not know
its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant in `rcp.rnd.f64`. The section has no such operand; the device's result is recorded,
and the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed and
the entry of `docs/deviations.md`; the model does not define those forms. Such a case is `ok`
as long as the device gives what was recorded, and fails when a later toolkit changes it.

The approximate form is also run on every one of the 2^32 operands by
`scripts/probes/rcp-exhaustive.c`, a program run by hand (it takes minutes); this probe has
the operands above, in every operand kind.

  rcp.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  rcp.py --record   print what the device gives beside what the section says
  rcp.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, math, os, random, re, struct, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F32, F64 = af.F32, af.F64
decode, encode, num, floor_log2, flush, round_to = (af.decode, af.encode, af.num, af.floor_log2,
                                                    af.flush, af.round_to)
const_bits, is_nan = af.const_bits, af.is_nan
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec
ROUNDINGS = ["rn", "rz", "rm", "rp"]
TWO = Fraction(2)


# --- The reference ----------------------------------------------------------------------------

def round_unbounded(f, x, mode):
    """`x` (not zero) rounded to the precision of the format with no lower bound on the
    exponent (IEEE 754, 7.5): what decides whether `.ftz` flushes a result."""
    neg, a = x < 0, abs(x)
    q = TWO ** (floor_log2(a) - f.m)
    n = a / q
    lo = n.numerator // n.denominator
    rem = n - lo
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
    return -k * q if neg else k * q


def rcp_values(f, mode, ftz, a):
    """What the section gives for a decoded operand of a rounded form: a decoded value, or
    ('nan',)."""
    if ftz:
        a = flush(f, a)
    if a[0] == "nan":
        return ("nan",)
    if a[0] == "inf":
        return ("zero", a[1])
    if a[0] == "zero":
        return ("inf", a[1])
    q = 1 / a[1]
    if ftz and abs(round_unbounded(f, q, mode)) < f.minnorm:
        return ("zero", q < 0)
    return round_to(f, q, mode)


def rcp_bits(f, mode, ftz, a):
    """The bits the section gives for the bits of the operand, or None for a NaN."""
    v = rcp_values(f, mode, ftz, decode(f, a))
    return None if v[0] == "nan" else encode(f, v)


def ulp(f, v):
    """The unit in the last place at the number `v` (not zero): the distance between the
    numbers of the format next to it, as though the exponent had no upper bound."""
    return TWO ** (max(floor_log2(abs(v)), f.emin) - f.m)


BEYOND = TWO ** 128          # an infinity counts as this number where a distance is measured


def approx_allows(ftz, a, got):
    """`got` is a result `rcp.approx{.ftz}.f32` may give for the bits `a`."""
    f = F32
    x = decode(f, a)
    if ftz:
        x = flush(f, x)
    y = decode(f, got)
    if x[0] == "nan":
        return y[0] == "nan"
    if x[0] == "inf":
        return y == ("zero", x[1])
    if x[0] == "zero":
        return y == ("inf", x[1])
    q = 1 / x[1]
    neg = q < 0
    if y[0] == "nan":
        return False
    if ftz and y[0] == "num" and abs(y[1]) < f.minnorm:
        return False                              # no subnormal result with .ftz
    if y[0] == "zero":
        # The zero of the sign of 1/x, where a subnormal result would be within the bound:
        # with .ftz where |1/x| <= 2^-126; without, where |1/x| is at most the smallest
        # subnormal number, which no reciprocal of a number of the format is.
        return y[1] == neg and abs(q) <= (f.minnorm if ftz else f.minsub)
    if y[0] == "inf":
        return y[1] == neg and BEYOND - abs(q) <= max(ulp(f, q), ulp(f, BEYOND))
    return abs(y[1] - q) <= max(ulp(f, q), ulp(f, y[1]))


def ulp_error(a, got, ftz):
    """|r - 1/x| in units in the last place at 1/x, as a float, for a finite operand other than
    zero and a result that is a number (not a zero, which `.ftz` gives for a flushed result,
    nor an infinity); None otherwise."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] != "num" or y[0] != "num":
        return None
    q = 1 / x[1]
    return float(abs(y[1] - q) / ulp(F32, q))


# --- The cases ---------------------------------------------------------------------------------

def case(t, mode, ftz, a, dst="reg", guard=None, regs=None):
    """One instruction: `rcp.mode{.ftz}.t dst, a`; `mode` is `approx` or a rounding modifier.
    `dst` is a register (`reg`), a component of a vector register (`comp:x`, `comp:y` of a
    `.v2`; `comp4:z`, `comp4:w` of a `.v4`), or the register of `a` (`same`). `a` is a
    register, a component (`cr`) or a constant. `guard` is None, True or False. `regs` are the
    types of the registers of `dst` and `a`."""
    return {"t": t, "mode": mode, "ftz": ftz, "a": a, "dst": dst, "guard": guard,
            "regs": regs or (t, t)}


def width(t):
    return 32 if t == "f32" else 64


def fmt(t):
    return F32 if t == "f32" else F64


def mods(k):
    return ".".join(x for x in [k["mode"], "ftz" if k["ftz"] else None, k["t"]] if x)


def operand_bits(k, o):
    if o[0] in ("reg", "creg"):
        return o[1]
    return const_bits(k["t"], o[1])


def name(k):
    w = width(k["t"])
    o = k["a"]
    if o[0] == "reg":
        op = f"{o[1]:#0{w // 4 + 2}x}"
    elif o[0] == "creg":
        op = f"{o[1]:#0{w // 4 + 2}x} in .{o[2]} of a .{o[3]}"
    else:
        op = f"const {o[1][1]}"
    where = {"reg": "", "same": " to a"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    t = k["t"]
    types = "" if k["regs"] == (t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"rcp.{mods(k)} {op}{where}{g}{types}"


BEFORE = af.BEFORE
# What the other components of a vector register hold: each its own value, so that a
# component that changes shows which one it came from.
OTHER_BYTE = {"x": 0x11, "y": 0x22, "z": 0x33, "w": 0x44}


def other(w, c):
    """The starting value of component `c` of a vector register of `w` bits."""
    return int(f"{OTHER_BYTE[c]:02x}" * (w // 8), 16)


def comps_of(kind):
    return ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]


def before(k):
    if k["dst"] == "same":
        return operand_bits(k, k["a"])
    return BEFORE[width(k["t"])]


def spec(k):
    """What the section gives: ('bits', b) for one result, ('nan',) for some NaN, or
    ('approx',) for a result within the bound."""
    if k["guard"] is False:
        return ("bits", before(k))
    if k["mode"] == "approx":
        return ("approx",)
    b = rcp_bits(fmt(k["t"]), k["mode"], k["ftz"], operand_bits(k, k["a"]))
    return ("nan",) if b is None else ("bits", b)


def agrees(k, want, got):
    if want[0] == "bits":
        return got == want[1]
    if want[0] == "nan":
        return is_nan(fmt(k["t"]), got)
    return approx_allows(k["ftz"], operand_bits(k, k["a"]), got)


def show(want):
    return {"bits": lambda: f"{want[1]:#x}", "nan": lambda: "a NaN",
            "approx": lambda: "a result within one unit in the last place"}[want[0]]()


def nearest(f, lo, hi, scale):
    """The significands `M` in `[lo, hi)` of the operands `M * scale` whose reciprocals come
    nearest to a midpoint between two numbers of the format, and those whose reciprocals come
    nearest to a number of it, nearest first; the reciprocals lie in one binade where the
    distance between numbers is `g`: `1/x / g` is `N / M` for the integer `N = 1 / (scale * g)`.
    Its fractional part is `(N mod M) / M`, its distance from a half `|2 (N mod M) - M| / 2M`,
    and from an integer `min(N mod M, M - N mod M) / M`. Every `M` of the range is tried; exact
    reciprocals are left out (they are among the powers of two), and so are those farther than
    1/128 of a unit from a midpoint or a number, which are not near."""
    g = ulp(f, 1 / ((lo + 1) * scale))
    big = 1 / (scale * g)
    assert big.denominator == 1
    n = big.numerator
    mids, nums = [], []
    for m in range(lo, hi):
        rem = n % m
        if rem == 0:
            continue
        dm = abs(2 * rem - m)
        if dm * 64 < m:
            mids.append((dm / m, m))
        dn = 2 * min(rem, m - rem)
        if dn * 64 < m:
            nums.append((dn / m, m))
    mids.sort()
    nums.sort()
    return [m for _, m in mids], [m for _, m in nums]


def operands(f):
    """The operands every form of a type is run with, as bits."""
    n = lambda x: num(f, x)
    out = []
    # Exact reciprocals: powers of two, in the middle of the range and at its ends: `2^-emin`,
    # whose reciprocal is the smallest normal number; `2^emax`, whose reciprocal is subnormal;
    # the smallest normal number; subnormal powers of two, whose reciprocals are normal, at
    # `2^(emax+1)` (beyond the format: an infinity, or the largest number toward zero) and
    # beyond. Negative ones too.
    for k in [0, 1, -1, 2, 60, -60, -f.emin, f.emax, f.emin, f.emin - 1, -f.emax - 1,
              -f.emax - 2, f.emin - f.m]:
        out.append(n(TWO ** k))
    out += [n(-TWO ** k) for k in [0, -3, -f.emin, f.emin - 1, -f.emax - 1]]
    # Reciprocals nearest a midpoint and nearest a number of the format: operands in [1, 2)
    # (reciprocals in (1/2, 1]); the same scaled into a low and a high binade; operands in
    # [2^emax, 2^(emax+1)), whose reciprocals are subnormal; and negative ones.
    # For single precision every significand of the binade is searched, in [1, 2) (the
    # reciprocals of every binade whose reciprocals are normal have the same significands) and
    # in [2^emax, 2^(emax+1)); for double precision, which has 2^52 significands in a binade,
    # 65,536 at each end of the two.
    lo, hi = 1 << f.m, 1 << (f.m + 1)
    window = 1 << 16
    ranges = [(lo, hi)] if f is F32 else [(lo, lo + window), (hi - window, hi)]
    count = 8 if f is F32 else 4
    for a, b in ranges:
        for scale in [TWO ** -f.m, TWO ** (f.emax - f.m)]:
            mids, nums = nearest(f, a, b, scale)
            out += [num(f, m * scale) for m in mids[:count] + nums[:count]]
            if scale == TWO ** -f.m:
                # The same significands, negative, and in a low and a high binade.
                out += [num(f, -m * scale) for m in mids[:1] + nums[:1]]
                for k in (-40, 40):
                    out += [num(f, m * scale * TWO ** k) for m in mids[:2] + nums[:2]]
    if f is F32:
        # An operand of the review (round 1): its reciprocal is `1/13,264,529` of a unit above
        # a number of the format.
        out.append(0x3fca6691)
    # Numbers next to 1 and next to 2, whose reciprocals are just above a power of two or just
    # below; next to the powers of two at the ends.
    u = TWO ** -f.m
    out += [n(1 + u), n(1 - u / 2), n(2 - u), n(1 + 2 * u), n(TWO ** -f.emin * (1 + u)),
            n(TWO ** -f.emin * (1 - u / 2)), n(-(1 + u))]
    # The largest number and those below it, whose reciprocals are subnormal; with `.ftz` a zero.
    out += [n(f.maxf), n(f.maxf) - 1, n(f.maxf) - 7, n(f.maxf) | f.sign,
            n(TWO ** f.emax * Fraction(3, 2))]
    # Subnormal operands: the smallest, the largest, those near `2^(emin-1)` and near
    # `2^-(emax+1)`, whose reciprocals are near the largest number, at it or beyond.
    sub_beyond = int(TWO ** (-f.emax - 1) / f.minsub)           # 2^-(emax+1) in units of minsub
    out += [1, 3, (1 << f.m) - 1, (1 << f.m) - 2, 1 << (f.m - 1), (1 << (f.m - 1)) + 1,
            sub_beyond - 1, sub_beyond + 1, sub_beyond + 2, sub_beyond + 7, sub_beyond + 8,
            sub_beyond + 9, 2 * sub_beyond - 1, f.sign | 1, f.sign | sub_beyond,
            f.sign | (sub_beyond + 1), f.sign | ((1 << f.m) - 1)]
    # Both zeros; both infinities.
    out += [0, f.sign, f.inf, f.inf | f.sign]
    # NaNs: quiet and signalling, of either sign, with payloads.
    q = f.inf | (1 << (f.m - 1))
    out += [q, q | f.sign, q | 0x12345, q | f.sign | 0x2a5, f.inf | 1, f.inf | f.sign | 0x12345,
            f.inf | (1 << (f.m - 2)), (f.inf | (1 << f.m) - 1) | f.sign]
    # Pseudo-random bits.
    rng = random.Random(97313 + f.w)
    out += [rng.getrandbits(f.w) for _ in range(60)]
    return list(dict.fromkeys(out))


def forms():
    """The 14 forms of the section: (type, mode, ftz)."""
    return ([("f32", "approx", False), ("f32", "approx", True)] +
            [("f32", m, z) for m in ROUNDINGS for z in (False, True)] +
            [("f64", m, False) for m in ROUNDINGS])


O32, O64 = operands(F32), operands(F64)
CASES = []
for t, mode, ftz in forms():
    for a in (O32 if t == "f32" else O64):
        CASES.append(case(t, mode, ftz, r(a)))

# Operands and destinations, for some forms of each type.
for t, mode, ftz in [("f32", "approx", False), ("f32", "approx", True), ("f32", "rn", False),
                     ("f32", "rz", True), ("f32", "rm", False), ("f64", "rn", False),
                     ("f64", "rp", False)]:
    K = dict(t=t, mode=mode, ftz=ftz)
    f = fmt(t)
    x = num(f, 3)
    nan_src = f.inf | (1 << (f.m - 1))
    bits_reg = f"b{width(t)}"
    # Constants.
    if t == "f32":
        consts = [k0f(0x40400000), k0f(0x40000000), k0f(0x7fc12345), k0f(0xff800000), k0f(0x7f800000),
                  k0f(0x00000003), k0f(0x80000000), k0f(0x7f7fffff), kdec("3.0"), kdec("0.1"),
                  kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123), k0d(0x4008000000000000)]
    else:
        consts = [k0d(0x4008000000000000), k0d(0x4000000000000000), k0d(0x7ff8000000012345),
                  k0d(0xfff0000000000000), k0d(0x0000000000000003), k0d(0x8000000000000000),
                  kdec("3.0"), kdec("0.1"), kdec("-2.75")]
    CASES += [case(a=c, **K) for c in consts]
    # Registers of the bit-size type.
    for regs in [(bits_reg, t), (t, bits_reg), (bits_reg, bits_reg)]:
        CASES.append(case(a=r(x), regs=regs, **K))
    # Components as the source; `ptxas` takes none in `rcp.{rz,rm,rp}.f64`.
    comps = t == "f32" or mode == "rn"
    if comps:
        CASES += [case(a=cr(x, "x"), **K), case(a=cr(x, "y"), **K),
                  case(a=cr(x, "y"), guard=True, **K), case(a=cr(x, "y"), guard=False, **K)]
    if t == "f32":
        CASES += [case(a=cr(x, "z", "v4"), **K), case(a=cr(x, "w", "v4"), **K),
                  case(a=cr(x, "w", "v4"), guard=True, **K)]
    # Guards on a register destination; the destination as the source.
    CASES += [case(a=r(x), guard=True, **K), case(a=r(x), guard=False, **K),
              case(a=r(x), dst="same", **K), case(a=r(x), dst="same", guard=True, **K),
              case(a=r(x), dst="same", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with a NaN
    # result too.
    for d in (["comp:x", "comp:y"] if comps else []) + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), dst=d, **K), case(a=r(x), dst=d, guard=True, **K),
                  case(a=r(x), dst=d, guard=False, **K), case(a=r(nan_src), dst=d, **K),
                  case(a=r(nan_src), dst=d, guard=False, **K)]
# The examples of the section: `rcp.approx.ftz.f32 ri,r;`, `rcp.rn.ftz.f32 xi,x;`,
# `rcp.rn.f64 xi,x;`: in the forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. D1: under a guard that does not hold, the second component
    of a `.v2` register, and the third and the fourth of a `.v4`, get the value of the first
    (its starting value, `other(w, "x")`); the first keeps its value."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return other(width(k["t"]), "x"), "D1"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `rcp.rnd.f64`. The model does not define it (`STRICTER`); the device's reading is recorded.
# `0fc0400000` has the sign bit set: extended with zeros it is a positive subnormal double, whose
# reciprocal is beyond the format; extended with its sign bit it would be a NaN.
STRICT_CASES = [case("f64", m, False, k0f(c)) for m in ROUNDINGS
                for c in [0x40400000, 0x7f800000, 0xc0400000]]


def strict_reading(k):
    """What the device was seen to give for a case of `STRICT_CASES`: the reciprocal of the
    constant's 32 bits extended with zeros, read as a double."""
    b = rcp_bits(F64, k["mode"], False, int(k["a"][1][1][2:], 16))
    return ("nan",) if b is None else ("bits", b)


# --- The device --------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each), and
    where the results begin. A result has 32 bytes: the destination, and for a component the
    other components of its vector register."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
        if t.endswith("32"):
            lines.append(f" .reg .v4 .{t} %w_{t}, %wa_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(k, o, rt):
        w = width(k["t"])
        if o[0] == "const":
            return o[1][1]
        reg = f"%a_{rt}"
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, vec = o
            v = f"%{'va' if vec == 'v2' else 'wa'}_{rt}"
            for c in comps_of("comp" if vec == "v2" else "comp4"):
                if c != comp:
                    body.append(f" mov.b{w} {v}.{c}, {other(w, c)};")
            body.append(f" mov.b{w} {v}.{comp}, {reg};")
            return f"{v}.{comp}"
        return reg

    for i, k in enumerate(cases):
        w = width(k["t"])
        rd, ra = k["regs"]
        a = source(k, k["a"], ra)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] == "same":
            dst = a
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        else:
            kind, comp = k["dst"].split(":")
            vec = f"%v_{rd}" if kind == "comp" else f"%w_{rd}"
            others = [c for c in comps_of(kind) if c != comp]
            for c in others:
                body.append(f" mov.b{w} {vec}.{c}, {other(w, c)};")
            others = [f"{vec}.{c}" for c in others]
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}rcp.{mods(k)} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def runner():
    path = os.path.join(TMP, "kernelrun")
    if not os.path.exists(path):
        subprocess.run(["gcc", "-O1", "-o", path, os.path.join(HERE, "kernelrun.c"),
                        f"-I{CUDA}/include", "-lcuda"], check=True)
    return path


def run(cases, opt):
    src, image = os.path.join(TMP, "rcp.ptx"), os.path.join(TMP, "rcp.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 32 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner(), image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, k in enumerate(cases):
        mask = 2 ** width(k["t"]) - 1
        vals = struct.unpack_from("<QQQQ", data, out + 32 * i)
        got.append((vals[0] & mask, [v & mask for v in vals[1:]]))
    return got


def observe(cases=None, opt="-O0"):
    """Every case with what the device gives: the destination, and the other components of the
    vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    got = []
    for i in range(0, len(cases), 1500):
        got += run(cases[i:i + 1500], opt)
    return list(zip(cases, got))


def kept_others(k, others):
    """The other components of the vector register keep their own values."""
    if k["dst"].startswith("comp"):
        kind, comp = k["dst"].split(":")
        want = [other(width(k["t"]), c) for c in comps_of(kind) if c != comp]
        return list(others[:len(want)]) == want
    return True


def check_reference():
    """A check of the code of the reference, not a reference for it: to nearest, against the
    host's division `1.0 / x` (IEEE 754 binary64, correctly rounded) for double precision, and
    for single precision against it rounded to a single, which is the correctly rounded
    reciprocal as well (a double has more than twice the bits of a single plus two), on the
    operands of the probe and 20,000 more of pseudo-random bits for each; the host's
    division by a subnormal single, which a double holds as a normal number, has a normal
    double as its result. The other modes have no such counterpart on the host; the device
    checks them."""
    rng = random.Random(20261208)
    as_d = lambda b: struct.unpack("<d", struct.pack("<Q", b))[0]
    d_bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
    as_s = lambda b: struct.unpack("<f", struct.pack("<I", b))[0]

    def s_bits(x):
        try:
            return struct.unpack("<I", struct.pack("<f", x))[0]
        except OverflowError:
            return F32.inf | (F32.sign if x < 0 else 0)

    bad, total = 0, 0
    for f, ops, host in [(F64, O64, lambda b: d_bits(1.0 / as_d(b))),
                         (F32, O32, lambda b: s_bits(1.0 / as_s(b)))]:
        for a in ops + [rng.getrandbits(f.w) for _ in range(20000)]:
            v = decode(f, a)
            if v[0] != "num":
                continue
            if f is F64 and abs(v[1]) < TWO ** -1023:
                continue                  # the host's 1.0 / x overflows to an exception there
            total += 1
            try:
                want = host(a)
            except (OverflowError, ZeroDivisionError):
                total -= 1
                continue
            if rcp_bits(f, "rn", False, a) != want:
                bad += 1
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's reciprocal on {total - bad} of {total} operands")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    worst = {False: (0.0, None), True: (0.0, None)}
    if not record:
        fail = check_reference()
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        note = ""
        if want[0] == "nan":
            note = f"   (the device's NaN: {d:#x})"
        if want[0] == "approx":
            e = ulp_error(operand_bits(k, k["a"]), d, k["ftz"])
            note = f"   (the device gives {d:#x}" + ("" if e is None else f", {e:.4f} units in the last place from 1/a") + ")"
            if e is not None and e > worst[k["ftz"]][0]:
                worst[k["ftz"]] = (e, n)
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(k, want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    for ftz in (False, True):
        e, n = worst[ftz]
        print(f"ok    observed, not a check: the largest error of rcp.approx{'.ftz' if ftz else ''}.f32 "
              f"among these cases is {e:.4f} units in the last place at 1/a ({n})")
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for k, (d, _) in observe(STRICT_CASES, opt):
        n, reading = name(k), strict_reading(k)
        if record:
            print(f"    {n!r}: {d:#x},   with the 32 bits extended with zeros {show(reading)}")
        elif agrees(k, reading, d):
            print(f"ok    {n}   (STRICTER: not defined; the device reads the constant's 32 bits "
                  f"extended with zeros and gives {d:#x})")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {show(reading)}")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
