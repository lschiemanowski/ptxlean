#!/usr/bin/env python3
"""Floating-point `mul` on the device (PTX ISA 9.7.3.5).

```
mul{.rnd}{.ftz}{.sat}.f32  d, a, b;
mul{.rnd}{.ftz}.f32x2      d, a, b;
mul{.rnd}.f64              d, a, b;

.rnd = { .rn, .rz, .rm, .rp };
```

"Compute the product of two values." For `.f32x2` the operands are `.b64`; "`fA[0] =
a[0:31]; fA[1] = a[32:63]`", the same for `b`, and `d[i] = fA[i] * fB[i]`. This runs each of
the 35 forms of the section on the local GPU, the module assembled by `ptxas -O0`, which is
the toolchain the model is of, and compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model. It
is exact: an operand is decoded into a `Fraction` (or a zero with its sign, an infinity, a
NaN), the two are multiplied exactly, and the product is rounded once by `round_to`, which
finds the two neighbours of the product in the format and picks one as the mode says.
Nothing uses the floating point of the host; only a check of this code does
(`check_reference`, the first line printed: double precision to nearest against the host's
multiplication). The rules taken from the spec:

* the rounding modes (Notes): `.rn` to nearest, a tie to the even neighbour; `.rz` toward
  zero; `.rm` toward minus infinity; `.rp` toward plus infinity; without a modifier `.rn`
  ("The default value of rounding modifier is `.rn`"). "Instructions that support rounding
  modifiers are IEEE-754 compliant" (9.7.3), so IEEE 754 settles the rest: a product
  beyond the largest number is an infinity, or the largest number of that sign where the
  mode rounds toward zero from there (`.rz`; `.rm` for a positive product, `.rp` for a
  negative one); a product too small for the format is a zero, or the smallest subnormal
  number where the mode rounds away from zero; the sign of a product, a zero or an
  infinity among them, is the exclusive or of the signs of the operands; zero times an
  infinity is a NaN, and so is any product with a NaN;
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": an input below
  the smallest normal number is a zero of its sign. For a result the spec does not say
  whether it counts as subnormal by its exact value or after rounding, which differ for a
  product just below the smallest normal number; this takes the reading of
  `PTXLean/Instructions/Floats.lean` (`roundFtz`), IEEE 754 "after rounding": the exact
  product is rounded to the precision of the format as if the exponent had no lower bound,
  and flushed if that is below the smallest normal number. The cases at that boundary
  (`ftz boundary`) are where the two readings part, and the device decides between them;
* `.sat` "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN, a
  negative result and `-0` give `+0`, a result above 1 gives 1; with `.ftz` the result is
  flushed first;
* a NaN result: "Single-precision instructions return an unspecified NaN", and "NaN
  payloads are supported for double-precision instructions" (9.7.3), which does not say
  which payload of two. The model says only that the result is a NaN, the oracle's
  choice. So here a NaN result must be some NaN of the format, element by element for
  `.f32x2`; what the device gives is printed beside it;
* a constant: `0f` and `0d` are the bits they spell; a decimal constant is a double; a
  double constant "is converted to the appropriate floating-point size" (4.5.2), to the
  nearest single for `.f32` (a NaN keeps its sign and the upper bits of its payload, as
  `ptxas` does: `scripts/probes/nan-const.ptx`).

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does, for `.f32`, `.f64` and each element of `.f32x2`, in every form:

* each rounding mode at ties and just beside them, in both signs: a tie whose lower
  neighbour is even and one whose lower neighbour is odd, a product just above a tie and
  one just below it;
* products that are exact; that overflow (to an infinity or to the largest number, by
  mode; the product that is the tie above the largest number, and its neighbours); that
  are subnormal, exactly and at ties between subnormal numbers; that underflow to zero or
  to the smallest subnormal number, by mode; the boundary of `.ftz` just below the
  smallest normal number;
* subnormal operands, with `.ftz` and without (a subnormal number times a large one, whose
  product is normal);
* zero times an infinity, zeros and infinities of each sign times numbers, the sign of a
  zero product;
* quiet and signalling NaNs of either sign with payloads, as the first operand, the
  second, and both, also with a zero and an infinity;
* `.sat` at 0, 1, below 0, above 1, for `-0`, for a NaN, for infinities, at a product that
  rounds to 1, and with `.ftz` on a subnormal product;
* pairs of pseudo-random bits from a fixed seed, and of pseudo-random numbers near 1;

and for some forms of each type:

* constants as either operand and as both: `0f` and `0d` constants of special values (a
  NaN with a payload, an infinity, a subnormal number), decimal ones, a double constant
  that is not a single (0.1) for `.f32`; for `.f32x2` none, which `ptxas` rejects;
* registers of the bit-size type of the size as the sources and as the destination;
* components of vector registers as the sources (`.v2` and `.v4`);
* a guard that holds and one that does not, on a register destination;
* a component of a vector register as destination: the first and the second of a `.v2`,
  the third and the fourth of a `.v4`, without a guard, with a guard that holds and with
  one that does not (`docs/deviations.md`, D1), and with `.sat` where it clamps (D2 was
  found for `add.sat.f32`);
* the destination as the first source and as the second, and one register as both
  sources.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component
through a scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler
does not know its value.

**What the product left with its destination** (`FUSION`): a `mul` without a rounding
modifier and an `add` without one that takes its destination, in the model an addition
that may be fused with the exact product (`Instructions/Floats.lean`). With `ptxas -O0`
nothing is fused, and the result must be the product rounded and then the sum rounded;
with `-O3` the result must be one of those the model has for a choice of the assembler:
that one, or the exact product plus the other operand rounded once where the model lets
the `add` use the product (both without a rounding modifier, no `.sat` on the `mul`, and
`.ftz` on both or on neither). That is run for `.f32x2`, element by element, and for a
`.f32` product written to a component of a vector register and read from there.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant in `mul.f64`. The section has no such operand; the device's result is recorded
there, and the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case
is `ok` as long as the device gives what was recorded, and fails when a later toolkit
changes it, so that the form can then be defined.

  mul-float.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  mul-float.py --record   print what the device gives beside what the section says
  mul-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

# The binary formats: (exponent bits, fraction bits).
FMT = {"f32": (8, 23), "f64": (11, 52)}
ROUNDINGS = [None, "rn", "rz", "rm", "rp"]


# --- The formats --------------------------------------------------------------------------

class F:
    def __init__(self, name):
        self.name = name
        self.e, self.m = FMT[name]
        self.w = 1 + self.e + self.m
        self.bias = 2 ** (self.e - 1) - 1
        self.emin = 1 - self.bias
        self.emax = self.bias
        self.p = self.m + 1
        self.sign = 1 << (self.w - 1)
        self.inf = ((1 << self.e) - 1) << self.m
        self.maxf = Fraction(2 ** self.p - 1) * Fraction(2) ** (self.emax - self.m)
        self.minnorm = Fraction(2) ** self.emin
        self.minsub = Fraction(2) ** (self.emin - self.m)


F32, F64 = F("f32"), F("f64")


def decode(f, bits):
    """('nan', bits) | ('inf', neg) | ('zero', neg) | ('num', Fraction)."""
    neg = bool(bits & f.sign)
    ex = (bits >> f.m) & ((1 << f.e) - 1)
    fr = bits & ((1 << f.m) - 1)
    if ex == (1 << f.e) - 1:
        return ("nan", bits) if fr else ("inf", neg)
    if ex == 0:
        if fr == 0:
            return ("zero", neg)
        v = Fraction(fr) * f.minsub
    else:
        v = Fraction(2 ** f.m + fr) * Fraction(2) ** (ex - f.bias - f.m)
    return ("num", -v if neg else v)


def encode(f, v):
    """The bits of a value that the format holds exactly."""
    kind = v[0]
    if kind == "zero":
        return f.sign if v[1] else 0
    if kind == "inf":
        return f.inf | (f.sign if v[1] else 0)
    x = v[1]
    neg, a = x < 0, abs(x)
    if a < f.minnorm:
        n = a / f.minsub
        assert n.denominator == 1, "not a number of the format"
        out = int(n)
    else:
        e = floor_log2(a)
        n = a / Fraction(2) ** (e - f.m)
        assert n.denominator == 1 and 2 ** f.m <= n < 2 ** f.p and e <= f.emax, "not a number of the format"
        out = ((e + f.bias) << f.m) | (int(n) - 2 ** f.m)
    return out | (f.sign if neg else 0)


def num(f, x):
    """The bits of a number of the format, given as a Fraction (or an int)."""
    x = Fraction(x)
    return encode(f, ("zero", False) if x == 0 else ("num", x))


def floor_log2(a):
    """The largest `e` with `2^e <= a`, for a positive Fraction."""
    e = a.numerator.bit_length() - a.denominator.bit_length()
    while Fraction(2) ** e > a:
        e -= 1
    while Fraction(2) ** (e + 1) <= a:
        e += 1
    return e


def split(f, x):
    """The neighbour of the exact number `x` (not zero) toward zero in the format, in units
    of the distance `q` between neighbours there, and what is left over in those units:
    (neg, lo, rem, q)."""
    neg, a = x < 0, abs(x)
    e = max(floor_log2(a), f.emin)
    q = Fraction(2) ** (e - f.m)
    n = a / q
    lo = n.numerator // n.denominator
    return neg, lo, n - lo, q


def pick(neg, lo, rem, mode):
    """Of the two neighbours `lo` and `lo + 1` (in units, toward zero first), the one the
    mode gives for what is left over."""
    if rem == 0:
        return lo
    if mode == "rn":
        return lo + 1 if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and lo % 2 == 1) else lo
    if mode == "rz":
        return lo
    if mode == "rm":
        return lo + 1 if neg else lo
    return lo if neg else lo + 1


def round_to(f, x, mode):
    """The exact number `x` (not zero) rounded once to the format in the mode: the value
    ('num', q), ('zero', neg) or ('inf', neg)."""
    neg, lo, rem, q = split(f, x)
    r = pick(neg, lo, rem, mode) * q
    if r > f.maxf:
        # Beyond the largest number: an infinity, unless the mode rounds toward zero
        # from there.
        toward_zero = mode == "rz" or (mode == "rm" and not neg) or (mode == "rp" and neg)
        return ("num", -f.maxf if neg else f.maxf) if toward_zero else ("inf", neg)
    if r == 0:
        return ("zero", neg)
    return ("num", -r if neg else r)


def tiny_after_rounding(f, x, mode):
    """`x` rounded to the precision of the format with no lower bound on the exponent is
    below the smallest normal number (IEEE 754, 7.5, "after rounding")."""
    a = abs(x)
    e = floor_log2(a)
    q = Fraction(2) ** (e - f.m)
    n = a / q
    lo = n.numerator // n.denominator
    return pick(x < 0, lo, n - lo, mode) * q < f.minnorm


def flush(f, v):
    """`.ftz` on an input: a number below the smallest normal one is a zero of its sign."""
    if v[0] == "num" and abs(v[1]) < f.minnorm:
        return ("zero", v[1] < 0)
    return v


def is_neg(v):
    return v[1] if v[0] in ("zero", "inf") else (v[0] == "num" and v[1] < 0)


def mul_values(f, mode, ftz, sat, a, b):
    """What the section gives for two decoded operands: a decoded value, or ('nan',)."""
    if ftz:
        a, b = flush(f, a), flush(f, b)
    neg = is_neg(a) != is_neg(b)
    kinds = {a[0], b[0]}
    if "nan" in kinds or kinds == {"inf", "zero"}:
        r = ("nan",)
    elif "inf" in kinds:
        r = ("inf", neg)
    elif "zero" in kinds:
        r = ("zero", neg)
    else:
        x = a[1] * b[1]
        if ftz and tiny_after_rounding(f, x, mode):
            r = ("zero", x < 0)
        else:
            r = round_to(f, x, mode)
    if sat:
        if r[0] == "nan" or r[0] == "zero" or is_neg(r):
            r = ("zero", False)
        elif r[0] == "inf" or r[1] > 1:
            r = ("num", Fraction(1))
    return r


def mul_bits(f, mode, ftz, sat, a, b):
    """The bits the section gives for the bits of two operands, or None for a NaN."""
    r = mul_values(f, mode or "rn", ftz, sat, decode(f, a), decode(f, b))
    return None if r[0] == "nan" else encode(f, r)


def is_nan(f, bits):
    return decode(f, bits)[0] == "nan"


# --- Constants ------------------------------------------------------------------------------

def double_bits(x):
    """A decimal constant, the exact number `x`, as the bits of the nearest double."""
    return encode(F64, round_to(F64, x, "rn"))


def nan_to_single(d):
    """A double NaN as a single: the sign, the upper 23 bits of the payload, quiet."""
    return ((d >> 63) << 31) | 0x7fc00000 | ((d >> 29) & 0x007fffff)


def const_bits(t, c):
    """What an instruction of type `t` reads for a constant `(kind, text)`. A `0f` constant
    is its 32 bits; in `mul.f64`, which the section does not give one, they are what the
    device was seen to read, extended with zeros (`STRICT_CASES`)."""
    kind, text = c
    if kind == "0f":
        return int(text[2:], 16)
    d = int(text[2:], 16) if kind == "0d" else double_bits(Fraction(text))
    if t == "f64":
        return d
    if is_nan(F64, d):
        return nan_to_single(d)
    v = decode(F64, d)
    if v[0] in ("zero", "inf"):
        return encode(F32, v)
    return encode(F32, round_to(F32, v[1], "rn"))


# --- The cases ------------------------------------------------------------------------------

def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2"): return ("creg", v, comp, vec)
def k0f(bits): return ("const", ("0f", f"0f{bits:08x}"))
def k0d(bits): return ("const", ("0d", f"0d{bits:016x}"))
def kdec(text): return ("const", ("dec", text))


def case(t, rnd, ftz, sat, a, b, dst="reg", guard=None, regs=None):
    """One instruction: `mul{.rnd}{.ftz}{.sat}.t dst, a, b`. `dst` is a register (`reg`), a
    component of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of
    a `.v4`), or the register of `a` or `b` (`same_a`, `same_b`). `a` and `b` are registers,
    components (`cr`) or constants, or `b` is `"a"`: the register of `a`. `guard` is None,
    True or False. `regs` are the types of the registers of `dst`, `a` and `b`."""
    rt = "b64" if t == "f32x2" else t
    return {"t": t, "rnd": rnd, "ftz": ftz, "sat": sat, "a": a, "b": b, "dst": dst,
            "guard": guard, "regs": regs or (rt, rt, rt)}


def width(t):
    return 32 if t == "f32" else 64


def mods(k):
    return ".".join(x for x in [k["rnd"], "ftz" if k["ftz"] else None, "sat" if k["sat"] else None,
                                k["t"]] if x)


def operand_bits(k, o):
    if o[0] in ("reg", "creg"):
        return o[1]
    return const_bits(k["t"], o[1])


def name(k):
    def op(o):
        if o == "a":
            return "itself"
        w = width(k["t"])
        if o[0] == "reg":
            return f"{o[1]:#0{w // 4 + 2}x}"
        if o[0] == "creg":
            return f"{o[1]:#0{w // 4 + 2}x} in .{o[2]} of a .{o[3]}"
        return f"const {o[1][1]}"

    where = {"reg": "", "same_a": " to a", "same_b": " to b"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    rt = "b64" if k["t"] == "f32x2" else k["t"]
    types = "" if k["regs"] == (rt, rt, rt) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"mul.{mods(k)} {op(k['a'])} * {op(k['b'])}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other components of the
# vector register.
BEFORE = {32: 0x0D0C0B0A, 64: 0x0D0C0B0A0D0C0B0A}
# Each component of a vector register starts with its own value, so that a component that
# changes shows which one it came from.
COMP = {c: {32: v * 0x11111111, 64: v * 0x1111111111111111} for c, v in zip("xyzw", (1, 2, 3, 4))}


def before(k):
    if k["dst"] == "same_a":
        return operand_bits(k, k["a"])
    if k["dst"] == "same_b":
        return operand_bits(k, k["a"] if k["b"] == "a" else k["b"])
    return BEFORE[width(k["t"])]


def spec(k):
    """The result the section gives: the bits, or None for a NaN (in an element of
    `.f32x2`: a list of two, each the bits or None)."""
    if k["guard"] is False:
        return before(k)
    a = operand_bits(k, k["a"])
    b = operand_bits(k, k["a"] if k["b"] == "a" else k["b"])
    if k["t"] == "f32x2":
        return [mul_bits(F32, k["rnd"], k["ftz"], False, (a >> (32 * i)) & 0xffffffff,
                         (b >> (32 * i)) & 0xffffffff) for i in range(2)]
    f = F32 if k["t"] == "f32" else F64
    return mul_bits(f, k["rnd"], k["ftz"], k["sat"], a, b)


def agrees(k, want, got):
    """The device's bits are what the section gives: equal, and for a NaN some NaN."""
    if k["t"] == "f32x2" and k["guard"] is not False:
        return all((got >> (32 * i)) & 0xffffffff == w if w is not None
                   else is_nan(F32, (got >> (32 * i)) & 0xffffffff) for i, w in enumerate(want))
    if want is None:
        return is_nan(F32 if k["t"] == "f32" else F64, got)
    return got == want


def show(k, want):
    if isinstance(want, list):
        return "(" + ", ".join("a NaN" if w is None else f"{w:#010x}" for w in want) + ")"
    return "a NaN" if want is None else f"{want:#x}"


def ties(f):
    """Pairs of positive numbers whose product is, in units of the distance between
    numbers there: a tie with an even neighbour toward zero, a tie with an odd one, just
    above a tie, and just below one. Products near 1, and the same scaled into a high
    binade."""
    h, u = f.p // 2, Fraction(2) ** -f.m
    want = {"even": [], "odd": [], "above": [], "below": []}
    for bmul in (Fraction(1), Fraction(3, 2), Fraction(5, 4)):
        b = bmul * (1 + Fraction(2) ** -h)
        for x in range(2 ** (h - 1) - 6, 2 ** (h - 1) + 7):
            for y in [i * 2 ** h for i in range(5)] + [3 * 2 ** h + 1, 5 * 2 ** h + 1]:
                a = 1 + (x + y) * u
                if a >= 2 or b >= 2:
                    continue
                neg, lo, rem, _ = split(f, a * b)
                if rem == Fraction(1, 2):
                    want["odd" if lo % 2 else "even"].append((a, b))
                elif Fraction(1, 2) < rem < Fraction(1, 2) + Fraction(1, 64):
                    want["above"].append((a, b))
                elif Fraction(1, 2) - Fraction(1, 64) < rem < Fraction(1, 2):
                    want["below"].append((a, b))
    out = []
    for kind in ("even", "odd", "above", "below"):
        assert len(want[kind]) >= 3, f"no {kind} ties for {f.name}"
        out += want[kind][:3]
    return out


def overflow_tie(f):
    """Two numbers of the format whose product is the tie above the largest number,
    `(2^(p+1) - 1) * 2^(emax - p)`."""
    n = 2 ** (f.p + 1) - 1
    if (f.p + 1) % 2 == 0:
        a, b = 2 ** ((f.p + 1) // 2) - 1, 2 ** ((f.p + 1) // 2) + 1
    else:
        a = next(d for d in range(3, 2 ** ((f.p + 2) // 2), 2) if n % d == 0 and n // d < 2 ** f.p)
        b = n // a
    assert a * b == n and a < 2 ** f.p and b < 2 ** f.p
    ea = floor_log2(Fraction(a))
    return Fraction(a) / 2 ** ea, Fraction(b) * Fraction(2) ** (f.emax - f.p + ea)


def pairs(f):
    """The pairs of operands every form of a type is run with, as bits."""
    n = lambda x: num(f, x)
    neg = lambda x: x ^ f.sign
    two = Fraction(2)
    ulp = two ** -f.m
    inf = lambda s: f.inf | (f.sign if s < 0 else 0)
    out = []
    ta, tb = overflow_tie(f)
    for s in (1, -1):
        for a, b in ties(f):
            out += [(n(s * a), n(b)), (n(a * two ** 60), n(s * b * two ** 20))]
        out += [
            # Exact products.
            (n(s * 2), n(3)), (n(s * Fraction(1, 2)), n(Fraction(1, 4))), (n(Fraction(3, 2)), n(s * Fraction(3, 2))),
            (n(s * (1 + ulp)), n(1 - ulp / 2)), (n(s * 7), n(-Fraction(1, 8))), (n(s * f.maxf), n(1)),
            (n(s * f.maxf / 4), n(4)), (n(s * two ** f.emax), n(Fraction(1, 2) + ulp / 2)),
            # Overflow: by a little, by much, at the tie above the largest number, just below it
            # and just above it.
            (n(s * f.maxf), n(2)), (n(s * two ** f.emax), n(two ** f.emax)), (n(s * f.maxf), n(f.maxf)),
            (n(s * ta), n(tb)), (n(s * ta), n(tb) - 1), (n(s * ta), n(tb) + 1), (n(s * f.maxf), n(1 + ulp)),
            (n(s * two ** (f.emax // 2 + 1)), n(two ** (f.emax // 2))),
            # Subnormal products: exact, at a tie between two subnormal numbers, just above and
            # below one; underflow to zero and to the smallest subnormal number.
            (n(s * f.minnorm), n(Fraction(1, 2))), (n(s * f.minnorm), n(Fraction(3, 4))),
            (n(s * f.minsub), n(Fraction(3, 2))), (n(s * f.minsub), n(Fraction(5, 2))),
            (n(s * f.minsub * 3), n(Fraction(1, 2))), (n(s * f.minsub), n(Fraction(3, 2) + ulp)),
            (n(s * f.minsub), n(Fraction(3, 2) - ulp)), (n(s * f.minsub), n(Fraction(1, 2))),
            (n(s * f.minsub), n(Fraction(1, 2) + ulp)), (n(s * f.minsub), n(Fraction(1, 4))),
            (n(s * f.minsub), n(f.minsub)), (n(s * f.minnorm), n(f.minnorm)),
            (n(s * f.minnorm * (1 + ulp)), n(1 - ulp)), (n(s * two ** -(f.emax // 2)), n(two ** (f.emin + f.emax // 2 - 3))),
            # The boundary of `.ftz`: exact products just below the smallest normal number that
            # round to it in some modes. `(1 - 2^-p) 2^emin` has `p` significant bits: below
            # the smallest normal number after rounding with an unbounded exponent, in every
            # mode, and the smallest normal number when rounded in the format to nearest.
            # `(1 - 2^-2m) 2^emin` rounds to the smallest normal number to nearest and upward.
            (n(s * (1 - ulp / 2)), n(f.minnorm)), (n(s * (1 - ulp)), n(f.minnorm * (1 + ulp))),
            (n(s * (1 - ulp / 2)), n(f.minnorm * (1 + ulp))), (n(s * (1 - ulp)), n(f.minnorm * (1 + 2 * ulp))),
            # Subnormal operands: times a large number, which makes the product normal.
            (n(s * f.minsub), n(two ** f.p)), (n(s * f.minnorm / 2), n(4)), (n(s * (f.minnorm - f.minsub)), n(2)),
            (n(s * f.minsub * 5), n(f.maxf)), (n(s * f.minnorm / 2), n(f.minnorm / 2)),
            # Zeros and infinities.
            (n(0), n(s * 5)), (neg(n(0)), n(s * 5)), (n(0), n(s * f.minsub)), (neg(n(0)), n(s * f.maxf)),
            (n(0), inf(s)), (inf(s), neg(n(0))), (inf(s), n(2)), (inf(s), n(-f.minsub)), (inf(s), inf(1)),
            (inf(s), inf(-1)), (n(s * f.minsub), inf(1)), (n(s * f.minnorm / 2), inf(-1)),
            # For `.sat`: 1 exactly, above 1, below 0, between, at 1 by rounding.
            (n(s * Fraction(1, 2)), n(2)), (n(s * Fraction(3, 2)), n(Fraction(3, 4))), (n(s * Fraction(3, 2)), n(Fraction(3, 2))),
            (n(s * Fraction(1, 2)), n(Fraction(1, 2))), (n(s * (1 - ulp / 2)), n(1 + ulp)),
            (n(s * (1 + ulp)), n(1 - ulp)), (n(s * f.maxf), n(f.minsub)),
        ]
    # Zeros of each sign with each other.
    z, mz = n(0), neg(n(0))
    out += [(z, z), (z, mz), (mz, z), (mz, mz)]
    # NaNs: quiet and signalling, of either sign, with payloads.
    q = f.inf | (1 << (f.m - 1))
    nans = [q, q | f.sign, q | 0x12345, q | f.sign | 0x2a5, f.inf | 1, f.inf | f.sign | 0x12345,
            f.inf | (1 << (f.m - 2)), (f.inf | (1 << f.m) - 1) | f.sign]
    for x in nans:
        out += [(x, n(1)), (n(-2), x), (x, f.inf), (f.inf | f.sign, x), (x, z), (mz, x), (x, n(Fraction(1, 2)))]
    for x, y in zip(nans, nans[1:] + nans[:1]):
        out.append((x, y))
    # Pairs of pseudo-random bits, and of pseudo-random numbers near 1.
    rng = random.Random(9735 + f.w)
    for _ in range(40):
        out.append((rng.getrandbits(f.w), rng.getrandbits(f.w)))
    for _ in range(40):
        a = num(f, 1) + rng.getrandbits(f.m // 2) * rng.choice([1, 2 ** (f.m // 2)])
        b = num(f, 1) - 1 - rng.getrandbits(f.m - 2)
        out.append((a | (f.sign if rng.getrandbits(1) else 0), b))
    return list(dict.fromkeys(out))


def forms():
    """The 35 forms of the section: (type, rounding modifier, ftz, sat)."""
    out = []
    for rnd in ROUNDINGS:
        for ftz in (False, True):
            for sat in (False, True):
                out.append(("f32", rnd, ftz, sat))
        for ftz in (False, True):
            out.append(("f32x2", rnd, ftz, False))
        out.append(("f64", rnd, False, False))
    return out


CASES = []
P32, P64 = pairs(F32), pairs(F64)
for t, rnd, ftz, sat in forms():
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    if t == "f32x2":
        # Element 0 has the pairs in order and element 1 the same pairs from the middle on,
        # so that each element sees every pair and a NaN of one element meets a number in
        # the other.
        h = len(P32) // 2
        for i, (a0, b0) in enumerate(P32):
            a1, b1 = P32[(i + h) % len(P32)]
            CASES.append(case(a=r(a0 | (a1 << 32)), b=r(b0 | (b1 << 32)), **K))
    else:
        for a, b in (P32 if t == "f32" else P64):
            CASES.append(case(a=r(a), b=r(b), **K))

# Operands and destinations, for some forms of each type.
ONE32, HALF32, ONE64 = 0x3f800000, 0x3f000000, 0x3ff0000000000000
for t, rnd, ftz, sat in [("f32", "rn", False, False), ("f32", "rz", True, False), ("f32", None, False, True),
                         ("f32", "rp", True, True), ("f32", None, False, False), ("f64", "rn", False, False),
                         ("f64", "rm", False, False), ("f64", None, False, False), ("f32x2", "rn", False, False),
                         ("f32x2", "rm", True, False), ("f32x2", None, False, False)]:
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    f = F32 if t != "f64" else F64
    if t == "f32x2":
        x, y = 0x3fc00000 | (0x00000003 << 32), 0x40200000 | (0xbf800001 << 32)
        bits_reg = "b64"
    else:
        x, y = num(f, Fraction(3, 2)), num(f, Fraction(5, 2))
        bits_reg = f"b{width(t)}"
    # Constants as either source and as both.
    if t == "f32":
        for c in [k0f(ONE32), k0f(0x7fc12345), k0f(0xff800000), k0f(0x00000003), k0f(0x80000000),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123),
                  k0d(0x47efffffefffffff), k0d(0x3810000000000000)]:
            CASES += [case(a=r(num(f, 7)), b=c, **K), case(a=c, b=r(num(f, -7)), **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), **K), case(a=k0f(0x7f7fffff), b=k0f(0x40000000), **K),
                  case(a=k0f(0x3f800800), b=k0f(0x3f800800), **K), case(a=k0f(0x00000001), b=k0f(0x7f800000), **K),
                  case(a=k0f(0x00800000), b=k0f(0x3f000000), **K)]
    elif t == "f64":
        for c in [k0d(ONE64), k0d(0x7ff8000000012345), k0d(0xfff0000000000000), k0d(0x0000000000000003),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75")]:
            CASES += [case(a=r(num(f, 7)), b=c, **K), case(a=c, b=r(num(f, -7)), **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), **K),
                  case(a=k0d(0x7fefffffffffffff), b=k0d(0x4000000000000000), **K),
                  case(a=k0d(0x3ff0000004000000), b=k0d(0x3ff0000008000000), **K)]
    # Registers of the bit-size type.
    rt = "b64" if t == "f32x2" else t
    if t != "f32x2":
        for regs in [(bits_reg, rt, rt), (rt, bits_reg, rt), (rt, rt, bits_reg), (bits_reg, bits_reg, bits_reg)]:
            CASES.append(case(a=r(x), b=r(y), regs=regs, **K))
    # Components as sources.
    CASES += [case(a=cr(x, "x"), b=cr(y, "y"), **K), case(a=cr(x, "y"), b=r(y), **K),
              case(a=r(x), b=cr(y, "x"), **K)]
    if t == "f32":
        CASES += [case(a=cr(x, "z", "v4"), b=cr(y, "w", "v4"), **K)]
    # Guards on a register destination, the destination as a source, one register twice.
    CASES += [case(a=r(x), b=r(y), guard=True, **K), case(a=r(x), b=r(y), guard=False, **K),
              case(a=r(x), b=r(y), dst="same_a", **K), case(a=r(x), b=r(y), dst="same_b", **K),
              case(a=r(x), b=r(y), dst="same_a", guard=True, **K),
              case(a=r(x), b=r(y), dst="same_a", guard=False, **K),
              case(a=r(x), b="a", **K)]
    # A component of a vector register as destination, with and without a guard.
    for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), b=r(y), dst=d, **K), case(a=r(x), b=r(y), dst=d, guard=True, **K),
                  case(a=r(x), b=r(y), dst=d, guard=False, **K)]
    if t == "f32x2":
        # A NaN in one element and a number in the other, to a component.
        CASES.append(case(a=r(0x7fa00000 | (ONE32 << 32)), b=r(ONE32 | (ONE32 << 32)), dst="comp:y", **K))
    if t == "f32":
        # Where a component as destination meets an edge: a NaN, a subnormal product, an
        # overflow, a zero of either sign.
        for a, b in [(0x7fc00000, ONE32), (0x00800000, HALF32), (0x7f7fffff, 0x40000000), (0x80000000, ONE32),
                     (0x00000001, 0x7f800000)]:
            for d in ["comp:x", "comp:y", "comp4:w"]:
                CASES.append(case(a=r(a), b=r(b), dst=d, **K))
    if sat:
        # Where `.sat` clamps, to a component: above 1, at 1, below 0, -0, a NaN, an
        # infinity; and within the range.
        for a, b in [(num(f, Fraction(3, 2)), num(f, Fraction(3, 2))), (num(f, Fraction(-1, 2)), num(f, Fraction(1, 2))),
                     (0x80000000, ONE32), (0x7f800000, 0x00000000), (0x7fc00000, ONE32),
                     (0xff800000, ONE32), (0x7f7fffff, 0x7f7fffff), (num(f, Fraction(1, 2)), num(f, Fraction(3, 4))),
                     (0x00800000, HALF32), (HALF32, 0x40000000), (0x3f800001, 0x3f7fffff),
                     (0x7f7fffff, 0x40000000), (0x00000001, 0x7f800000)]:
            for d in ["comp:x", "comp:y", "comp4:w"]:
                CASES.append(case(a=r(a), b=r(b), dst=d, **K))
                CASES.append(case(a=r(a), b=r(b), dst=d, guard=True, **K))
# The example of the section: `mul.ftz.f32 circumf, radius, pi`.
CASES += [case("f32", None, True, False, r(0x40400000), kdec("3.14159265358979")),
          case("f32", None, True, False, r(0x00400000), k0f(0x40490fdb))]

# A case is there once: the lists above meet.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. Observed on 2026-12-08 with CUDA 13.2, with `ptxas -O0`
    and with `-O3`, for every case of the kind:

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value the first holds (`COMP["x"]`; each component starts with its own value), for the
      three types and every form tried. The first component keeps its value;
    * D2: `mul.sat.f32` with a component of a vector register as destination and no guard
      does not clamp: the result is that of the same form without `.sat`, `.ftz` applied,
      for the first, the second, the third and the fourth component, above 1, below 0,
      `-0`, an infinity and a NaN (`0x7fffffff`, the device's NaN). Within the range the
      result is the same either way. Under a guard that holds the result is clamped."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    w = width(k["t"])
    if k["guard"] is False and comp in ("y", "z", "w"):
        return COMP["x"][w], "D1"
    if k["sat"] and comp and k["guard"] is None:
        plain = spec(dict(k, sat=False))
        return (0x7fffffff if plain is None else plain), "D2"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `mul.f64`. The model does not define it (`STRICTER`); the device's reading is recorded.
STRICT_CASES = []
for rnd in ROUNDINGS:
    for c in [0x3f800000, 0x7f800000, 0xbf800000]:
        STRICT_CASES.append(case("f64", rnd, False, False, r(num(F64, 2)), k0f(c)))
STRICT_CASES.append(case("f64", "rn", False, False, k0f(0x3f800000), k0f(0x40000000)))


def strict_reading(k):
    """The product with the constant's 32 bits extended with zeros, as the device reads a
    single-precision constant where a double is expected for `add`, `setp` and `call`
    (`docs/deviations.md`, 3)."""
    return spec(k)


# --- The device ------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a
    component the three other components of its vector register (a `.v2` has one)."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t};")
        if t.endswith("32"):
            lines.append(f" .reg .v4 .{t} %w_{t}, %wa_{t}, %wb_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(k, o, which, rt):
        w = width(k["t"])
        if o[0] == "const":
            return o[1][1]
        reg = f"%{which}_{rt}"
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, vec = o
            v = f"%{'v' if vec == 'v2' else 'w'}{which}_{rt}"
            comps = ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]
            for c in comps:
                if c != comp:
                    body.append(f" mov.b{w} {v}.{c}, {COMP[c][w]};")
            body.append(f" mov.b{w} {v}.{comp}, {reg};")
            return f"{v}.{comp}"
        return reg

    for i, k in enumerate(cases):
        w = width(k["t"])
        rd, ra, rb = k["regs"]
        a = source(k, k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k, k["b"], "b", rb)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] in ("same_a", "same_b"):
            dst = a if k["dst"] == "same_a" else b
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        else:
            kind, comp = k["dst"].split(":")
            vec = f"%v_{rd}" if kind == "comp" else f"%w_{rd}"
            comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
            others = [f"{vec}.{c}" for c in comps if c != comp]
            for o in others:
                body.append(f" mov.b{w} {o}, {COMP[o[-1]][w]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}mul.{mods(k)} {dst}, {a}, {b};")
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


def launch(code, mem, size, opt):
    """Assemble the module, run it with the buffer holding `mem` (8 bytes each), and give
    the buffer."""
    src, image = os.path.join(TMP, "mul.ptx"), os.path.join(TMP, "mul.o")
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner(), image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    return bytes(int(x, 16) for x in res.split())


def run(cases, opt):
    code, mem, out = kernel(cases)
    data = launch(code, mem, out + 32 * len(cases), opt)
    got = []
    for i, k in enumerate(cases):
        mask = 2 ** width(k["t"]) - 1
        vals = struct.unpack_from("<QQQQ", data, out + 32 * i)
        got.append((vals[0] & mask, [v & mask for v in vals[1:]]))
    return got


def observe(cases=None, opt="-O0"):
    """Every case with what the device gives: the destination, and the other components
    of the vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    got = []
    for i in range(0, len(cases), 1500):
        got += run(cases[i:i + 1500], opt)
    return list(zip(cases, got))


def kept_others(k, others):
    """The other components of the vector register keep their values."""
    if k["dst"].startswith("comp"):
        kind, comp = k["dst"].split(":")
        rest = [c for c in (["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]) if c != comp]
        return all(o == COMP[c][width(k["t"])] for o, c in zip(others, rest))
    return True


# --- What the product left with its destination -------------------------------------------------

def add_exact(f, mode, ftz, x, c):
    """An exact value `x` (decoded, or ('nan',)) plus the decoded `c`, rounded once: what an
    `add` gives for two operands, or for a product it uses as it is; with `.ftz` the operand
    `c` flushed, and the result flushed as `mul_values` does. None for a NaN."""
    if ftz:
        c = flush(f, c)
    kinds = {x[0], c[0]}
    if "nan" in kinds:
        return None
    if x[0] == "inf" and c[0] == "inf":
        return encode(f, x) if x[1] == c[1] else None
    if "inf" in kinds:
        return encode(f, x if x[0] == "inf" else c)
    s = (x[1] if x[0] == "num" else 0) + (c[1] if c[0] == "num" else 0)
    if s == 0:
        if x[0] == "zero" and c[0] == "zero" and x[1] == c[1]:
            return encode(f, x)
        return encode(f, ("zero", mode == "rm"))
    if ftz and tiny_after_rounding(f, s, mode):
        return encode(f, ("zero", s < 0))
    return encode(f, round_to(f, s, mode))


def exact_product(f, ftz, a, b):
    """The exact product of two decoded operands, with `.ftz` the operands flushed and the
    product not: what a `mul` without a rounding modifier leaves with its destination."""
    if ftz:
        a, b = flush(f, a), flush(f, b)
    neg = is_neg(a) != is_neg(b)
    kinds = {a[0], b[0]}
    if "nan" in kinds or kinds == {"inf", "zero"}:
        return ("nan",)
    if "inf" in kinds:
        return ("inf", neg)
    if "zero" in kinds:
        return ("zero", neg)
    return ("num", a[1] * b[1])


# `mul t, a, b; add d, t, c` and `add d, c, t`: (type, modifiers of the `mul`, of the `add`,
# whether the model lets the `add` use the product, the product as the second source). For
# `.f32` the product is written to `.y` of a `.v2 .f32` register and read from there. A
# `mul.sat` is not among them: to a component it does not clamp (D2), and to a register
# `ptxas` does not fuse it (`scripts/probes/fusion.py`).
FUSION = []
for t in ("f32x2", "f32"):
    for mm, am, fusable in [(["ftz"], ["ftz"], True), ([], [], True), (["rn"], [], False), ([], ["rn"], False),
                            (["ftz"], [], False), ([], ["ftz"], False)]:
        for side in (False, True):
            FUSION.append((t, mm, am, fusable, side))

# The operands `a`, `b` and `c`, in single precision: `a = b = 1 + 2^-12` and
# `c = -(1 + 2^-11)`, whose product rounded to nearest cancels `c`, and fused leaves
# `2^-24`; the same with `b` negated and `c` positive, which fused leaves `-2^-24`;
# `2^-126` times 1/2 plus `2^-126`, which `.ftz` on the product alone makes `2^-126`; 3 times
# 5 plus 1, where both agree. Element 1 of `.f32x2` has the next triple, so that the
# register of the first triple, and with `.ftz` that of the second too, has two elements in
# which fusion shows: one fused and the other not would show there.
FUSION_OPS = [(0x3f800800, 0x3f800800, 0xbf801000), (0x3f800800, 0xbf800800, 0x3f801000),
              (0x00800000, 0x3f000000, 0x00800000), (0x40400000, 0x40a00000, 0x3f800000)]


def fusion_kernel():
    """A kernel with one `mul` and `add` pair for each case of `FUSION` and each triple of
    operands, loaded from memory; the product's register is written again after the `add`
    and is not stored, so that an assembler that may fuse does (`scripts/probes/fusion.py`).
    Gives the module, the values of the buffer, and the place of each result."""
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .b64 %a2, %b2, %c2, %t2, %d2; .reg .f32 %a, %b, %c, %d;",
             " .reg .v2 .f32 %v;",
             " ld.param.u64 %buf, [pbuf];"]
    mem, places = [], []

    def load(v, reg, w):
        mem.append(v)
        lines.append(f" ld.global.b{w} {reg}, [%buf+{8 * (len(mem) - 1)}];")

    for t, mm, am, _, side in FUSION:
        for j, (a, b, c) in enumerate(FUSION_OPS):
            if t == "f32x2":
                a1, b1, c1 = FUSION_OPS[(j + 1) % len(FUSION_OPS)]
                for v, reg in zip((a | (a1 << 32), b | (b1 << 32), c | (c1 << 32)), ("%a2", "%b2", "%c2")):
                    load(v, reg, 64)
                srcs = "%c2, %t2" if side else "%t2, %c2"
                lines += [f" mul.{'.'.join(mm + ['f32x2'])} %t2, %a2, %b2;",
                          f" add.{'.'.join(am + ['f32x2'])} %d2, {srcs};",
                          " mov.b64 %t2, 0;"]
                res = "%d2"
            else:
                for v, reg in zip((a, b, c), ("%a", "%b", "%c")):
                    load(v, reg, 32)
                srcs = "%c, %v.y" if side else "%v.y, %c"
                lines += [" mov.f32 %v.x, 0f00000000;",
                          f" mul.{'.'.join(mm + ['f32'])} %v.y, %a, %b;",
                          f" add.{'.'.join(am + ['f32'])} %d, {srcs};",
                          " mov.f32 %v.y, 0f00000000;"]
                res = "%d"
            mem.append(0)
            places.append(len(mem) - 1)
            lines.append(f" st.global.b{64 if t == 'f32x2' else 32} [%buf+{8 * places[-1]}], {res};")
    lines += [" ret;", "}"]
    return "\n".join(lines) + "\n", mem, places


def fusion_results(mm, am, a, b, c):
    """For one element: the result without fusion, and the fused one (None for a NaN)."""
    ftz_m, ftz_a = "ftz" in mm, "ftz" in am
    rm = next((x for x in mm if x in ("rn", "rz", "rm", "rp")), None)
    ra = next((x for x in am if x in ("rn", "rz", "rm", "rp")), None)
    t_bits = mul_bits(F32, rm, ftz_m, "sat" in mm, a, b)
    t_val = None if t_bits is None else decode(F32, t_bits)
    if t_val is not None and ftz_a:
        t_val = flush(F32, t_val)
    plain = None if t_val is None else add_exact(F32, ra or "rn", ftz_a, t_val, decode(F32, c))
    fused = add_exact(F32, "rn", ftz_a, exact_product(F32, ftz_m, decode(F32, a), decode(F32, b)), decode(F32, c))
    return plain, fused


def check_fusion(opt):
    """The pairs of `FUSION`: with `-O0` the whole register is the result without fusion;
    otherwise one of the two the model has for the instruction, every element without
    fusion or every element fused, the fused one only where the model lets the `add` use
    the product. A register with one element fused and the other not fails. Prints which
    the device gave."""
    code, mem, places = fusion_kernel()
    data = launch(code, mem, 8 * len(mem), opt)
    fail, at = 0, 0
    for t, mm, am, fusable, side in FUSION:
        for j, (a, b, c) in enumerate(FUSION_OPS):
            got = struct.unpack_from("<Q", data, 8 * places[at])[0]
            at += 1
            elems = [(a, b, c)] + ([FUSION_OPS[(j + 1) % len(FUSION_OPS)]] if t == "f32x2" else [])
            # The model has one choice of the assembler for the whole instruction: the register
            # is either every element without fusion, or every element fused.
            res = [fusion_results(mm, am, x, y, z) for x, y, z in elems]
            fits = lambda g, w: g == w or (w is None and is_nan(F32, g))
            elem = lambda i: (got >> (32 * i)) & 0xffffffff
            is_plain = all(fits(elem(i), p) for i, (p, _) in enumerate(res))
            is_fused = all(fits(elem(i), f) for i, (_, f) in enumerate(res))
            if is_plain and is_fused:
                seen = ["the same either way"]
            elif is_plain:
                seen = ["not fused"]
            elif is_fused and fusable:
                seen = ["fused" + (", both elements" if t == "f32x2" else "")]
            else:
                seen = [f"{got:#x}, which the model does not have"]
            bad = not (is_plain or (opt != "-O0" and is_fused and fusable))
            pr = "the product as the second source" if side else "the product as the first source"
            where = "" if t == "f32x2" else " to .y of a .v2 .f32"
            n = (f"mul.{'.'.join(mm + [t])}{where}; add.{'.'.join(am + [t])}, {pr}: "
                 f"{a:#010x} * {b:#010x} + {c:#010x}" + (" and the next triple" if t == "f32x2" else ""))
            print(f"{'FAIL ' if bad else 'ok   '} {n}   ({', '.join(seen)})")
            fail |= bad
    return 1 if fail else 0


def check_reference():
    """A check of the code of the reference, not a reference for it: double precision to
    nearest against the host's multiplication, which is IEEE 754 binary64 rounded to
    nearest, on the pairs of `P64` and 20,000 more: of pseudo-random bits, and of
    pseudo-random numbers whose product is near the smallest normal number or the largest
    one. The other modes and single precision have no such counterpart on the host; the
    device checks them."""
    rng = random.Random(20261208)
    todo = list(P64) + [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(10000)]
    for _ in range(5000):
        # Products from about 2^-1086 to 2^-920: below the smallest subnormal number, subnormal,
        # and around the smallest normal number; a subnormal operand one time in forty.
        a = ((1023 + rng.randrange(-64, 64)) << 52) | rng.getrandbits(52)
        todo.append((a, (rng.randrange(0, 40) << 52) | rng.getrandbits(52)))
    for _ in range(5000):
        todo.append((num(F64, 1) + rng.getrandbits(52), ((rng.randrange(2030, 2047)) << 52) | rng.getrandbits(52)))
    todo = [(a & (2 ** 64 - 1), b & (2 ** 64 - 1)) for a, b in todo]
    as_float = lambda b: struct.unpack("<d", struct.pack("<Q", b))[0]
    as_bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
    bad = 0
    for a, b in todo:
        want, x = mul_bits(F64, "rn", False, False, a, b), as_float(a) * as_float(b)
        if (x != x and want is not None) or (x == x and want != as_bits(x)):
            bad += 1
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's double multiplication on {len(todo) - bad} of {len(todo)} pairs")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    if not record:
        fail = check_reference()
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        nan_note = ""
        if want is None or (isinstance(want, list) and None in want):
            nan_note = f"   (the device's NaN: {d:#x})"
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(k, want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(k, want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(k, want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(k, want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{nan_note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(k, want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for k, (d, _) in observe(STRICT_CASES, opt):
        n, reading = name(k), strict_reading(k)
        if record:
            print(f"    {n!r}: {d:#x},   with the 32 bits extended with zeros {show(k, reading)}")
        elif d == reading:
            print(f"ok    {n}   (STRICTER: not defined; the device reads the constant's 32 bits "
                  f"extended with zeros and gives {d:#x})")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {show(k, reading)}")
            fail = 1
    fail |= check_fusion(opt)
    return fail


if __name__ == "__main__":
    sys.exit(main())
