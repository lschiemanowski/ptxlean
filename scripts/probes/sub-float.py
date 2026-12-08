#!/usr/bin/env python3
"""Floating-point `sub` on the device (PTX ISA 9.7.3.4).

```
sub{.rnd}{.ftz}{.sat}.f32  d, a, b;
sub{.rnd}{.ftz}.f32x2      d, a, b;
sub{.rnd}.f64              d, a, b;

.rnd = { .rn, .rz, .rm, .rp };
```

"Performs subtraction and writes the resulting value into a destination register." For
`.f32x2` the operands are `.b64`; "`fA[0] = a[0:31]; fA[1] = a[32:63]`", the same for `b`,
and `d[i] = fA[i] - fB[i]`. This runs each of the 35 forms of the section on the local
GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is of, and
compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model. It
is exact: an operand is decoded into a `Fraction` (or a zero with its sign, an infinity, a
NaN), the second is subtracted from the first exactly, and the difference is rounded once
by `round_to`, which finds the two neighbours of the difference in the format and picks
one as the mode says. Nothing uses the floating point of the host; only a check of this
code does (`check_reference`, the first line printed: double precision to nearest against
the host's subtraction). The formats, the rounding and the constants are those of
`scripts/probes/add-float.py`, copied; `sub_values` is written out for the difference. The
rules taken from the spec:

* the rounding modes (Notes): `.rn` to nearest, a tie to the even neighbour; `.rz` toward
  zero; `.rm` toward minus infinity; `.rp` toward plus infinity; without a modifier `.rn`.
  "Instructions that support rounding modifiers are IEEE-754 compliant" (9.7.3), so
  IEEE 754 settles the rest: a difference beyond the largest number is an infinity, or the
  largest number of that sign where the mode rounds toward zero from there; a difference
  that is exactly zero is `+0`, and `-0` under `.rm`, unless the operands are zeros of
  opposite sign, where it has the sign of the first (`(+0) - (-0)` is `+0`, `(-0) - (+0)`
  is `-0`); an infinity minus an infinity of the same sign is a NaN, and so is any
  difference with a NaN; an infinity minus a number is that infinity, a number minus an
  infinity the infinity of the other sign;
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": an input below the
  smallest normal number is a zero of its sign, and so is a result. (A difference of two
  numbers of the format is a multiple of the smallest subnormal number, so below the
  smallest normal number it is exact.);
* `.sat` "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN, a
  negative result and `-0` give `+0`, a result above 1 gives 1; with `.ftz` the result is
  flushed first;
* a NaN result: "Single-precision instructions return an unspecified NaN", and "NaN
  payloads are supported for double-precision instructions" (9.7.3). The model says only
  that the result is a NaN, the oracle's choice. So here a NaN result must be some NaN of
  the format, element by element for `.f32x2`; what the device gives is printed beside
  it. The fuzzer's harness answers the oracle with `0x7fffffff` for a single-precision NaN
  it cannot replace (a component of a vector register as destination, an element of
  `.f32x2`); `NAN32` checks that this is the device's NaN for `sub` too;
* a constant: as in `scripts/probes/add-float.py` (`const_bits`).

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does, for `.f32`, `.f64` and each element of `.f32x2`, in every form:

* the pairs of operands of the probe of `add` (ties in each mode around 1 and in a high
  binade, exact results, cancellation, overflow, subnormal results and operands,
  infinities, NaNs with payloads as either operand and both, `.sat` at its edges,
  pseudo-random bits), which for a difference are other cases than for a sum;
* and those particular to a difference: `x - x` of numbers, of the largest number, of
  the smallest subnormal number and of zeros of either sign, in every rounding mode (the
  sign of a zero difference); differences of nearly equal numbers of one sign, which are
  exact; ties reached by a difference; infinities of the same sign (a NaN) and of
  opposite signs; a difference below the smallest normal number of two normal numbers;

and for some forms of each type:

* `x - x` with one register as both sources, in every form;
* constants as either operand and as both; registers of the bit-size type; components of
  vector registers as the sources; a guard that holds and one that does not; a component
  of a vector register as destination, without a guard, with a guard that holds and with
  one that does not (`docs/deviations.md`, D1), and with `.sat` where it clamps (D2); the
  destination as the first source and as the second;

and **`x - (-y)` beside `x + y`** (`PAIRED`): for every pair of operands of a type, every
rounding modifier and both settings of `.ftz` (single precision, also `.f32x2`), `sub` of
`x` and the negation of `y` (its sign bit flipped) and `add` of `x` and `y`, in one
module. Where the result is a number the two must have the same bits, and each what the
section gives. Where it is a NaN the two results are printed, and whether they are the same
bits: the section does not say which NaN.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component
through a scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler
does not know its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant in `sub.f64`. The section has no such operand; the device's result is recorded
there, and the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case
is `ok` as long as the device gives what was recorded, and fails when a later toolkit
changes it, so that the form can then be defined.

  sub-float.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  sub-float.py --record   print what the device gives beside what the section says
  sub-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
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
        assert n.denominator == 1 and 2 ** f.m <= n < 2 ** f.p and e <= f.emax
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


def round_to(f, x, mode):
    """The exact number `x` (not zero) rounded once to the format in the mode: the value
    ('num', q), ('zero', neg) or ('inf', neg)."""
    neg, a = x < 0, abs(x)
    e = max(floor_log2(a), f.emin)
    q = Fraction(2) ** (e - f.m)            # the distance between neighbours here
    n = a / q
    lo = n.numerator // n.denominator       # the neighbour toward zero, in units of q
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
    r = k * q
    if r > f.maxf:
        # Beyond the largest number: an infinity, unless the mode rounds toward zero
        # from there.
        toward_zero = mode == "rz" or (mode == "rm" and not neg) or (mode == "rp" and neg)
        return ("num", -f.maxf if neg else f.maxf) if toward_zero else ("inf", neg)
    if r == 0:
        return ("zero", neg)
    return ("num", -r if neg else r)


def flush(f, v):
    """`.ftz` on an input or a result: a number below the smallest normal one is a zero of
    its sign."""
    if v[0] == "num" and abs(v[1]) < f.minnorm:
        return ("zero", v[1] < 0)
    return v


def is_neg(v):
    return v[1] if v[0] in ("zero", "inf") else (v[0] == "num" and v[1] < 0)


def sub_values(f, mode, ftz, sat, a, b):
    """What the section gives for two decoded operands, `a - b`: a decoded value, or
    ('nan',)."""
    if ftz:
        a, b = flush(f, a), flush(f, b)
    if a[0] == "nan" or b[0] == "nan":
        r = ("nan",)
    elif a[0] == "inf" and b[0] == "inf":
        r = ("nan",) if a[1] == b[1] else a
    elif a[0] == "inf":
        r = a
    elif b[0] == "inf":
        r = ("inf", not b[1])
    elif a[0] == "zero" and b[0] == "zero":
        r = a if a[1] != b[1] else ("zero", mode == "rm")
    else:
        x = (a[1] if a[0] == "num" else 0) - (b[1] if b[0] == "num" else 0)
        r = ("zero", mode == "rm") if x == 0 else round_to(f, x, mode)
    if ftz:
        r = flush(f, r)
    if sat:
        if r[0] == "nan" or r[0] == "zero" or is_neg(r):
            r = ("zero", False)
        elif r[0] == "inf" or r[1] > 1:
            r = ("num", Fraction(1))
    return r


def add_values(f, mode, ftz, sat, a, b):
    """What the section gives for two decoded operands: a decoded value, or ('nan',)."""
    if ftz:
        a, b = flush(f, a), flush(f, b)
    if a[0] == "nan" or b[0] == "nan":
        r = ("nan",)
    elif a[0] == "inf" and b[0] == "inf":
        r = a if a[1] == b[1] else ("nan",)
    elif a[0] == "inf":
        r = a
    elif b[0] == "inf":
        r = b
    elif a[0] == "zero" and b[0] == "zero":
        r = a if a[1] == b[1] else ("zero", mode == "rm")
    else:
        x = (a[1] if a[0] == "num" else 0) + (b[1] if b[0] == "num" else 0)
        r = ("zero", mode == "rm") if x == 0 else round_to(f, x, mode)
    if ftz:
        r = flush(f, r)
    if sat:
        if r[0] == "nan" or r[0] == "zero" or is_neg(r):
            r = ("zero", False)
        elif r[0] == "inf" or r[1] > 1:
            r = ("num", Fraction(1))
    return r


def op_bits(op, f, mode, ftz, sat, a, b):
    """The bits the section gives for the bits of two operands of `op` (`sub`, or `add` for
    `PAIRED`), or None for a NaN."""
    values = sub_values if op == "sub" else add_values
    r = values(f, mode or "rn", ftz, sat, decode(f, a), decode(f, b))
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
    is its 32 bits; in `sub.f64`, which the section does not give one, they are what the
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


def case(t, rnd, ftz, sat, a, b, dst="reg", guard=None, regs=None, op="sub"):
    """One instruction: `sub{.rnd}{.ftz}{.sat}.t dst, a, b` (or `add`, for `PAIRED`). `dst`
    is a register (`reg`), a component of a vector register (`comp:x`, `comp:y` of a `.v2`;
    `comp4:z`, `comp4:w` of a `.v4`), or the register of `a` or `b` (`same_a`, `same_b`).
    `a` and `b` are registers, components (`cr`) or constants, or `b` is `"a"`: the
    register of `a`. `guard` is None, True or False. `regs` are the types of the registers
    of `dst`, `a` and `b`."""
    rt = "b64" if t == "f32x2" else t
    return {"t": t, "rnd": rnd, "ftz": ftz, "sat": sat, "a": a, "b": b, "dst": dst,
            "guard": guard, "regs": regs or (rt, rt, rt), "op": op}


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
    sign = "-" if k["op"] == "sub" else "+"
    return f"{k['op']}.{mods(k)} {op(k['a'])} {sign} {op(k['b'])}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other components of the
# vector register.
BEFORE = {32: 0x0D0C0B0A, 64: 0x0D0C0B0A0D0C0B0A}
OTHER = {32: 0x11111111, 64: 0x1111111111111111}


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
        return [op_bits(k["op"], F32, k["rnd"], k["ftz"], False, (a >> (32 * i)) & 0xffffffff,
                        (b >> (32 * i)) & 0xffffffff) for i in range(2)]
    f = F32 if k["t"] == "f32" else F64
    return op_bits(k["op"], f, k["rnd"], k["ftz"], k["sat"], a, b)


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


def pairs(f):
    """The pairs of operands every form of a type is run with, as bits: those of the probe
    of `add`, and those particular to a difference."""
    n = lambda x: num(f, x)
    neg = lambda x: x ^ f.sign
    two = Fraction(2)
    half = two ** -f.p                     # half the distance between 1 and the next number
    ulp = two ** -f.m
    out = []
    for s in (1, -1):
        out += [
            # Ties: between 1 and the next number, the even one below; between the next and
            # the one after, the even one above; just above and just below the tie.
            (n(s), n(s * half)), (n(s * (1 + ulp)), n(s * half)),
            (n(s), n(s * half * Fraction(9, 8))), (n(s), n(s * half * Fraction(7, 8))),
            (n(s * (1 + ulp)), n(s * half * Fraction(7, 8))),
            # A tie between 1 and the number below it.
            (n(s), n(-s * half / 2)), (n(s), n(-s * half / 2 * Fraction(5, 4))),
            # Ties and their neighbours in a high binade, and at three units.
            (n(s * two ** 40), n(s * two ** (40 - f.p))), (n(s * 3 * two ** 40), n(s * two ** (40 - f.p))),
            (n(s * (2 ** f.p - 1)), n(s * Fraction(1, 2))), (n(s * (2 ** f.p - 1)), n(s * Fraction(3, 2))),
            # Exact results.
            (n(s), n(s * 2)), (n(s * Fraction(1, 2)), n(s * Fraction(1, 4))), (n(s * 3), n(-s)),
            (n(s * Fraction(3, 2)), n(s * Fraction(5, 2))), (n(s * f.maxf / 2), n(s * f.maxf / 2)),
            # Cancellation to zero in a sum; the operands of a sum to zero.
            (n(s), n(-s)), (n(s * f.maxf), n(-s * f.maxf)), (n(s * f.minnorm), n(-s * f.minnorm)),
            (n(s * f.minsub), n(-s * f.minsub)), (n(s * Fraction(7, 2)), n(-s * Fraction(7, 2))),
            # Overflow: the largest number twice; at the tie above it; just below the tie;
            # one more.
            (n(s * f.maxf), n(s * f.maxf)), (n(s * f.maxf), n(s * two ** (f.emax - f.p))),
            (n(s * f.maxf), n(s * two ** (f.emax - f.p) * Fraction(7, 8))), (n(s * f.maxf), n(s)),
            (n(s * f.maxf), n(s * two ** (f.emax - f.p) * Fraction(9, 8))),
            # Subnormal results and operands.
            (n(s * f.minsub), n(s * f.minsub)), (n(s * f.minnorm), n(-s * f.minsub)),
            (n(s * (f.minnorm - f.minsub)), n(s * f.minsub)),
            (n(s * (f.minnorm - f.minsub)), n(s * (f.minnorm - f.minsub))),
            (n(s * f.minnorm), n(-s * f.minnorm / 2)), (n(s * 2 * f.minnorm), n(-s * Fraction(3, 2) * f.minnorm)),
            (n(s * f.minsub), n(s)), (n(-s * f.minsub), n(s)), (n(s * 3 * f.minsub), n(s * f.maxf)),
            (n(s * f.minnorm / 2), n(0)), (n(s * f.minsub), n(0)), (n(s * f.minsub), neg(n(0))),
            # Infinities.
            (f.inf | (f.sign if s < 0 else 0), n(1)), (f.inf | (f.sign if s < 0 else 0), n(-f.maxf)),
            (f.inf | (f.sign if s < 0 else 0), f.inf | (f.sign if s < 0 else 0)),
            (f.inf | (f.sign if s < 0 else 0), f.inf | (f.sign if s > 0 else 0)),
            (f.inf | (f.sign if s < 0 else 0), n(s * f.minsub)), (f.inf | (f.sign if s < 0 else 0), n(0)),
            (n(s * 5), f.inf | (f.sign if s > 0 else 0)),
            # For `.sat`: 1 exactly, above 1, below 0, between, at 1 by a tie.
            (n(s * Fraction(1, 2)), n(s * Fraction(1, 2))), (n(s * Fraction(3, 4)), n(s * Fraction(3, 4))),
            (n(s * Fraction(-1, 2)), n(s * Fraction(1, 4))), (n(s * Fraction(1, 4)), n(s * Fraction(1, 8))),
            (n(s * (1 - ulp / 2)), n(s * half / 2)),
            # --- Particular to a difference.
            # `x - x`: a zero, `-0` toward minus infinity only.
            (n(s), n(s)), (n(s * f.maxf), n(s * f.maxf)), (n(s * f.minsub), n(s * f.minsub)),
            (n(s * f.minnorm), n(s * f.minnorm)), (n(s * Fraction(7, 2)), n(s * Fraction(7, 2))),
            # Nearly equal numbers of one sign: exact (Sterbenz), also into the subnormal
            # numbers, and at the edges of a binade.
            (n(s * (1 + ulp)), n(s)), (n(s), n(s * (1 + ulp))), (n(s * 2), n(s * (2 - ulp))),
            (n(s * (2 - ulp)), n(s * 2)), (n(s * (1 + 3 * ulp)), n(s * (1 - ulp / 2))),
            (n(s * f.maxf), n(s * f.maxf / 2)), (n(s * f.minnorm * (1 + ulp)), n(s * f.minnorm)),
            (n(s * 2 * f.minnorm), n(s * (2 * f.minnorm - f.minsub))),
            # Ties reached by a difference: 1 minus half a unit below it, and in the other
            # direction; beside them.
            (n(s), n(s * half / 2)), (n(s * (1 + ulp)), n(-s * half)),
            (n(s), n(s * half / 2 * Fraction(5, 4))), (n(s), n(s * half / 2 * Fraction(3, 4))),
            # Overflow by a difference of opposite signs.
            (n(s * f.maxf), n(-s * f.maxf)), (n(s * f.maxf), n(-s * two ** (f.emax - f.p))),
            # `.sat`: 1 by a difference, and a difference below 0.
            (n(s * Fraction(3, 2)), n(s * Fraction(1, 2))), (n(s * Fraction(1, 4)), n(s * Fraction(1, 2))),
        ]
    # Zeros, and a zero minus itself in either sign.
    z, mz = n(0), neg(n(0))
    out += [(z, z), (z, mz), (mz, z), (mz, mz), (z, n(1)), (mz, n(-1)), (mz, n(f.minsub)),
            (n(1), z), (n(-1), mz), (z, f.inf), (mz, f.inf | f.sign)]
    # NaNs: quiet and signalling, of either sign, with payloads, as either operand.
    q = f.inf | (1 << (f.m - 1))
    nans = [q, q | f.sign, q | 0x12345, q | f.sign | 0x2a5, f.inf | 1, f.inf | f.sign | 0x12345,
            f.inf | (1 << (f.m - 2)), (f.inf | (1 << f.m) - 1) | f.sign]
    for x in nans:
        out += [(x, n(1)), (n(-2), x), (x, f.inf), (f.inf | f.sign, x), (x, z), (x, n(Fraction(1, 2))),
                (x, x), (mz, x)]
    for x, y in zip(nans, nans[1:] + nans[:1]):
        out.append((x, y))
    # Pairs of pseudo-random bits; nearly equal numbers of opposite sign and of one sign.
    rng = random.Random(9734 + f.w)
    for _ in range(40):
        out.append((rng.getrandbits(f.w), rng.getrandbits(f.w)))
    for flip in (True, False):
        for _ in range(40):
            x = rng.getrandbits(f.w - 1)
            if (x >> f.m) == (1 << f.e) - 1:
                x ^= 1 << (f.w - 2)
            y = (x + rng.choice([1, 2, 3, rng.getrandbits(8), rng.getrandbits(f.m // 2)])) & (f.sign - 1)
            if (y >> f.m) == (1 << f.e) - 1:
                y = x
            out.append((x, y ^ f.sign) if flip else (x | (y & f.sign), y))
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


def pair_operands(ps, i):
    """Element 0 has the pairs in order and element 1 the same pairs from the middle on, so
    that each element sees every pair and a NaN of one element meets a number in the
    other."""
    h = len(ps) // 2
    a0, b0 = ps[i]
    a1, b1 = ps[(i + h) % len(ps)]
    return a0 | (a1 << 32), b0 | (b1 << 32)


CASES = []
P32, P64 = pairs(F32), pairs(F64)
ONE32, HALF32, ONE64 = 0x3f800000, 0x3f000000, 0x3ff0000000000000
for t, rnd, ftz, sat in forms():
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    if t == "f32x2":
        for i in range(len(P32)):
            a, b = pair_operands(P32, i)
            CASES.append(case(a=r(a), b=r(b), **K))
        # `x - x` with one register as both sources.
        for x in [ONE32 | (0xc0400000 << 32), 0x00000001 | (0x7f7fffff << 32), 0x80000000 | 0]:
            CASES.append(case(a=r(x), b="a", **K))
    else:
        f = F32 if t == "f32" else F64
        for a, b in (P32 if t == "f32" else P64):
            CASES.append(case(a=r(a), b=r(b), **K))
        # `x - x` with one register as both sources: a number, the largest, the smallest
        # subnormal number, a zero of each sign, an infinity, a NaN.
        for x in [num(f, Fraction(7, 2)), num(f, -f.maxf), num(f, f.minsub), 0, f.sign, f.inf,
                  f.inf | (1 << (f.m - 1)) | 5]:
            CASES.append(case(a=r(x), b="a", **K))

# Operands and destinations, for some forms of each type.
for t, rnd, ftz, sat in [("f32", "rn", False, False), ("f32", "rz", True, False), ("f32", None, False, True),
                         ("f32", "rp", True, True), ("f32", "rm", False, False), ("f64", "rn", False, False),
                         ("f64", "rm", False, False), ("f64", None, False, False), ("f32x2", "rn", False, False),
                         ("f32x2", "rm", True, False), ("f32x2", None, False, False)]:
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    f = F32 if t != "f64" else F64
    if t == "f32x2":
        x, y = 0x3fc00000 | (0x00000003 << 32), 0x40200000 | (0xbf800001 << 32)
        bits_reg = "b64"
    else:
        x, y = num(f, Fraction(5, 2)), num(f, Fraction(3, 2))
        bits_reg = f"b{width(t)}"
    # Constants as either source and as both.
    if t == "f32":
        for c in [k0f(ONE32), k0f(0x7fc12345), k0f(0xff800000), k0f(0x00000003), k0f(0x80000000),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123),
                  k0d(0x47efffffefffffff), k0d(0x3810000000000000)]:
            CASES += [case(a=r(num(f, 7)), b=c, **K), case(a=c, b=r(num(f, -7)), **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), **K), case(a=k0f(0x7f7fffff), b=k0f(0xff7fffff), **K),
                  case(a=k0f(0x3f800000), b=k0f(0xb3800000), **K), case(a=k0f(0x00000001), b=k0f(0x00000001), **K),
                  case(a=k0f(0x7f800000), b=k0f(0x7f800000), **K), case(a=k0f(0x3f800000), b=k0f(0x3f800000), **K)]
    elif t == "f64":
        for c in [k0d(ONE64), k0d(0x7ff8000000012345), k0d(0xfff0000000000000), k0d(0x0000000000000003),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75")]:
            CASES += [case(a=r(num(f, 7)), b=c, **K), case(a=c, b=r(num(f, -7)), **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), **K),
                  case(a=k0d(0x7fefffffffffffff), b=k0d(0xffefffffffffffff), **K),
                  case(a=k0d(0x3ff0000000000000), b=k0d(0xbca0000000000000), **K),
                  case(a=k0d(0x3ff0000000000000), b=k0d(0x3ff0000000000000), **K)]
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
              case(a=r(x), b="a", **K), case(a=r(x), b="a", dst="same_a", **K)]
    # A component of a vector register as destination, with and without a guard.
    for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), b=r(y), dst=d, **K), case(a=r(x), b=r(y), dst=d, guard=True, **K),
                  case(a=r(x), b=r(y), dst=d, guard=False, **K)]
    if t == "f32x2":
        # A NaN in one element and a number in the other, to a component.
        CASES.append(case(a=r(0x7fa00000 | (ONE32 << 32)), b=r(ONE32 | (ONE32 << 32)), dst="comp:y", **K))
    if t == "f32":
        # A NaN to a component, where the harness answers the oracle: infinity minus
        # infinity, and a NaN operand.
        for d in ["comp:x", "comp4:w"]:
            CASES += [case(a=r(0x7f800000), b=r(0x7f800000), dst=d, **K),
                      case(a=r(0x7fa12345), b=r(ONE32), dst=d, **K)]
    if sat:
        # Where `.sat` clamps, to a component: above 1, at 1, below 0, -0, a NaN, an
        # infinity; and within the range.
        for a, b in [(num(f, Fraction(3, 2)), num(f, Fraction(-3, 4))), (num(f, Fraction(-1, 2)), num(f, Fraction(1, 4))),
                     (0x80000000, 0x00000000), (0x7f800000, 0x7f800000), (0x7fc00000, ONE32),
                     (0xff800000, ONE32), (0x7f7fffff, 0xff7fffff), (num(f, Fraction(1, 2)), num(f, Fraction(1, 8))),
                     (0x00000004, 0x00000003), (ONE32, HALF32)]:
            for d in ["comp:x", "comp:y", "comp4:w"]:
                CASES.append(case(a=r(a), b=r(b), dst=d, **K))
# The examples of the section: `sub.f32 c,a,b;` and `sub.rn.ftz.f32 f1,f2,f3;`; and
# `sub.rp.ftz.f32x2 d, a, b;` under a guard.
CASES += [case("f32", None, False, False, r(0x3f800001), r(0x33800000)),
          case("f32", "rn", True, False, r(0x00800001), r(0x00800000)),
          case("f32x2", "rp", True, False, r(0x3f800000 | (0x00000005 << 32)), r(0xb3800000 | (0x3f800000 << 32)),
               guard=True)]

# A case is there once: the lists above meet.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. Observed on 2026-12-08 with CUDA 13.2, with `ptxas -O0` and
    with `-O3`, for every case of the kind:

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`OTHER`), for the
      three types and every form tried. The first component keeps its value;
    * D2: `sub.sat.f32` with a component of a vector register as destination and no guard
      does not clamp: the result is that of the same form without `.sat`, `.ftz` applied,
      for the first, the second and the fourth component, above 1, below 0, `-0`, an
      infinity and a NaN (`0x7fffffff`, the device's NaN). Within the range the result is
      the same either way. Under a guard that holds the result is clamped."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    w = width(k["t"])
    if k["guard"] is False and comp in ("y", "z", "w"):
        return OTHER[w], "D1"
    if k["sat"] and comp and k["guard"] is None:
        plain = spec(dict(k, sat=False))
        return (NAN32 if plain is None else plain), "D2"
    return None


# The device's single-precision NaN: the harness of the fuzzer answers the oracle with it
# where it cannot replace a NaN (`Harness/InstrFuzz.lean`, `genSubFloat`), as for `add`.
NAN32 = 0x7fffffff


def nan_recorded(k, got):
    """A single-precision NaN result, in `.f32` and in each element of `.f32x2`, is
    `NAN32`; where the section gives a number there is nothing to check."""
    want = spec(k)
    if k["guard"] is False or k["t"] == "f64":
        return True
    if k["t"] == "f32x2":
        return all(w is not None or (got >> (32 * i)) & 0xffffffff == NAN32 for i, w in enumerate(want))
    return want is not None or got == NAN32


# `x - (-y)` beside `x + y`: for every pair of a type, every rounding modifier, `.ftz` on
# and off for single precision.
PAIRED = []
for t, ps in [("f32", P32), ("f64", P64), ("f32x2", P32)]:
    for rnd in ROUNDINGS:
        for ftz in ((False, True) if t != "f64" else (False,)):
            for i in range(len(ps)):
                if t == "f32x2":
                    a, b = pair_operands(ps, i)
                    nb = b ^ (F32.sign | (F32.sign << 32))
                else:
                    a, b = ps[i]
                    nb = b ^ (F32 if t == "f32" else F64).sign
                PAIRED.append((case(t, rnd, ftz, False, r(a), r(nb)),
                               case(t, rnd, ftz, False, r(a), r(b), op="add")))

# What `ptxas` accepts and the section does not have: a single-precision constant in
# `sub.f64`. The model does not define it (`STRICTER`); the device's reading is recorded.
STRICT_CASES = []
for rnd in ROUNDINGS:
    for c in [0x3f800000, 0x7f800000, 0xbf800000]:
        STRICT_CASES.append(case("f64", rnd, False, False, r(num(F64, 2)), k0f(c)))
STRICT_CASES.append(case("f64", "rn", False, False, k0f(0x3f800000), k0f(0x40000000)))


def strict_reading(k):
    """The difference with the constant's 32 bits extended with zeros, as the device reads a
    single-precision constant where a double is expected (`scripts/probes/add-float.py`)."""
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
                    body.append(f" mov.b{w} {v}.{c}, {OTHER[w]};")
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
                body.append(f" mov.b{w} {o}, {OTHER[w]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}{k["op"]}.{mods(k)} {dst}, {a}, {b};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "sub.ptx"), os.path.join(TMP, "sub.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 32 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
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
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(cases), 1500):
        got += run(cases[i:i + 1500], runner, opt)
    return list(zip(cases, got))


def kept_others(k, others):
    """The other components of the vector register keep their values."""
    if k["dst"].startswith("comp"):
        n = 1 if k["dst"].startswith("comp:") else 3
        return all(o == OTHER[width(k["t"])] for o in others[:n])
    return True


def check_reference():
    """A check of the code of the reference, not a reference for it: double precision to
    nearest against the host's subtraction and addition, which are IEEE 754 binary64
    rounded to nearest, on the pairs of `P64` and 20,000 more of pseudo-random bits. The
    other modes and single precision have no such counterpart on the host; the device
    checks them."""
    rng = random.Random(20261208)
    todo = P64 + [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(20000)]
    as_float = lambda b: struct.unpack("<d", struct.pack("<Q", b))[0]
    as_bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
    bad = 0
    for a, b in todo:
        for op, x in [("sub", as_float(a) - as_float(b)), ("add", as_float(a) + as_float(b))]:
            want = op_bits(op, F64, "rn", False, False, a, b)
            if (x != x and want is not None) or (x == x and want != as_bits(x)):
                bad += 1
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's double subtraction and addition on "
          f"{2 * len(todo) - bad} of {2 * len(todo)} results")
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
            # Only where what was recorded differs from the section: inside the range a
            # case of D2 gives what the section says, and is compared as any other.
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(k, want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(k, want)}")
                fail = 1
        elif good and not nan_recorded(k, d):
            print(f"FAIL  {n}: the device's NaN is {d:#x}; recorded was {NAN32:#x}, which the harness answers")
            fail = 1
        elif good:
            print(f"ok    {n}{nan_note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(k, want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    # `x - (-y)` beside `x + y`.
    flat = [k for p in PAIRED for k in p]
    got = observe(flat, opt)
    same_nan = other_nan = 0
    for i, (ks, ka) in enumerate(PAIRED):
        (_, (ds, _)), (_, (da, _)) = got[2 * i], got[2 * i + 1]
        ws, wa = spec(ks), spec(ka)
        nan = ws is None or (isinstance(ws, list) and None in ws)
        if record:
            print(f"    {name(ks)!r}: {ds:#x};   {name(ka)!r}: {da:#x}")
        elif not (agrees(ks, ws, ds) and agrees(ka, wa, da) and ws == wa):
            print(f"FAIL  {name(ks)}: {ds:#x}, the section gives {show(ks, ws)}; "
                  f"{name(ka)}: {da:#x}, the section gives {show(ka, wa)}")
            fail = 1
        elif not nan and ds != da:
            print(f"FAIL  {name(ks)} gives {ds:#x}, {name(ka)} gives {da:#x}")
            fail = 1
        elif nan:
            same_nan += ds == da
            other_nan += ds != da
            print(f"ok    {name(ks)} and {name(ka)}: a NaN, {ds:#x} and {da:#x}" +
                  ("" if ds == da else "   (other bits)"))
        else:
            print(f"ok    {name(ks)} = {name(ka)} = {ds:#x}")
    if not record:
        print(f"ok    x - (-y) and x + y: {len(PAIRED)} pairs of instructions; where the result "
              f"is a NaN, {same_nan} with the same bits and {other_nan} with other bits")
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
    return fail


if __name__ == "__main__":
    sys.exit(main())
