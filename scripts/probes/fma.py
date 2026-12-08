#!/usr/bin/env python3
"""Floating-point `fma` on the device (PTX ISA 9.7.3.6).

```
fma.rnd{.ftz}{.sat}.f32  d, a, b, c;
fma.rnd{.ftz}.f32x2      d, a, b, c;
fma.rnd.f64              d, a, b, c;

.rnd = { .rn, .rz, .rm, .rp };
```

"Performs a fused multiply-add with no loss of precision in the intermediate product and
addition." For `.f32x2` the operands are `.b64`; "`fA[0] = a[0:31]; fA[1] = a[32:63]`",
the same for `b` and `c`, and `d[i] = fA[i] * fB[i] + fC[i]`. This runs each of the 28
forms of the section on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model. It
is exact: an operand is decoded into a `Fraction` (or a zero with its sign, an infinity, a
NaN); "the product of `a` and `b` to infinite precision" is the product of the two
fractions, `c` is added to it "again in infinite precision", and "the resulting value is
then rounded" once, by `round_to` of `scripts/probes/add-float.py`, which finds the two
neighbours of the exact value in the format and picks one as the mode says. Nothing uses
the floating point of the host; only a check of this code does (`check_reference`, the
first line printed: double precision to nearest against the host's `math.fma`, where the
host has one). The rules taken from the spec:

* the rounding modes (Notes; "no default"): `.rn` to nearest, a tie to the even
  neighbour; `.rz` toward zero; `.rm` toward minus infinity; `.rp` toward plus infinity.
  "Instructions that support rounding modifiers are IEEE-754 compliant" (9.7.3), so
  IEEE 754 (5.4.1, 6.1, 6.3, 7.2) settles the rest: a result beyond the largest number is
  an infinity, or the largest number of that sign where the mode rounds toward zero from
  there; an exact result of zero is `+0`, and `-0` under `.rm`, unless the product is a
  zero and `c` a zero of its sign, which the result keeps; zero times infinity is a NaN,
  whatever `c` is, and so is an infinite product plus an infinity of the other sign, and
  any operation with a NaN; an infinite product plus a number is that infinity, and a
  finite product plus an infinity is that infinity;
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": an input below
  the smallest normal number is a zero of its sign. A result is flushed where it is
  subnormal "after rounding" in the sense of IEEE 754 (7.5): the exact value rounded to
  the precision of the format as though the exponent had no lower bound is below the
  smallest normal number. The spec does not say before or after rounding; the cases at
  the boundary (`(1 - 2^-p) * 2^emin` and its neighbours) show which reading the device
  has, and the core has this one (`PTXLean/Instructions/Floats.lean`). The flushed zero
  has the sign of the exact result;
* `.sat` "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN, a
  negative result and `-0` give `+0`, a result above 1 gives 1; with `.ftz` the result is
  flushed first;
* a NaN result: "Single-precision instructions return an unspecified NaN", and "NaN
  payloads are supported for double-precision instructions" (9.7.3), which does not say
  which payload of three. The model says only that the result is a NaN, the oracle's
  choice. So here a NaN result must be some NaN of the format, element by element for
  `.f32x2`; what the device gives is printed beside it;
* a constant: `0f` and `0d` are the bits they spell; a decimal constant is a double; a
  double constant "is converted to the appropriate floating-point size" (4.5.2), to the
  nearest single for `.f32` (`const_bits` of `add-float.py`).

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does, for `.f32`, `.f64` and each element of `.f32x2`, in every form:

* results where the fused value differs from the product rounded first and then added:
  the rounding error of a product recovered exactly (`a * b - rn(a * b)`), a product that
  overflows brought back into range by `c`, a product whose rounding would cancel;
* ties of the exact result in each mode, made by the product alone, by the product and
  `c`, and just above and below them, in both signs; a tie at the largest number;
* exact results, and cancellation to zero: the sign of a zero result in each mode, zero
  products with zeros of either sign as `c`;
* overflow, to an infinity or to the largest number by mode, and at the tie above the
  largest number;
* subnormal results, among them the boundary of `.ftz` (`(1 - 2^-p) * 2^emin`, a tie
  between the largest subnormal number and the smallest normal one), and products below
  the smallest subnormal number;
* subnormal operands in each position, with `.ftz` and without;
* zero times infinity with a NaN, a number, an infinity and a zero as `c`; infinities of
  one sign and of opposite signs;
* quiet and signalling NaNs of either sign with payloads, in each position and in several;
* `.sat` at 0, 1, below 0, above 1, for `-0`, for a NaN, for infinities, at 1 by a tie,
  and with `.ftz` on a subnormal result;
* triples of pseudo-random bits from a fixed seed, and products of pseudo-random numbers
  nearly cancelled by `c`;

and for some forms of each type:

* constants as each operand and as all three: `0f` and `0d` constants of special values
  (a NaN with a payload, an infinity, a subnormal number), decimal ones, a double constant
  that is not a single (0.1) for `.f32`; for `.f32x2` none, which `ptxas` rejects;
* registers of the bit-size type of the size as each source and as the destination;
* components of vector registers as the sources (`.v2` and `.v4`);
* a guard that holds and one that does not, on a register destination;
* a component of a vector register as destination: the first and the second of a `.v2`,
  the third and the fourth of a `.v4` (`.f32`), without a guard, with a guard that holds
  and with one that does not (`docs/deviations.md`, D1), and with `.sat` where it clamps
  (D2 was found for `add.sat.f32`);
* the destination as each source, and one register as two sources and as all three.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component
through a scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler
does not know its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant in `fma.f64`. The section has no such operand; the device's result is recorded
there, and the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case
is `ok` as long as the device gives what was recorded, and fails when a later toolkit
changes it, so that the form can then be defined.

  fma.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  fma.py --record   print what the device gives beside what the section says
  fma.py -O3        the same with the optimizer of the assembler on, which is not the model's
  fma.py --levels   compare the bits of every case with -O0 and with -O3 with each other
"""
import importlib.util, math, os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

# The formats, rounding and constants of floating-point `add` (9.7.3.3), which are the
# same here: `F`, `decode`, `encode`, `num`, `floor_log2`, `round_to`, `flush`, `is_neg`,
# `is_nan` and `const_bits`.
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)
F32, F64 = af.F32, af.F64
decode, encode, num, floor_log2 = af.decode, af.encode, af.num, af.floor_log2
round_to, flush, is_neg, is_nan, const_bits = af.round_to, af.flush, af.is_neg, af.is_nan, af.const_bits

ROUNDINGS = ["rn", "rz", "rm", "rp"]


# --- The reference --------------------------------------------------------------------------

def tiny_after_rounding(f, x, mode):
    """The exact number `x` (not zero), rounded to the precision of the format as though
    the exponent had no lower bound, is below the smallest normal number (IEEE 754, 7.5)."""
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
    return k * q < f.minnorm


def value(v):
    return v[1] if v[0] == "num" else 0


def fma_values(f, mode, ftz, sat, a, b, c):
    """What the section gives for three decoded operands: a decoded value, or ('nan',)."""
    if ftz:
        a, b, c = flush(f, a), flush(f, b), flush(f, c)
    sp = is_neg(a) != is_neg(b)                  # the sign of the product
    if "nan" in (a[0], b[0], c[0]):
        r = ("nan",)
    elif (a[0] == "inf" and b[0] == "zero") or (a[0] == "zero" and b[0] == "inf"):
        r = ("nan",)                             # zero times infinity, whatever c is
    elif a[0] == "inf" or b[0] == "inf":
        r = ("nan",) if c[0] == "inf" and c[1] != sp else ("inf", sp)
    elif c[0] == "inf":
        r = c
    elif (a[0] == "zero" or b[0] == "zero") and c[0] == "zero":
        r = ("zero", sp) if c[1] == sp else ("zero", mode == "rm")
    else:
        x = value(a) * value(b) + value(c)       # exact
        if x == 0:
            r = ("zero", mode == "rm")
        elif ftz and tiny_after_rounding(f, x, mode):
            r = ("zero", x < 0)
        else:
            r = round_to(f, x, mode)
    if sat:
        if r[0] == "nan" or r[0] == "zero" or is_neg(r):
            r = ("zero", False)
        elif r[0] == "inf" or r[1] > 1:
            r = ("num", Fraction(1))
    return r


def fma_bits(f, mode, ftz, sat, a, b, c):
    """The bits the section gives for the bits of three operands, or None for a NaN."""
    r = fma_values(f, mode, ftz, sat, decode(f, a), decode(f, b), decode(f, c))
    return None if r[0] == "nan" else encode(f, r)


def unfused_bits(f, mode, a, b, c):
    """The product rounded first and then added, both in the mode: what `fma` is not. Only
    to say which cases show the difference."""
    pa, pb, pc = decode(f, a), decode(f, b), decode(f, c)
    if "nan" in (pa[0], pb[0], pc[0]):
        return None
    if pa[0] == "num" and pb[0] == "num":
        p = round_to(f, pa[1] * pb[1], mode)
    else:
        prod = fma_values(f, mode, False, False, pa, pb, ("zero", is_neg(pa) != is_neg(pb)))
        if prod[0] == "nan":
            return None
        p = prod
    r = af.add_values(f, mode, False, False, p, pc)
    return None if r[0] == "nan" else encode(f, r)


# --- The cases ------------------------------------------------------------------------------

def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2"): return ("creg", v, comp, vec)
k0f, k0d, kdec = af.k0f, af.k0d, af.kdec


def case(t, rnd, ftz, sat, a, b, c, dst="reg", guard=None, regs=None):
    """One instruction: `fma.rnd{.ftz}{.sat}.t dst, a, b, c`. `dst` is a register (`reg`), a
    component of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of
    a `.v4`), or the register of a source (`same_a`, `same_b`, `same_c`). A source is a
    register, a component (`cr`) or a constant; `b` and `c` can also be `"a"` or `"b"`: the
    register of that source. `guard` is None, True or False. `regs` are the types of the
    registers of `dst`, `a`, `b` and `c`."""
    rt = "b64" if t == "f32x2" else t
    return {"t": t, "rnd": rnd, "ftz": ftz, "sat": sat, "a": a, "b": b, "c": c, "dst": dst,
            "guard": guard, "regs": regs or (rt, rt, rt, rt)}


def width(t):
    return 32 if t == "f32" else 64


def mods(k):
    return ".".join(x for x in [k["rnd"], "ftz" if k["ftz"] else None, "sat" if k["sat"] else None,
                                k["t"]] if x)


def resolve(k, o):
    """A source, with a reference to another source replaced by that source."""
    while isinstance(o, str):
        o = k[o]
    return o


def operand_bits(k, o):
    o = resolve(k, o)
    if o[0] in ("reg", "creg"):
        return o[1]
    return const_bits(k["t"], o[1])


def name(k):
    w = width(k["t"])

    def op(o):
        if isinstance(o, str):
            return f"the register of {o}"
        if o[0] == "reg":
            return f"{o[1]:#0{w // 4 + 2}x}"
        if o[0] == "creg":
            return f"{o[1]:#0{w // 4 + 2}x} in .{o[2]} of a .{o[3]}"
        return f"const {o[1][1]}"

    where = {"reg": "", "same_a": " to a", "same_b": " to b", "same_c": " to c"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    rt = "b64" if k["t"] == "f32x2" else k["t"]
    types = "" if k["regs"] == (rt,) * 4 else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"fma.{mods(k)} {op(k['a'])} * {op(k['b'])} + {op(k['c'])}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other components of the
# vector register.
BEFORE = {32: 0x0D0C0B0A, 64: 0x0D0C0B0A0D0C0B0A}
OTHER = {32: 0x11111111, 64: 0x1111111111111111}


def before(k):
    if k["dst"].startswith("same_"):
        return operand_bits(k, k[k["dst"][5:]])
    return BEFORE[width(k["t"])]


def spec(k):
    """The result the section gives: the bits, or None for a NaN (in an element of
    `.f32x2`: a list of two, each the bits or None)."""
    if k["guard"] is False:
        return before(k)
    a, b, c = (operand_bits(k, k[x]) for x in "abc")
    if k["t"] == "f32x2":
        return [fma_bits(F32, k["rnd"], k["ftz"], False, (a >> (32 * i)) & 0xffffffff,
                         (b >> (32 * i)) & 0xffffffff, (c >> (32 * i)) & 0xffffffff)
                for i in range(2)]
    f = F32 if k["t"] == "f32" else F64
    return fma_bits(f, k["rnd"], k["ftz"], k["sat"], a, b, c)


def fused_shows(k):
    """The case is one where rounding the product first gives another result."""
    if k["t"] == "f32x2" or k["ftz"] or k["sat"] or k["guard"] is False:
        return False
    f = F32 if k["t"] == "f32" else F64
    a, b, c = (operand_bits(k, k[x]) for x in "abc")
    return unfused_bits(f, k["rnd"], a, b, c) != fma_bits(f, k["rnd"], False, False, a, b, c)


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


def triples(f):
    """The triples of operands every form of a type is run with, as bits."""
    n = lambda x: num(f, x)
    two = Fraction(2)
    ulp = two ** -f.m                      # the distance between 1 and the next number
    h = f.p // 2
    tie_a, tie_b = 1 + two ** -h, 1 + two ** -(f.p - h)   # a product with a tie: 1 + .. + 2^-p
    big = two ** (f.emax - f.p)            # half the distance between the largest numbers
    inf = lambda s: f.inf | (f.sign if s < 0 else 0)
    z, mz = 0, f.sign
    rng = random.Random(9736 + f.w)
    out = []
    for s in (1, -1):
        out += [
            # The fused result differs from the product rounded first: the low part of a
            # product that its rounding would lose, with all of it cancelled or some.
            (n(s * (1 + ulp)), n(1 + ulp), n(-s * (1 + 2 * ulp))),
            (n(s * (1 + ulp)), n(1 + ulp), n(-s)),
            (n(s * (1 + ulp)), n(1 - ulp / 2), n(-s)),
            (n(s * (1 + 3 * ulp)), n(1 + 5 * ulp), n(-s * (1 + 8 * ulp))),
            # A product that overflows, brought back by c; one that underflows to zero
            # unless c is added first.
            (n(s * f.maxf), n(2), n(-s * f.maxf)), (n(s * two ** f.emax), n(2), n(-s * two ** f.emax)),
            (n(s * f.minsub), n(Fraction(3, 4)), n(s * f.minnorm)),
            # Ties of the exact result: by the product alone (to the even neighbour, below);
            # moved by c to an odd neighbour (above); just beside them.
            (n(s * tie_a), n(tie_b), z), (n(s * tie_a), n(tie_b), n(s * ulp)),
            (n(s * tie_a), n(tie_b), n(s * two ** (-2 * f.p))),
            (n(s * tie_a), n(tie_b), n(-s * two ** (-2 * f.p))),
            (n(s * tie_a), n(-tie_b), n(s * 4)),
            # A tie made by c of the other sign, which takes half a unit away.
            (n(s * Fraction(1, 2)), n(1 + ulp), n(-s * two ** -(f.p + 1))),
            # Ties in a high binade, and at the largest number.
            (n(s * 3), n(two ** 40), n(s * two ** (41 - f.p))),
            (n(s * f.maxf), n(1), n(s * big)), (n(s * f.maxf), n(1), n(s * big * Fraction(7, 8))),
            (n(s * f.maxf), n(1), n(s * big * Fraction(9, 8))),
            # Exact results.
            (n(s * 3), n(2), n(1)), (n(s * Fraction(1, 2)), n(Fraction(1, 4)), n(Fraction(1, 8))),
            (n(s * Fraction(3, 2)), n(Fraction(5, 2)), n(-Fraction(3, 4))),
            # Cancellation to zero.
            (n(s * 3), n(2), n(-s * 6)), (n(s * f.maxf), n(1), n(-s * f.maxf)),
            (n(s * f.minsub), n(1), n(-s * f.minsub)), (n(s * f.minnorm), n(Fraction(1, 2)), n(-s * f.minnorm / 2)),
            (n(s * (1 + ulp)), n(1 - ulp), n(-s)),
            # Zero products, with zeros of either sign and with numbers as c.
            (z, n(s), z), (z, n(s), mz), (mz, n(s), z), (mz, n(s), mz),
            (z, n(s * 5), n(-3)), (n(s), mz, n(f.minsub)), (n(s * f.minsub), z, mz),
            # Products below the smallest subnormal number, with a zero as c.
            (n(s * f.minsub), n(f.minsub), z), (n(s * f.minsub), n(-f.minsub), mz),
            (n(s * f.minsub), n(Fraction(1, 2)), z), (n(s * f.minsub), n(Fraction(3, 4)), mz),
            # Overflow: to an infinity or to the largest number by mode.
            (n(s * f.maxf), n(2), z), (n(s * f.maxf), n(f.maxf), n(-s * f.maxf)), (n(s * f.maxf), n(1), n(s * f.maxf)),
            # Subnormal results: exact, at a tie, and at the boundary of `.ftz`: the tie
            # between the largest subnormal number and the smallest normal one,
            # `(1 - 2^-p) * 2^emin`, which has p bits; and beside it.
            (n(s * f.minnorm), n(Fraction(1, 2)), z), (n(s * f.minnorm), n(Fraction(3, 4)), z),
            (n(s * 3 * f.minsub), n(Fraction(1, 2)), z), (n(s * f.minnorm), n(1 - two ** -f.p), z),
            (n(s * f.minnorm), n(1 - two ** -f.p), n(s * f.minsub)),
            (n(s * f.minnorm), n(1 - two ** -f.p), n(-s * f.minsub)),
            (n(s * f.minnorm * (1 + ulp)), n(1 - ulp), z),
            (n(s * 4 * f.minnorm), n(Fraction(1, 2)), n(-s * Fraction(3, 2) * f.minnorm)),
            # Subnormal operands in each position.
            (n(s * f.minsub), n(two ** f.m), z), (n(two ** f.m), n(s * f.minsub), n(f.minnorm)),
            (n(s * (f.minnorm - f.minsub)), n(2), z), (n(1), n(1), n(s * f.minsub)),
            (n(s * f.minsub), n(1), n(s * f.minsub)), (n(s * f.minsub), n(two ** (f.m + 2)), n(-s * f.minnorm)),
            (n(s * 3), n(f.maxf / 4), n(s * f.minsub)),
            # Infinities: of one sign, of opposite signs, from a product that overflows.
            (inf(s), n(1), n(1)), (inf(s), n(-1), n(5)), (n(2), inf(s), inf(s)), (inf(s), n(1), inf(-s)),
            (inf(s), n(-1), inf(s)), (n(s * f.maxf), n(2), inf(-s)), (n(1), n(1), inf(s)),
            (n(s * f.minsub), inf(1), z), (inf(s), inf(-1), n(1)),
            # Zero times infinity, with a NaN, a number, an infinity and a zero as c.
            (z, inf(s), n(1)), (inf(s), z, f.inf | (1 << (f.m - 1))), (mz, inf(s), inf(1)),
            (inf(s), mz, n(s * f.maxf)), (z, inf(-s), mz), (inf(s), n(s * f.minsub), z),
        ]
    # For `.sat`: 1 exactly, above 1, below 0, between, -0, at 1 by a tie.
    out += [(n(Fraction(1, 2)), n(1), n(Fraction(1, 2))), (n(Fraction(3, 4)), n(1), n(Fraction(3, 4))),
            (n(-Fraction(1, 2)), n(1), n(Fraction(1, 4))), (n(Fraction(1, 4)), n(1), n(Fraction(1, 8))),
            (mz, n(1), mz), (n(1 - two ** -f.p), n(1), n(two ** -(f.p + 1))),
            (n(Fraction(1, 2)), n(2), n(-two ** -(f.p + 2))), (n(f.minsub), n(1), z)]
    # NaNs: quiet and signalling, of either sign, with payloads, in each position.
    q = f.inf | (1 << (f.m - 1))
    nans = [q, q | f.sign, q | 0x12345, q | f.sign | 0x2a5, f.inf | 1, f.inf | f.sign | 0x12345,
            f.inf | (1 << (f.m - 2)), (f.inf | (1 << f.m) - 1) | f.sign]
    for x in nans:
        out += [(x, n(1), n(1)), (n(-2), x, n(1)), (n(1), n(1), x), (x, f.inf, z), (z, f.inf, x),
                (f.inf, n(1), x)]
    for x, y, w in zip(nans, nans[1:] + nans[:1], nans[2:] + nans[:2]):
        out += [(x, y, w), (x, y, n(1)), (n(1), x, y)]
    # Triples of pseudo-random bits; products of pseudo-random numbers with c the negated
    # product rounded to nearest (the rounding error is the result) or a number near it.
    for _ in range(40):
        out.append((rng.getrandbits(f.w), rng.getrandbits(f.w), rng.getrandbits(f.w)))
    def finite():
        while True:
            x = rng.getrandbits(f.w)
            v = decode(f, x)
            if v[0] == "num" and abs(v[1]) >= f.minnorm and Fraction(2) ** -60 < abs(v[1]) < Fraction(2) ** 60:
                return x
    for i in range(40):
        a, b = finite(), finite()
        p = round_to(f, decode(f, a)[1] * decode(f, b)[1], "rn")
        cbits = encode(f, p) ^ f.sign
        if i % 2:
            cbits += rng.choice([1, 2, 3])
        out.append((a, b, cbits))
    return list(dict.fromkeys(out))


def forms():
    """The 28 forms of the section: (type, rounding modifier, ftz, sat)."""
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
T32, T64 = triples(F32), triples(F64)
for t, rnd, ftz, sat in forms():
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    if t == "f32x2":
        # Element 0 has the triples in order and element 1 the same triples from the middle
        # on, so that each element sees every triple and a NaN of one element meets a number
        # in the other.
        h = len(T32) // 2
        for i, (a0, b0, c0) in enumerate(T32):
            a1, b1, c1 = T32[(i + h) % len(T32)]
            CASES.append(case(a=r(a0 | (a1 << 32)), b=r(b0 | (b1 << 32)), c=r(c0 | (c1 << 32)), **K))
    else:
        for a, b, c in (T32 if t == "f32" else T64):
            CASES.append(case(a=r(a), b=r(b), c=r(c), **K))

# Operands and destinations, for some forms of each type.
ONE32, HALF32, ONE64 = 0x3f800000, 0x3f000000, 0x3ff0000000000000
for t, rnd, ftz, sat in [("f32", "rn", False, False), ("f32", "rz", True, False), ("f32", "rm", False, True),
                         ("f32", "rp", True, True), ("f64", "rn", False, False), ("f64", "rm", False, False),
                         ("f64", "rp", False, False), ("f32x2", "rn", False, False),
                         ("f32x2", "rm", True, False), ("f32x2", "rz", False, False)]:
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    f = F32 if t != "f64" else F64
    if t == "f32x2":
        x, y, w = 0x3fc00000 | (0x00000003 << 32), 0x40200000 | (0xbf800001 << 32), 0xbf000000 | (0x3f800000 << 32)
        bits_reg = "b64"
    else:
        x, y, w = num(f, Fraction(3, 2)), num(f, Fraction(5, 2)), num(f, Fraction(-1, 4))
        bits_reg = f"b{width(t)}"
    seven, mseven, one = num(f, 7), num(f, -7), num(f, 1)
    # Constants as each source and as all three.
    if t == "f32":
        for k in [k0f(ONE32), k0f(0x7fc12345), k0f(0xff800000), k0f(0x00000003), k0f(0x80000000),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123),
                  k0d(0x47efffffefffffff), k0d(0x3810000000000000)]:
            CASES += [case(a=k, b=r(seven), c=r(one), **K), case(a=r(mseven), b=k, c=r(one), **K),
                      case(a=r(seven), b=r(one), c=k, **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), c=kdec("-0.25"), **K),
                  case(a=k0f(0x7f7fffff), b=k0f(0x40000000), c=k0f(0xff7fffff), **K),
                  case(a=k0f(0x3f800001), b=k0f(0x3f800001), c=k0f(0xbf800002), **K),
                  case(a=k0f(0x00000001), b=k0f(0x3f000000), c=k0f(0x80000000), **K)]
    elif t == "f64":
        for k in [k0d(ONE64), k0d(0x7ff8000000012345), k0d(0xfff0000000000000), k0d(0x0000000000000003),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75")]:
            CASES += [case(a=k, b=r(seven), c=r(one), **K), case(a=r(mseven), b=k, c=r(one), **K),
                      case(a=r(seven), b=r(one), c=k, **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), c=kdec("-0.25"), **K),
                  case(a=k0d(0x7fefffffffffffff), b=k0d(0x4000000000000000), c=k0d(0xffefffffffffffff), **K),
                  case(a=k0d(0x3ff0000000000001), b=k0d(0x3ff0000000000001), c=k0d(0xbff0000000000002), **K)]
    # Registers of the bit-size type.
    rt = "b64" if t == "f32x2" else t
    if t != "f32x2":
        for regs in [(bits_reg, rt, rt, rt), (rt, bits_reg, rt, rt), (rt, rt, bits_reg, rt),
                     (rt, rt, rt, bits_reg), (bits_reg,) * 4]:
            CASES.append(case(a=r(x), b=r(y), c=r(w), regs=regs, **K))
    # Components as sources.
    CASES += [case(a=cr(x, "x"), b=cr(y, "y"), c=r(w), **K), case(a=cr(x, "y"), b=r(y), c=cr(w, "x"), **K),
              case(a=r(x), b=cr(y, "x"), c=cr(w, "y"), **K)]
    if t == "f32":
        CASES += [case(a=cr(x, "z", "v4"), b=cr(y, "w", "v4"), c=cr(w, "x", "v4"), **K)]
    # Guards on a register destination, the destination as each source, one register as
    # several sources.
    CASES += [case(a=r(x), b=r(y), c=r(w), guard=True, **K), case(a=r(x), b=r(y), c=r(w), guard=False, **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_a", **K), case(a=r(x), b=r(y), c=r(w), dst="same_b", **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_c", **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_c", guard=True, **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_c", guard=False, **K),
              case(a=r(x), b="a", c=r(w), **K), case(a=r(x), b=r(y), c="a", **K), case(a=r(x), b="a", c="a", **K)]
    # A component of a vector register as destination, with and without a guard.
    for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), b=r(y), c=r(w), dst=d, **K), case(a=r(x), b=r(y), c=r(w), dst=d, guard=True, **K),
                  case(a=r(x), b=r(y), c=r(w), dst=d, guard=False, **K)]
    if t == "f32x2":
        # A NaN in one element and a number in the other, to a component.
        CASES.append(case(a=r(0x7fa00000 | (ONE32 << 32)), b=r(ONE32 | (ONE32 << 32)), c=r(0), dst="comp:y", **K))
    if sat:
        # Where `.sat` clamps, to a component: above 1, at 1, below 0, -0, a NaN, an
        # infinity, zero times infinity; and within the range.
        for a, b, c in [(num(f, Fraction(3, 4)), ONE32, num(f, Fraction(3, 4))),
                        (num(f, Fraction(-1, 2)), ONE32, num(f, Fraction(1, 4))),
                        (0x80000000, ONE32, 0x80000000), (0x7f800000, ONE32, 0xff800000),
                        (0x7fc00000, ONE32, ONE32), (0xff800000, ONE32, ONE32),
                        (0x7f800000, 0, ONE32), (0x7f7fffff, 0x40000000, 0),
                        (num(f, Fraction(1, 4)), ONE32, num(f, Fraction(1, 8))),
                        (0x00000003, ONE32, 0x00000004), (HALF32, ONE32, HALF32)]:
            for d in ["comp:x", "comp:y", "comp4:w"]:
                CASES.append(case(a=r(a), b=r(b), c=r(c), dst=d, **K))
# The examples of the section: `fma.rn.ftz.f32 w,x,y,z;`, `@p fma.rn.f64 d,a,b,c;`, and
# `fma.rp.ftz.f32x2 p,q,r,s;`.
CASES += [case("f32", "rn", True, False, r(0x3f800001), r(0x3f800001), r(0xbf800002)),
          case("f64", "rn", False, False, r(0x3ff0000000000001), r(0x3ff0000000000001),
               r(0xbff0000000000002), guard=True),
          case("f32x2", "rp", True, False, r(0x3f800001 | (0x00000005 << 32)),
               r(0x3f800001 | (0x3f800000 << 32)), r(0xbf800002 | (0x80000001 << 32)))]

# A case is there once: the lists above meet.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. Observed on 2026-12-08 with CUDA 13.2, with `ptxas -O0`
    and with `-O3`, for every case of the kind:

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`OTHER`), for the
      three types and every form tried. The first component keeps its value;
    * D2: `fma.sat.f32` with a component of a vector register as destination and no guard
      does not clamp: the result is that of the same form without `.sat`, `.ftz` applied,
      for the first, the second and the fourth component, above 1, below 0, `-0`, an
      infinity, a NaN and zero times infinity (`0x7fffffff`, the device's NaN). Within the
      range the result is the same either way. Under a guard that holds the result is
      clamped."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    w = width(k["t"])
    if k["guard"] is False and comp in ("y", "z", "w"):
        return OTHER[w], "D1"
    if k["sat"] and comp and k["guard"] is None:
        plain = spec(dict(k, sat=False))
        return (0x7fffffff if plain is None else plain), "D2"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `fma.f64`. The model does not define it (`STRICTER`); the device's reading is recorded.
STRICT_CASES = []
for rnd in ROUNDINGS:
    for pos in "abc":
        for bits in [0x3f800000, 0x7f800000, 0xbf800000]:
            ops = {"a": r(num(F64, 2)), "b": r(num(F64, 3)), "c": r(num(F64, 1))}
            ops[pos] = k0f(bits)
            STRICT_CASES.append(case("f64", rnd, False, False, **ops))
STRICT_CASES.append(case("f64", "rn", False, False, k0f(0x3f800000), k0f(0x40000000), k0f(0x40400000)))


def strict_reading(k):
    """The result with the constant's 32 bits extended with zeros, as the device reads a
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
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %c_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t}, %vc_{t};")
        if t.endswith("32"):
            lines.append(f" .reg .v4 .{t} %w_{t}, %wa_{t}, %wb_{t}, %wc_{t};")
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
        rd, ra, rb, rc = k["regs"]
        srcs = {}
        for which, rt in zip("abc", (ra, rb, rc)):
            o = k[which]
            srcs[which] = srcs[o] if isinstance(o, str) else source(k, o, which, rt)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"].startswith("same_"):
            dst = srcs[k["dst"][5:]]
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
        body.append(f" {guard}fma.{mods(k)} {dst}, {srcs['a']}, {srcs['b']}, {srcs['c']};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "fma.ptx"), os.path.join(TMP, "fma.o")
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
    for i in range(0, len(cases), 1000):
        got += run(cases[i:i + 1000], runner, opt)
    return list(zip(cases, got))


def kept_others(k, others):
    """The other components of the vector register keep their values."""
    if k["dst"].startswith("comp"):
        n = 1 if k["dst"].startswith("comp:") else 3
        return all(o == OTHER[width(k["t"])] for o in others[:n])
    return True


def check_reference():
    """A check of the code of the reference, not a reference for it: double precision to
    nearest against the host's `math.fma` (Python 3.13 and later), which is IEEE 754
    fusedMultiplyAdd in binary64 rounded to nearest, on the triples of `T64` and 20,000
    more: of pseudo-random bits, and of pseudo-random products with c their negated
    rounding. The other modes and single precision have no such counterpart on the host;
    the device checks them.

    `math.fma` raises `ValueError` for an invalid operation and `OverflowError` where the
    result overflows, instead of returning a NaN or an infinity. The value compared is
    then made without the reference: a NaN for the first; for the second an infinity with
    the sign of the exact `a * b + c`, computed from the operands as `Fraction`s (a finite
    double converts to one exactly), which is what IEEE 754 gives when rounding to nearest
    overflows. How many such triples there are is printed."""
    if not hasattr(math, "fma"):
        print("ok    the reference is not checked against the host: this Python has no math.fma")
        return 0
    rng = random.Random(20261208)
    todo = list(T64) + [(rng.getrandbits(64), rng.getrandbits(64), rng.getrandbits(64)) for _ in range(10000)]
    as_float = lambda b: struct.unpack("<d", struct.pack("<Q", b))[0]
    as_bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
    for _ in range(10000):
        a, b = rng.getrandbits(63), rng.getrandbits(63)
        x = as_float(a) * as_float(b)
        if x == x and abs(x) != float("inf"):
            todo.append((a, b, as_bits(-x)))
    bad, invalid, overflow = 0, 0, 0
    for a, b, c in todo:
        want = fma_bits(F64, "rn", False, False, a, b, c)
        fa, fb, fc = as_float(a), as_float(b), as_float(c)
        try:
            x = math.fma(fa, fb, fc)
        except ValueError:
            invalid += 1
            x = float("nan")
        except OverflowError:
            overflow += 1
            exact = Fraction(fa) * Fraction(fb) + Fraction(fc)
            x = float("inf") if exact > 0 else -float("inf")
        if (x != x and want is not None) or (x == x and want != as_bits(x)):
            bad += 1
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's double fma on {len(todo) - bad} of {len(todo)} triples "
          f"({invalid} where the host raises for an invalid operation, taken as a NaN; {overflow} where it "
          f"raises for an overflow, taken as the infinity of the sign of the exact result)")
    return 1 if bad else 0


def levels():
    """The bits of every case, `STRICT_CASES` too, with `ptxas -O0` and with `-O3`, compared
    with each other: the destination and the other components. Each run compared with the
    reference alone does not show this where the result is a NaN, for which the reference
    takes any NaN. Exit status 1 if a case differs where neither result is a NaN."""
    fail, same, nan_diff = 0, 0, []
    cases = CASES + STRICT_CASES
    for (k, (d0, o0)), (_, (d3, o3)) in zip(observe(cases, "-O0"), observe(cases, "-O3")):
        if d0 == d3 and o0 == o3:
            same += 1
            continue
        w = 32 if k["t"] != "f64" else 64
        lanes = [(d0 >> (32 * i)) & 0xffffffff for i in range(2)] if k["t"] == "f32x2" else [d0]
        lanes3 = [(d3 >> (32 * i)) & 0xffffffff for i in range(2)] if k["t"] == "f32x2" else [d3]
        f = F64 if w == 64 else F32
        only_nans = o0 == o3 and all(x == y or (is_nan(f, x) and is_nan(f, y)) for x, y in zip(lanes, lanes3))
        if only_nans:
            nan_diff.append(k)
            print(f"ok    {name(k)}: another NaN, {d0:#x} with -O0 and {d3:#x} with -O3")
        else:
            fail = 1
            print(f"FAIL  {name(k)}: {d0:#x} {[hex(x) for x in o0]} with -O0, {d3:#x} {[hex(x) for x in o3]} with -O3")
    print(f"ok    {same} of {len(cases)} cases give the same bits with -O0 and -O3; "
          f"{len(nan_diff)} give another NaN; {len(cases) - same - len(nan_diff)} differ otherwise")
    return fail


def main():
    if "--levels" in sys.argv:
        return levels()
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen, fused = 0, set(), 0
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
        if want is None or (isinstance(want, list) and None in want):
            note = f"   (the device's NaN: {d:#x})"
        elif fused_shows(k):
            fused += 1
            note = "   (rounding the product first gives another result)"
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
            print(f"ok    {n}{note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(k, want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for k, (d, _) in observe(STRICT_CASES, opt):
        n, reading = name(k), strict_reading(k)
        if record:
            print(f"    {n!r}: {d:#x},   with the 32 bits extended with zeros {show(k, reading)}")
        elif agrees(k, reading, d):
            print(f"ok    {n}   (STRICTER: not defined; the device reads the constant's 32 bits "
                  f"extended with zeros and gives {d:#x})")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {show(k, reading)}")
            fail = 1
    if not record:
        print(f"ok    {fused} cases in which rounding the product first gives another result")
    return fail


if __name__ == "__main__":
    sys.exit(main())
