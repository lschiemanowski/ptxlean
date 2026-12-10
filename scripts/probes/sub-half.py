#!/usr/bin/env python3
"""Half-precision `sub` on the device (PTX ISA 9.7.4.2).

```
sub{.rnd}{.ftz}{.sat}.f16   d, a, b;
sub{.rnd}{.ftz}{.sat}.f16x2 d, a, b;
sub{.rnd}.bf16   d, a, b;
sub{.rnd}.bf16x2 d, a, b;

.rnd = { .rn };
```

"Performs subtraction and writes the resulting value into a destination register." For
`.f16x2` and `.bf16x2`, "`fA[0] = a[0:15]; fA[1] = a[16:31]`", the same for `b`, and
`d[i] = fA[i] - fB[i]`. This runs each of the 20 forms of the section on the local GPU, the
module assembled by `ptxas -O0`, which is the toolchain the model is of, and compares every
result with what the section says. Its frame is that of `scripts/probes/add-half.py`.

**The reference** is computed here, from the text of the spec and not from the model. It is
exact: an operand is decoded into a `Fraction` (or a zero with its sign, an infinity, a NaN),
the second is negated (`a - b` is `a + (-b)`, IEEE 754), the two are added exactly, and the
result is rounded once to nearest, a tie to the even neighbour (`round_rn`), in binary16 for
`.f16` and `.f16x2`, and in the format of 8 exponent and 7 fraction bits for `.bf16` and
`.bf16x2`. Nothing uses the floating point of the host; `scripts/probes/sub-half-exhaustive.c`
checks a reference of its own on every pair. The rules taken from the spec:

* `.rn`: "mantissa LSB rounds to nearest even"; "The default value of rounding modifier is
  `.rn`". IEEE 754 settles the rest, as for the single-precision `sub`: a difference beyond
  the largest number is an infinity; a difference that is exactly zero is `+0`, unless the
  operands are zeros of opposite signs, where it has the sign of the first (`-0 - +0` is
  `-0`); an infinity minus the same infinity is a NaN, and so is any difference with a NaN;
* `.ftz`: "`sub.ftz.{f16, f16x2}` flushes subnormal inputs and results to sign-preserving
  zero". A difference of two numbers of the format is a multiple of the smallest subnormal
  number, so below the smallest normal number it is exact: whether a result is subnormal
  before or after rounding is the same question, and no difference rounds up to the
  smallest normal number from below. The probe has the boundary: the largest subnormal
  number and the smallest normal one as operands and as differences, in both signs;
* `.sat`: "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN, a
  negative result and `-0` give `+0`, a result above 1 gives 1; with `.ftz` the result is
  flushed first;
* a NaN result: "Half-precision instructions return an unspecified NaN" (9.7.4). So a NaN
  result must be some NaN of the format, element by element for a packed type; what the
  device gives is printed beside it.

The section has no constant operand, and `ptxas` takes none (the cases `subh-constant` and
the like of `scripts/probes/instructions.sh`).

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does,
for each element of each type, in every form (`pairs`, 274 pairs for each format): the pairs
of the probe of `add` with the second element negated, so that each edge of a sum there is
the same edge of a difference here:

* ties at 1 and just beside them, in both signs, the even neighbour below and above, a tie
  between 1 and the number below it, ties in the highest binade but one and at `2^p - 1`;
* differences that are exact, that cancel to zero, that overflow (at the tie above the
  largest number and just below it), that are subnormal;
* the boundary of `.ftz`: the largest subnormal number and the smallest normal one, as
  operands and as differences, in both signs;
* subnormal operands, with `.ftz` and without;
* infinities, of one sign and of opposite signs;
* quiet and signalling NaNs of either sign with payloads, as the first operand, the second,
  and both;
* `.sat` at 0, 1, below 0, above 1, for `-0`, for a NaN, for infinities, and with `.ftz` on
  a subnormal difference;
* pairs of pseudo-random bits from a fixed seed, and pairs of nearly equal numbers of the
  same sign;

and besides the four pairs of zeros, both infinities minus themselves and minus each other,
and `x - x` of two numbers; for the packed types a grid of the kinds of result (a NaN from a
NaN operand, quiet or signalling, of either sign; a NaN from an infinity minus itself; an
exact difference, a rounded one, an overflow, a subnormal one, a zero, one above 1) in
element 0 against each kind in element 1, so that a NaN in one element meets each kind of
result in the other.

For each of the 20 forms (every combination of modifiers):

* registers of each type the section allows (`.f16` and `.b16` for `.f16`; `.b32` for
  `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`) as each source and as the
  destination, and for `.f16x2` an `.f16x2` register, which `ptxas` takes and the section
  does not (`strict`: recorded, not defined);
* components of vector registers as the sources (`.v2` and `.v4` of each element type
  `ptxas` takes: `.f16` and `.b16` for `.f16`; `.b16` for `.bf16`; `.b32`, and `.f16x2`
  (`strict`), for `.f16x2`; `.b32` for `.bf16x2`);
* a guard that holds and one that does not, on a register destination;
* a component of a vector register as destination: the first and the second of a `.v2`,
  the third and the fourth of a `.v4`, without a guard, with a guard that holds and with
  one that does not (`docs/deviations.md`, D1), and for the eight forms with `.sat`, with
  no guard, on ten pairs where it clamps or not, to the first and second component of a
  `.v2` and the fourth of a `.v4` (D2);
* the destination as the first source and as the second, and one register as both sources
  (`x - x` of a number, of `-0`, of both infinities, of a NaN, of a subnormal number).

A register operand is loaded from memory (`ld.global.b16`, `.b32`), and a component through
a scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not
know its value.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes
it, so that the form can then be defined.

  sub-half.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  sub-half.py --record   print what the device gives beside what the section says
  sub-half.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

# The binary formats of an element: (exponent bits, fraction bits).
FMT = {"f16": (5, 10), "bf16": (8, 7)}
ROUNDINGS = [None, "rn"]
TYPES = ["f16", "f16x2", "bf16", "bf16x2"]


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


F16, BF16 = F("f16"), F("bf16")


def elem(t):
    """The format of an element of the type."""
    return F16 if t in ("f16", "f16x2") else BF16


def packed(t):
    return t.endswith("x2")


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


def floor_log2(a):
    """The largest `e` with `2^e <= a`, for a positive Fraction."""
    e = a.numerator.bit_length() - a.denominator.bit_length()
    while Fraction(2) ** e > a:
        e -= 1
    while Fraction(2) ** (e + 1) <= a:
        e += 1
    return e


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


def round_rn(f, x):
    """The exact number `x` (not zero) rounded once to nearest, a tie to even: the value
    ('num', q), ('zero', neg) or ('inf', neg)."""
    neg, a = x < 0, abs(x)
    e = max(floor_log2(a), f.emin)
    q = Fraction(2) ** (e - f.m)            # the distance between neighbours here
    n = a / q
    lo = n.numerator // n.denominator       # the neighbour toward zero, in units of q
    rem = n - lo
    k = lo + 1 if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and lo % 2 == 1) else lo
    r = k * q
    if r > f.maxf:
        return ("inf", neg)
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


def neg(v):
    """The value with the other sign; a NaN stays a NaN."""
    if v[0] in ("zero", "inf"):
        return (v[0], not v[1])
    if v[0] == "num":
        return ("num", -v[1])
    return v


def sub_values(f, ftz, sat, a, b):
    """What the section gives for two decoded elements: a decoded value, or ('nan',).
    `a - b` is `a + (-b)` (IEEE 754, 5.4.1), so the rules of the sum below hold with the
    second value negated: `x - x` is `+0`, `(-0) - (+0)` is `-0`, `(+0) - (-0)` and
    `(-0) - (-0)` are `+0`, an infinity minus an infinity of the same sign is a NaN."""
    if ftz:
        a, b = flush(f, a), flush(f, b)
    b = neg(b)
    if a[0] == "nan" or b[0] == "nan":
        r = ("nan",)
    elif a[0] == "inf" and b[0] == "inf":
        r = a if a[1] == b[1] else ("nan",)
    elif a[0] == "inf":
        r = a
    elif b[0] == "inf":
        r = b
    elif a[0] == "zero" and b[0] == "zero":
        r = a if a[1] == b[1] else ("zero", False)
    else:
        x = (a[1] if a[0] == "num" else 0) + (b[1] if b[0] == "num" else 0)
        r = ("zero", False) if x == 0 else round_rn(f, x)
    if ftz:
        r = flush(f, r)
    if sat:
        if r[0] == "nan" or r[0] == "zero" or is_neg(r):
            r = ("zero", False)
        elif r[0] == "inf" or r[1] > 1:
            r = ("num", Fraction(1))
    return r


def sub_bits(f, ftz, sat, a, b):
    """The bits the section gives for the bits of two elements, or None for a NaN."""
    r = sub_values(f, ftz, sat, decode(f, a), decode(f, b))
    return None if r[0] == "nan" else encode(f, r)


def is_nan(f, bits):
    return decode(f, bits)[0] == "nan"


# --- The cases ------------------------------------------------------------------------------

def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2", vt=None): return ("creg", v, comp, vec, vt)


def default_reg(t):
    return {"f16": "f16", "f16x2": "b32", "bf16": "b16", "bf16x2": "b32"}[t]


def width(t):
    return 32 if packed(t) else 16


def case(t, rnd, ftz, sat, a, b, dst="reg", guard=None, regs=None, dvt=None):
    """One instruction: `sub{.rnd}{.ftz}{.sat}.t dst, a, b`. `dst` is a register (`reg`), a
    component of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of
    a `.v4`), whose element type is `dvt` (the register type of the destination if None), or
    the register of `a` or `b` (`same_a`, `same_b`). `a` and `b` are registers or components
    (`cr`), or `b` is `"a"`: the register of `a`. `guard` is None, True or False. `regs` are
    the types of the registers of `dst`, `a` and `b`."""
    rt = default_reg(t)
    return {"t": t, "rnd": rnd, "ftz": ftz, "sat": sat, "a": a, "b": b, "dst": dst,
            "guard": guard, "regs": regs or (rt, rt, rt), "dvt": dvt}


def mods(k):
    return ".".join(x for x in [k["rnd"], "ftz" if k["ftz"] else None, "sat" if k["sat"] else None,
                                k["t"]] if x)


def name(k):
    w = width(k["t"])

    def op(o):
        if o == "a":
            return "itself"
        if o[0] == "reg":
            return f"{o[1]:#0{w // 4 + 2}x}"
        _, v, comp, vec, vt = o
        return f"{v:#0{w // 4 + 2}x} in .{comp} of a .{vec} .{vt or default_reg(k['t'])}"

    where = {"reg": "", "same_a": " to a", "same_b": " to b"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'} .{k['dvt'] or k['regs'][0]}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    rt = default_reg(k["t"])
    types = "" if k["regs"] == (rt, rt, rt) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"sub.{mods(k)} {op(k['a'])} - {op(k['b'])}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other components of the
# vector register.
BEFORE = {16: 0x0B0A, 32: 0x0D0C0B0A}
OTHER = {16: 0x1111, 32: 0x11111111}


def bits_of(o):
    return o[1]


def before(k):
    if k["dst"] == "same_a":
        return bits_of(k["a"])
    if k["dst"] == "same_b":
        return bits_of(k["a"] if k["b"] == "a" else k["b"])
    return BEFORE[width(k["t"])]


def spec_of(t, ftz, sat, a, b):
    """The result the section gives for the bits of two operands: for a scalar type the bits
    or None for a NaN; for a packed type a list of two, each the bits or None."""
    f = elem(t)
    if packed(t):
        return [sub_bits(f, ftz, sat, (a >> (16 * i)) & 0xffff, (b >> (16 * i)) & 0xffff)
                for i in range(2)]
    return sub_bits(f, ftz, sat, a, b)


def spec(k):
    if k["guard"] is False:
        return before(k)
    a = bits_of(k["a"])
    b = bits_of(k["a"] if k["b"] == "a" else k["b"])
    return spec_of(k["t"], k["ftz"], k["sat"], a, b)


def agrees(k, want, got):
    """The device's bits are what the section gives: equal, and for a NaN some NaN, element
    by element."""
    f = elem(k["t"])
    if isinstance(want, list):
        return all((got >> (16 * i)) & 0xffff == w if w is not None
                   else is_nan(f, (got >> (16 * i)) & 0xffff) for i, w in enumerate(want))
    if want is None:
        return is_nan(f, got)
    return got == want


def show(want):
    if isinstance(want, list):
        return "(" + ", ".join("a NaN" if w is None else f"{w:#06x}" for w in want) + ")"
    return "a NaN" if want is None else f"{want:#x}"


def sums(f):
    """The pairs of elements of the probe of half-precision `add` (`add-half.py`), whose
    sums are at the edges: ties, exact sums, cancellation, overflow, subnormal sums, the
    boundary of `.ftz`, infinities, `.sat`, zeros, NaNs, random bits. `pairs` turns them
    into differences with the same values."""
    n = lambda x: num(f, x)
    neg = lambda x: x ^ f.sign
    two = Fraction(2)
    half = two ** -f.p                     # half the distance between 1 and the next number
    ulp = two ** -f.m
    hi = two ** (f.emax - 1)               # the highest binade but one
    inf = lambda s: f.inf | (f.sign if s < 0 else 0)
    out = []
    for s in (1, -1):
        out += [
            # Ties: between 1 and the next number, the even one below; between the next and
            # the one after, the even one above; just above and just below the tie.
            (n(s), n(s * half)), (n(s * (1 + ulp)), n(s * half)),
            (n(s), n(s * half * Fraction(9, 8))), (n(s), n(s * half * Fraction(7, 8))),
            (n(s * (1 + ulp)), n(s * half * Fraction(7, 8))),
            # A tie between 1 and the number below it, from a sum of opposite signs.
            (n(s), n(-s * half / 2)), (n(s), n(-s * half / 2 * Fraction(5, 4))),
            # Ties in the highest binade but one, and at `2^p - 1`.
            (n(s * hi), n(s * hi * half)), (n(s * hi * (1 + ulp)), n(s * hi * half)),
            (n(s * (2 ** f.p - 1)), n(s * Fraction(1, 2))), (n(s * (2 ** f.p - 1)), n(s * Fraction(3, 2))),
            # Exact sums.
            (n(s), n(s * 2)), (n(s * Fraction(1, 2)), n(s * Fraction(1, 4))), (n(s * 3), n(-s)),
            (n(s * Fraction(3, 2)), n(s * Fraction(5, 2))), (n(s * f.maxf / 2), n(s * f.maxf / 2)),
            # Cancellation to zero.
            (n(s), n(-s)), (n(s * f.maxf), n(-s * f.maxf)), (n(s * f.minnorm), n(-s * f.minnorm)),
            (n(s * f.minsub), n(-s * f.minsub)), (n(s * Fraction(7, 2)), n(-s * Fraction(7, 2))),
            # Overflow: the largest number twice; at the tie above it; just below the tie;
            # one more.
            (n(s * f.maxf), n(s * f.maxf)), (n(s * f.maxf), n(s * two ** (f.emax - f.p))),
            (n(s * f.maxf), n(s * two ** (f.emax - f.p) * Fraction(7, 8))), (n(s * f.maxf), n(s)),
            (n(s * f.maxf), n(s * two ** (f.emax - f.p) * Fraction(9, 8))),
            # Subnormal sums and operands, and the boundary of `.ftz`: the largest subnormal
            # number as a sum of a normal and a subnormal number, of two normal ones, and of
            # two subnormal ones; the smallest normal number as a sum of two subnormal ones
            # and of a normal and a subnormal one.
            (n(s * f.minsub), n(s * f.minsub)), (n(s * f.minnorm), n(-s * f.minsub)),
            (n(s * (f.minnorm - f.minsub)), n(s * f.minsub)),
            (n(s * (f.minnorm - f.minsub)), n(s * (f.minnorm - f.minsub))),
            (n(s * f.minnorm), n(-s * f.minnorm / 2)), (n(s * 2 * f.minnorm), n(-s * Fraction(3, 2) * f.minnorm)),
            (n(s * 2 * f.minnorm), n(-s * (f.minnorm + f.minsub))),
            (n(s * (f.minnorm - f.minsub)), n(0)), (n(s * f.minnorm), n(0)),
            (n(s * (f.minnorm + f.minsub)), n(-s * f.minsub)),
            (n(s * f.minnorm / 2), n(s * f.minnorm / 2)),
            (n(s * f.minsub), n(s)), (n(-s * f.minsub), n(s)), (n(s * 3 * f.minsub), n(s * f.maxf)),
            (n(s * f.minnorm / 2), n(0)), (n(s * f.minsub), n(0)), (n(s * f.minsub), neg(n(0))),
            # Infinities.
            (inf(s), n(1)), (inf(s), n(-f.maxf)), (inf(s), inf(s)), (inf(s), inf(-s)),
            (inf(s), n(s * f.minsub)), (inf(s), n(0)), (n(s * 5), inf(-s)),
            # For `.sat`: 1 exactly, above 1, below 0, between, at 1 by a tie.
            (n(s * Fraction(1, 2)), n(s * Fraction(1, 2))), (n(s * Fraction(3, 4)), n(s * Fraction(3, 4))),
            (n(s * Fraction(-1, 2)), n(s * Fraction(1, 4))), (n(s * Fraction(1, 4)), n(s * Fraction(1, 8))),
            (n(s * (1 - ulp / 2)), n(s * half / 2)),
        ]
    # Zeros.
    z, mz = n(0), neg(n(0))
    out += [(z, z), (z, mz), (mz, z), (mz, mz), (z, n(1)), (mz, n(-1)), (mz, n(f.minsub))]
    # NaNs: quiet and signalling, of either sign, with payloads.
    q = f.inf | (1 << (f.m - 1))
    low = (1 << (f.m - 1)) - 1
    nans = [q, q | f.sign, q | (0x2a5 & low), q | f.sign | (0x15 & low), f.inf | 1,
            f.inf | f.sign | (0x345 & low), f.inf | (1 << (f.m - 2)), (f.inf | (1 << f.m) - 1) | f.sign]
    for x in nans:
        out += [(x, n(1)), (n(-2), x), (x, f.inf), (f.inf | f.sign, x), (x, z), (x, n(Fraction(1, 2)))]
    for x, y in zip(nans, nans[1:] + nans[:1]):
        out.append((x, y))
    # Pairs of pseudo-random bits, and of nearly equal numbers of opposite sign.
    rng = random.Random(9741 + f.e)
    for _ in range(60):
        out.append((rng.getrandbits(f.w), rng.getrandbits(f.w)))
    for _ in range(40):
        x = rng.getrandbits(f.w - 1)
        if (x >> f.m) == (1 << f.e) - 1:
            x ^= 1 << (f.w - 2)
        y = (x + rng.choice([1, 2, 3, rng.getrandbits(4), rng.getrandbits(f.m // 2)])) & (f.sign - 1)
        if (y >> f.m) == (1 << f.e) - 1:
            y = x
        out.append((x, y ^ f.sign))
    return list(dict.fromkeys(out))


def pairs(f):
    """The pairs of elements every form of a type is run with, as bits: those of `sums`
    with the second element negated, so that `a - b` has the value `a + b` had there, at
    each edge; and for the zeros and the NaNs also as they are."""
    out = [(a, b ^ f.sign) for a, b in sums(f)]
    z, mz = 0, f.sign
    out += [(z, z), (z, mz), (mz, z), (mz, mz), (f.inf, f.inf), (f.inf | f.sign, f.inf | f.sign),
            (f.inf, f.inf | f.sign), (num(f, 1), num(f, 1)), (num(f, -3), num(f, -3))]
    return list(dict.fromkeys(out))


def kinds(f):
    """One pair of elements for each kind of result, for the grid of the packed types: a NaN
    from a quiet NaN, from a signalling one, from a negative one, from infinities of the same
    sign; an exact difference, a rounded one, an overflow, a subnormal difference, a zero, a
    difference above 1."""
    n = lambda x: num(f, x)
    q = f.inf | (1 << (f.m - 1))
    return [(q, n(1)), (n(3), f.inf | 1), (q | f.sign | 1, q | 2), (f.inf, f.inf),
            (n(1), n(-2)), (n(1), n(-Fraction(2) ** -f.p * 3)), (n(f.maxf), n(-f.maxf)),
            (n(f.minnorm), n(f.minsub)), (n(Fraction(-7, 2)), n(Fraction(-7, 2))),
            (n(Fraction(3, 4)), n(-Fraction(3, 4)))]


def forms():
    """The 20 forms of the section: (type, rounding modifier, ftz, sat)."""
    out = []
    for t in TYPES:
        for rnd in ROUNDINGS:
            if t.startswith("bf16"):
                out.append((t, rnd, False, False))
                continue
            for ftz in (False, True):
                for sat in (False, True):
                    out.append((t, rnd, ftz, sat))
    return out


CASES = []
P = {"f16": pairs(F16), "bf16": pairs(BF16)}
for t, rnd, ftz, sat in forms():
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    f = elem(t)
    ps = P[f.name]
    if packed(t):
        # Element 0 has the pairs in order and element 1 the same pairs from the middle on,
        # so that each element sees every pair and a NaN of one element meets a number in
        # the other; then the grid of the kinds of result.
        h = len(ps) // 2
        for i, (a0, b0) in enumerate(ps):
            a1, b1 = ps[(i + h) % len(ps)]
            CASES.append(case(a=r(a0 | (a1 << 16)), b=r(b0 | (b1 << 16)), **K))
        for a0, b0 in kinds(f):
            for a1, b1 in kinds(f):
                CASES.append(case(a=r(a0 | (a1 << 16)), b=r(b0 | (b1 << 16)), **K))
    else:
        for a, b in ps:
            CASES.append(case(a=r(a), b=r(b), **K))

# Operands and destinations, for every form of each type (every combination of modifiers).
VECS = {"f16": ["f16", "b16"], "f16x2": ["b32", "f16x2"], "bf16": ["b16"], "bf16x2": ["b32"]}
REGS = {"f16": ["f16", "b16"], "f16x2": ["b32", "f16x2"], "bf16": ["b16"], "bf16x2": ["b32"]}
for t, rnd, ftz, sat in forms():
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    f = elem(t)
    if packed(t):
        x = num(f, Fraction(3, 2)) | (num(f, Fraction(1, 4)) << 16)
        y = num(f, Fraction(-5, 2)) | (num(f, 1) << 16)
    else:
        x, y = num(f, Fraction(3, 2)), num(f, Fraction(-5, 2))
    # Registers of each type the section allows.
    rt, others = REGS[t][0], REGS[t][1:]
    for o in others:
        for regs in [(o, rt, rt), (rt, o, rt), (rt, rt, o), (o, o, o)]:
            CASES.append(case(a=r(x), b=r(y), regs=regs, **K))
    # Components as sources.
    for vt in VECS[t]:
        CASES += [case(a=cr(x, "x", "v2", vt), b=cr(y, "y", "v2", vt), **K),
                  case(a=cr(x, "y", "v2", vt), b=r(y), **K), case(a=r(x), b=cr(y, "x", "v2", vt), **K),
                  case(a=cr(x, "z", "v4", vt), b=cr(y, "w", "v4", vt), **K)]
    # Guards on a register destination, the destination as a source, one register twice.
    CASES += [case(a=r(x), b=r(y), guard=True, **K), case(a=r(x), b=r(y), guard=False, **K),
              case(a=r(x), b=r(y), dst="same_a", **K), case(a=r(x), b=r(y), dst="same_b", **K),
              case(a=r(x), b=r(y), dst="same_a", guard=True, **K),
              case(a=r(x), b=r(y), dst="same_a", guard=False, **K),
              case(a=r(x), b="a", **K)]
    # One register as both sources, `x - x`: `+0` for a number and for `-0`, a NaN for an
    # infinity and for a NaN, `+0` with `.ftz` for a subnormal number.
    for v in [num(f, -3), f.sign, f.inf, f.inf | f.sign, f.inf | (1 << (f.m - 1)), 1 | f.sign]:
        CASES.append(case(a=r(v | (v << 16) if packed(t) else v), b="a", **K))
    # A component of a vector register as destination, with and without a guard.
    for vt in VECS[t]:
        for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
            CASES += [case(a=r(x), b=r(y), dst=d, dvt=vt, **K),
                      case(a=r(x), b=r(y), dst=d, guard=True, dvt=vt, **K),
                      case(a=r(x), b=r(y), dst=d, guard=False, dvt=vt, **K)]
    if packed(t):
        # A NaN in one element and a number in the other, to a component.
        nan = f.inf | (1 << (f.m - 1))
        CASES.append(case(a=r(nan | (num(f, 1) << 16)), b=r(num(f, -1) | (num(f, -1) << 16)),
                          dst="comp:y", **K))
    if sat:
        # Where `.sat` clamps, to a component: above 1, at 1, below 0, -0, a NaN, an
        # infinity; and within the range.
        nan, inf = f.inf | (1 << (f.m - 1)), f.inf
        vals = [(num(f, Fraction(3, 4)), num(f, -Fraction(3, 4))), (num(f, Fraction(-1, 2)), num(f, Fraction(-1, 4))),
                (f.sign, 0), (inf, inf), (nan, num(f, 1)), (inf | f.sign, num(f, 1)),
                (num(f, f.maxf), num(f, -f.maxf)), (num(f, Fraction(1, 4)), num(f, -Fraction(1, 8))),
                (3, 4 | f.sign), (num(f, Fraction(1, 2)), num(f, -Fraction(1, 2)))]
        if packed(t):
            vals = [(a | (b2 << 16), b | (a2 << 16)) for (a, b), (a2, b2) in zip(vals, vals[3:] + vals[:3])]
        for a, b in vals:
            for vt in VECS[t]:
                for d in ["comp:x", "comp:y", "comp4:w"]:
                    CASES.append(case(a=r(a), b=r(b), dst=d, dvt=vt, **K))
# The examples of the section: `sub.f16 d0, a0, b0;`, `sub.rn.f16`, `sub.bf16`, `sub.rn.bf16`,
# `sub.f16x2 p3, p1, p2;` and `sub.bf16x2 p6, p4, p5;` on the operands of `1 - 2`.
for t, rnd in [("f16", None), ("f16", "rn"), ("bf16", None), ("bf16", "rn"), ("f16x2", None), ("bf16x2", None)]:
    f = elem(t)
    a, b = num(f, 1), num(f, 2)
    if packed(t):
        a, b = a | (num(f, Fraction(1, 2)) << 16), b | (num(f, Fraction(1, 4)) << 16)
    CASES.append(case(t, rnd, False, False, r(a), r(b)))

# A case is there once: the lists above meet.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def strict(k):
    """A case `ptxas` takes and the section does not have: an `.f16x2` register, or a
    component of a `.v2` or `.v4 .f16x2` one, as an operand of `sub.f16x2`, whose operands
    "have `.b32` type" (9.7.4.2). The model does not define it (`STRICTER`); what the device
    gives is compared with the section's sum all the same, and recorded."""
    vts = [o[4] for o in (k["a"], k["b"]) if o != "a" and o[0] == "creg"]
    return "f16x2" in k["regs"] or "f16x2" in vts or (k["dst"].startswith("comp") and k["dvt"] == "f16x2")


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. Observed on 2026-12-09 with CUDA 13.2, with `ptxas -O0`
    and with `-O3`, for every case of the kind:

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`OTHER`), for the
      four types, every vector type and every form tried. The first component keeps its
      value;
    * D2: `sub.sat.f16` and `sub.sat.f16x2` (with `.rn`, `.ftz`, both or neither) with a component
      of a vector register as destination and no guard do not clamp: the result is that of
      the same form without `.sat`, `.ftz` applied, in each element, for the first, the
      second, the third and the fourth component, above 1, below 0, `-0`, an infinity and a
      NaN (`0x7fff`, the device's NaN), as for `add.sat.f16`. Within the range the result is
      the same either way. Under a guard that holds the result is clamped."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    w = width(k["t"])
    if k["guard"] is False and comp in ("y", "z", "w"):
        return OTHER[w], "D1"
    if k["sat"] and comp and k["guard"] is None:
        plain = spec(dict(k, sat=False))
        if isinstance(plain, list):
            return sum((0x7fff if e is None else e) << (16 * i) for i, e in enumerate(plain)), "D2"
        return (0x7fff if plain is None else plain), "D2"
    return None


# --- The device ------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a
    component the three other components of its vector register (a `.v2` has one)."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vts = sorted({o[4] or default_reg(k["t"]) for k in cases for o in (k["a"], k["b"])
                  if o != "a" and o[0] == "creg"} |
                 {k["dvt"] or k["regs"][0] for k in cases if k["dst"].startswith("comp")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
    for t in vts:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t};")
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
        reg = f"%{which}_{rt}"
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, vec, vt = o
            vt = vt or default_reg(k["t"])
            v = f"%{'v' if vec == 'v2' else 'w'}{which}_{vt}"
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
            vt = k["dvt"] or rd
            vec = f"%v_{vt}" if kind == "comp" else f"%w_{vt}"
            comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
            others = [f"{vec}.{c}" for c in comps if c != comp]
            for o in others:
                body.append(f" mov.b{w} {o}, {OTHER[w]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}sub.{mods(k)} {dst}, {a}, {b};")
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


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    nans = {}
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        nan_note = "   (STRICTER: an .f16x2 register, not defined)" if strict(k) else ""
        if want is None or (isinstance(want, list) and None in want):
            nan_note += f"   (the device's NaN: {d:#x})"
            for i, w in enumerate(want if isinstance(want, list) else [want]):
                if w is None and k["guard"] is not False:
                    e = (d >> (16 * i)) & 0xffff
                    nans[(elem(k["t"]).name, e)] = nans.get((elem(k["t"]).name, e), 0) + 1
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(k, want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(want)}: {entry})" +
                      ("   (STRICTER: an .f16x2 register, not defined)" if strict(k) else ""))
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{nan_note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    print(f"ok    {len(seen)} cases; the NaNs of the device, by format and bits: " +
          ", ".join(f"{fmt} {b:#06x} {c} times" for (fmt, b), c in sorted(nans.items())))
    return fail


if __name__ == "__main__":
    sys.exit(main())
