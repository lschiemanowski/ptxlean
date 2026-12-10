#!/usr/bin/env python3
"""Half-precision `fma` on the device (PTX ISA 9.7.4.4).

```
fma.rnd{.ftz}{.sat}.f16     d, a, b, c;
fma.rnd{.ftz}{.sat}.f16x2   d, a, b, c;
fma.rnd{.ftz}.relu.f16      d, a, b, c;
fma.rnd{.ftz}.relu.f16x2    d, a, b, c;
fma.rnd{.relu}.bf16         d, a, b, c;
fma.rnd{.relu}.bf16x2       d, a, b, c;
fma.rnd.oob.{relu}.type     d, a, b, c;

.rnd = { .rn };
```

"Performs a fused multiply-add with no loss of precision in the intermediate product and
addition." This runs each of the 16 forms the model defines (the four types; `.ftz`, `.sat`
and `.relu` where the syntax has them; `.rn` always) on the local GPU, the module assembled
by `ptxas -O0`, which is the toolchain the model is of, and compares every result with what
the section says. The eight forms with `.oob` are refused by the model (the spec gives no
encoding of the OOB-NaN); what the device does with them is recorded (`OOB_CASES`).

**The reference** is that of `scripts/probes/fma.py`, which this file imports
(`fma_values`): exact, in `Fraction`s, written from the text of the spec and not from the
model. The exact `a * b + c` is rounded once to nearest, a tie to even, in binary16 for
`.f16` and `.f16x2` and in the format of 8 exponent and 7 fraction bits for `.bf16` and
`.bf16x2` (`F`, the formats of `add-half.py`); a zero result is `+0` unless the product and
`c` are zeros of one sign; zero times infinity is a NaN whatever `c` is; with `.ftz` the
inputs are flushed and a result is flushed that is below the smallest normal number after
rounding with an unbounded exponent; with `.sat` the result is clamped to `[0, 1]`, a NaN
to `+0`. `.relu` (`relu`): "clamps the result to 0 if negative. NaN result is converted to
canonical NaN": a negative number, `-Inf` and `-0` give `+0`; a NaN stays some NaN (the spec
gives no encoding of a half-precision canonical NaN). A NaN result is any NaN of the format,
element by element; what the device gives is counted beside it.

**The triples** (`triples`), the same for every form of a format, scaled from those of
`fma.py` to the half formats: results that a product rounded first would not give; ties of
the exact result made by the product alone and moved by `c`, and just beside them, in both
signs; ties in a high binade and at the largest number; exact results; cancellation to zero
and the sign of the zero; zero products with zeros of either sign as `c`; products below the
smallest subnormal number; overflow; subnormal results and the boundary of `.ftz` (the tie
between the largest subnormal number and the smallest normal one) and beside it; subnormal
operands in each position; infinities of one sign and of opposite signs (`Inf - Inf`); zero
times infinity with a NaN, a number, an infinity and a zero as `c`; quiet and signalling NaNs
of either sign with payloads in each position and in several; `.sat` and `.relu` at their
edges (1, above 1, below 0, `-0`, a tiny negative result); triples of pseudo-random bits
from a fixed seed, and products of pseudo-random numbers nearly cancelled by `c`. The
probe prints how many triples each format has and how many cases are run.

For the packed types element 0 has the triples in order and element 1 the same triples
from the middle on, so that each element sees every triple; then a grid of ten kinds of
result in element 0 against each of the ten in element 1 (a NaN from a quiet NaN, from a
signalling one, from a negative one, from `Inf - Inf`, from zero times infinity; an exact
result, a rounded one, an overflow, a subnormal one, a negative one), which shows that an
element does not depend on the other.

For one form of each type with each set of its modifiers:

* registers of each type the section allows as each operand (`.f16` and `.b16` for `.f16`;
  `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), and for `.f16x2` an
  `.f16x2` register, which `ptxas` takes and the section does not (`strict`: recorded, not
  defined);
* components of `.v2` and `.v4` registers as sources;
* a guard that holds and one that does not, on a register destination; the destination as
  each source; one register as all three sources;
* a component of a vector register as destination (`.x` and `.y` of a `.v2`, `.z` and `.w`
  of a `.v4`), without a guard, with a guard that holds and with one that does not
  (`docs/deviations.md`, D1); with `.sat` and with `.relu` on results where they clamp
  (D2 was found for `add.sat.f16`; `.relu` has no such fault).

A register operand is loaded from memory (`ld.global.b16`, `.b32`), and a component through
a scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not
know its value. `ptxas` takes no constant as an operand of a half-precision `fma`
(`scripts/probes/instructions.sh`, `fmah-constant-*`).

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those cases. Such a case
is `ok` as long as the device gives what was recorded, and fails when a later toolkit
changes it.

  fma-half.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  fma-half.py --record   print what the device gives beside what the section says
  fma-half.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

# The exact reference of single-precision `fma` (9.7.3.6), which takes the format as an
# argument: `fma_values`, `decode`, `encode`, `num`, `round_to`, `is_neg`, `is_nan`.
_spec = importlib.util.spec_from_file_location("fma_probe", os.path.join(HERE, "fma.py"))
fp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fp)
decode, encode, num, round_to, is_neg = fp.decode, fp.encode, fp.num, fp.round_to, fp.is_neg

TYPES = ["f16", "f16x2", "bf16", "bf16x2"]


class F:
    """A binary format of an element: (exponent bits, fraction bits)."""
    def __init__(self, name, e, m):
        self.name, self.e, self.m = name, e, m
        self.w = 1 + e + m
        self.bias = 2 ** (e - 1) - 1
        self.emin = 1 - self.bias
        self.emax = self.bias
        self.p = m + 1
        self.sign = 1 << (self.w - 1)
        self.inf = ((1 << e) - 1) << m
        self.maxf = Fraction(2 ** self.p - 1) * Fraction(2) ** (self.emax - m)
        self.minnorm = Fraction(2) ** self.emin
        self.minsub = Fraction(2) ** (self.emin - m)


F16, BF16 = F("f16", 5, 10), F("bf16", 8, 7)


def elem(t):
    return F16 if t in ("f16", "f16x2") else BF16


def packed(t):
    return t.endswith("x2")


def width(t):
    return 32 if packed(t) else 16


def is_nan(f, bits):
    return decode(f, bits)[0] == "nan"


# --- The reference --------------------------------------------------------------------------

def relu(r):
    """`.relu`: a negative number, `-Inf` and `-0` are `+0`; a NaN stays a NaN."""
    if r[0] == "nan":
        return r
    if r[0] == "zero" or is_neg(r):
        return ("zero", False)
    return r


def elem_bits(f, ftz, sat, rl, a, b, c):
    """The bits the section gives for the bits of three elements, or None for a NaN."""
    r = fp.fma_values(f, "rn", ftz, sat, decode(f, a), decode(f, b), decode(f, c))
    if rl:
        r = relu(r)
    return None if r[0] == "nan" else encode(f, r)


def spec_of(t, ftz, sat, rl, a, b, c):
    """For a scalar type the bits or None for a NaN; for a packed type a list of two."""
    f = elem(t)
    if packed(t):
        return [elem_bits(f, ftz, sat, rl, (a >> (16 * i)) & 0xffff, (b >> (16 * i)) & 0xffff,
                          (c >> (16 * i)) & 0xffff) for i in range(2)]
    return elem_bits(f, ftz, sat, rl, a, b, c)


# --- The cases ------------------------------------------------------------------------------

def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2", vt=None): return ("creg", v, comp, vec, vt)


def default_reg(t):
    return {"f16": "f16", "f16x2": "b32", "bf16": "b16", "bf16x2": "b32"}[t]


def case(t, ftz, sat, relu, a, b, c, dst="reg", guard=None, regs=None, dvt=None, oob=False):
    """One instruction: `fma.rn{.oob}{.ftz}{.sat|.relu}.t dst, a, b, c`. `dst` is a register
    (`reg`), a component of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`,
    `comp4:w` of a `.v4`) of element type `dvt`, or the register of a source (`same_a`,
    `same_b`, `same_c`). A source is a register or a component (`cr`), or `b` and `c` are
    `"a"`: the register of `a`. `guard` is None, True or False. `regs` are the types of the
    registers of `dst`, `a`, `b` and `c`."""
    rt = default_reg(t)
    return {"t": t, "ftz": ftz, "sat": sat, "relu": relu, "oob": oob, "a": a, "b": b, "c": c,
            "dst": dst, "guard": guard, "regs": regs or (rt,) * 4, "dvt": dvt}


def mods(k):
    return ".".join(x for x in ["rn", "oob" if k["oob"] else None, "ftz" if k["ftz"] else None,
                                "sat" if k["sat"] else None, "relu" if k["relu"] else None, k["t"]] if x)


def src(k, x):
    o = k[x]
    return k["a"] if o == "a" else o


def name(k):
    w = width(k["t"])

    def op(x):
        o = k[x]
        if o == "a":
            return "the register of a"
        if o[0] == "reg":
            return f"{o[1]:#0{w // 4 + 2}x}"
        _, v, comp, vec, vt = o
        return f"{v:#0{w // 4 + 2}x} in .{comp} of a .{vec} .{vt or default_reg(k['t'])}"

    where = {"reg": "", "same_a": " to a", "same_b": " to b", "same_c": " to c"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'} .{k['dvt'] or k['regs'][0]}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    rt = default_reg(k["t"])
    types = "" if k["regs"] == (rt,) * 4 else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"fma.{mods(k)} {op('a')} * {op('b')} + {op('c')}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other components of the
# vector register.
BEFORE = {16: 0x0B0A, 32: 0x0D0C0B0A}
OTHER = {16: 0x1111, 32: 0x11111111}


def before(k):
    if k["dst"].startswith("same_"):
        return src(k, k["dst"][5:])[1]
    return BEFORE[width(k["t"])]


def spec(k):
    if k["guard"] is False:
        return before(k)
    a, b, c = (src(k, x)[1] for x in "abc")
    return spec_of(k["t"], k["ftz"], k["sat"], k["relu"], a, b, c)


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


def triples(f):
    """The triples of elements every form of a format is run with, as bits."""
    n = lambda x: num(f, x)
    two = Fraction(2)
    ulp = two ** -f.m                      # the distance between 1 and the next number
    h = f.p // 2
    tie_a, tie_b = 1 + two ** -h, 1 + two ** -(f.p - h)   # a product with a tie: 1 + .. + 2^-p
    big = two ** (f.emax - f.p)            # half the distance between the largest numbers
    hb = f.emax - 3                        # a high binade: 3 * 2^hb is below the largest number
    inf = lambda s: f.inf | (f.sign if s < 0 else 0)
    z, mz = 0, f.sign
    rng = random.Random(9744 + f.w + f.e)
    out = []
    for s in (1, -1):
        out += [
            # The fused result differs from the product rounded first.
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
            (n(s * tie_a), n(tie_b), n(s * f.minsub)), (n(s * tie_a), n(tie_b), n(-s * f.minsub)),
            (n(s * tie_a), n(-tie_b), n(s * 4)),
            # A tie made by c of the other sign, which takes half a unit away.
            (n(s * Fraction(1, 2)), n(1 + ulp), n(-s * two ** -(f.p + 1))),
            # Ties in a high binade, and at the largest number.
            (n(s * 3), n(two ** (hb - 2)), n(s * two ** (hb - 1 - f.p))),
            (n(s * f.maxf), n(1), n(s * big)), (n(s * f.maxf), n(1), n(s * big * Fraction(3, 4))),
            (n(s * f.maxf), n(1), n(s * (big + big / 4))),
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
            # Overflow.
            (n(s * f.maxf), n(2), z), (n(s * f.maxf), n(f.maxf), n(-s * f.maxf)), (n(s * f.maxf), n(1), n(s * f.maxf)),
            # Subnormal results: exact, at a tie, and at the boundary of `.ftz`: the tie
            # between the largest subnormal number and the smallest normal one,
            # `(1 - 2^-p) * 2^emin`; and beside it.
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
    # For `.sat` and `.relu`: 1 exactly, above 1, below 0, between, -0, at 1 by a tie, a tiny
    # negative result, a negative subnormal one.
    out += [(n(Fraction(1, 2)), n(1), n(Fraction(1, 2))), (n(Fraction(3, 4)), n(1), n(Fraction(3, 4))),
            (n(-Fraction(1, 2)), n(1), n(Fraction(1, 4))), (n(Fraction(1, 4)), n(1), n(Fraction(1, 8))),
            (mz, n(1), mz), (n(1 - two ** -f.p), n(1), n(two ** -(f.p + 1))),
            (n(Fraction(1, 2)), n(2), n(-two ** -(f.p + 2))), (n(f.minsub), n(1), z),
            (n(-f.minsub), n(1), z), (n(-f.minnorm), n(Fraction(1, 2)), mz), (n(-1), n(1), n(1 - ulp / 2))]
    # NaNs: quiet and signalling, of either sign, with payloads, in each position.
    q = f.inf | (1 << (f.m - 1))
    low = (1 << (f.m - 1)) - 1
    nans = [q, q | f.sign, q | (0x2a5 & low), q | f.sign | (0x15 & low), f.inf | 1,
            f.inf | f.sign | (0x345 & low), f.inf | (1 << (f.m - 2)), (f.inf | (1 << f.m) - 1) | f.sign]
    for x in nans:
        out += [(x, n(1), n(1)), (n(-2), x, n(1)), (n(1), n(1), x), (x, f.inf, z), (z, f.inf, x),
                (f.inf, n(1), x)]
    for x, y, w in zip(nans, nans[1:] + nans[:1], nans[2:] + nans[:2]):
        out += [(x, y, w), (x, y, n(1)), (n(1), x, y)]
    # Triples of pseudo-random bits; products of pseudo-random numbers with c the negated
    # product rounded to nearest (the rounding error is the result) or a number near it.
    for _ in range(60):
        out.append((rng.getrandbits(f.w), rng.getrandbits(f.w), rng.getrandbits(f.w)))

    def finite():
        while True:
            x = rng.getrandbits(f.w)
            v = decode(f, x)
            if v[0] == "num" and two ** (f.emin // 2) <= abs(v[1]) < two ** (f.emax // 2):
                return x
    for i in range(40):
        a, b = finite(), finite()
        p = round_to(f, decode(f, a)[1] * decode(f, b)[1], "rn")
        cbits = encode(f, p) ^ f.sign
        if i % 2:
            cbits += rng.choice([1, 2, 3])
        out.append((a, b, cbits))
    return list(dict.fromkeys(out))


def kinds(f):
    """One triple of elements for each kind of result, for the grid of the packed types."""
    n = lambda x: num(f, x)
    q = f.inf | (1 << (f.m - 1))
    return [(q, n(1), n(1)), (n(3), n(1), f.inf | 1), (q | f.sign | 1, n(1), q | 2),
            (f.inf, n(1), f.inf | f.sign), (0, f.inf, n(1)),
            (n(3), n(2), n(1)), (n(1 + Fraction(2) ** -f.m), n(1 + Fraction(2) ** -f.m), n(-1)),
            (n(f.maxf), n(2), 0), (n(f.minnorm), n(Fraction(1, 2)), 0), (n(-3), n(2), n(1))]


def forms():
    """The 16 forms of the section the model defines: (type, ftz, sat, relu)."""
    out = []
    for t in TYPES:
        if t.startswith("bf16"):
            out += [(t, False, False, False), (t, False, False, True)]
            continue
        for ftz in (False, True):
            for sat, rl in ((False, False), (True, False), (False, True)):
                out.append((t, ftz, sat, rl))
    return out


TRIPLES = {"f16": triples(F16), "bf16": triples(BF16)}
CASES = []
for t, ftz, sat, rl in forms():
    K = dict(t=t, ftz=ftz, sat=sat, relu=rl)
    f = elem(t)
    ts = TRIPLES[f.name]
    if packed(t):
        hh = len(ts) // 2
        for i, (a0, b0, c0) in enumerate(ts):
            a1, b1, c1 = ts[(i + hh) % len(ts)]
            CASES.append(case(a=r(a0 | (a1 << 16)), b=r(b0 | (b1 << 16)), c=r(c0 | (c1 << 16)), **K))
        for a0, b0, c0 in kinds(f):
            for a1, b1, c1 in kinds(f):
                CASES.append(case(a=r(a0 | (a1 << 16)), b=r(b0 | (b1 << 16)), c=r(c0 | (c1 << 16)), **K))
    else:
        for a, b, c in ts:
            CASES.append(case(a=r(a), b=r(b), c=r(c), **K))

# Operands and destinations, for every form.
VECS = {"f16": ["f16", "b16"], "f16x2": ["b32", "f16x2"], "bf16": ["b16"], "bf16x2": ["b32"]}
REGS = VECS
for t, ftz, sat, rl in forms():
    K = dict(t=t, ftz=ftz, sat=sat, relu=rl)
    f = elem(t)
    if packed(t):
        x = num(f, Fraction(3, 2)) | (num(f, Fraction(1, 4)) << 16)
        y = num(f, Fraction(5, 2)) | (num(f, -1) << 16)
        w = num(f, Fraction(-1, 2)) | (num(f, Fraction(1, 8)) << 16)
    else:
        x, y, w = num(f, Fraction(3, 2)), num(f, Fraction(5, 2)), num(f, Fraction(-1, 2))
    rt, others = REGS[t][0], REGS[t][1:]
    for o in others:
        for regs in [(o, rt, rt, rt), (rt, o, rt, rt), (rt, rt, o, rt), (rt, rt, rt, o), (o, o, o, o)]:
            CASES.append(case(a=r(x), b=r(y), c=r(w), regs=regs, **K))
    for vt in VECS[t]:
        CASES += [case(a=cr(x, "x", "v2", vt), b=cr(y, "y", "v2", vt), c=r(w), **K),
                  case(a=r(x), b=r(y), c=cr(w, "x", "v2", vt), **K),
                  case(a=cr(x, "z", "v4", vt), b=cr(y, "w", "v4", vt), c=cr(w, "y", "v4", vt), **K)]
    CASES += [case(a=r(x), b=r(y), c=r(w), guard=True, **K), case(a=r(x), b=r(y), c=r(w), guard=False, **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_a", **K), case(a=r(x), b=r(y), c=r(w), dst="same_b", **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_c", **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_a", guard=False, **K),
              case(a=r(x), b="a", c="a", **K)]
    for vt in VECS[t]:
        for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
            CASES += [case(a=r(x), b=r(y), c=r(w), dst=d, dvt=vt, **K),
                      case(a=r(x), b=r(y), c=r(w), dst=d, guard=True, dvt=vt, **K),
                      case(a=r(x), b=r(y), c=r(w), dst=d, guard=False, dvt=vt, **K)]
    if sat or rl:
        # Where `.sat` or `.relu` changes the result, to a component: above 1, at 1, below 0,
        # -0, a NaN, infinities, the largest number; and within the range.
        q, inf, one = f.inf | (1 << (f.m - 1)), f.inf, num(f, 1)
        vals = [(num(f, Fraction(3, 4)), one, num(f, Fraction(3, 4))), (num(f, Fraction(-1, 2)), one, num(f, Fraction(1, 4))),
                (f.sign, one, f.sign), (inf, one, inf | f.sign), (q, one, one), (inf | f.sign, one, one),
                (num(f, f.maxf), num(f, 2), 0), (num(f, Fraction(1, 4)), one, num(f, Fraction(1, 8))),
                (0, inf, one), (num(f, -3), num(f, 2), num(f, 1))]
        if packed(t):
            vals = [(a | (a2 << 16), b | (b2 << 16), c | (c2 << 16))
                    for (a, b, c), (a2, b2, c2) in zip(vals, vals[3:] + vals[:3])]
        for a, b, c in vals:
            for vt in VECS[t]:
                for d in ["comp:x", "comp:y", "comp4:w"]:
                    CASES.append(case(a=r(a), b=r(b), c=r(c), dst=d, dvt=vt, **K))
# The examples of the section: `fma.rn.f16 d0, a0, b0, c0;`, `fma.rn.relu.f16`,
# `fma.rn.bf16`, `fma.rn.relu.bf16`, `fma.rn.f16x2 p3, p1, p2, p2;`, `fma.rn.relu.f16x2`,
# `fma.rn.bf16x2 f2, f0, f1, f1;`, `fma.rn.relu.bf16x2`, on the operands of `2 * 3 - 7`.
for t, rl in [("f16", False), ("f16", True), ("bf16", False), ("bf16", True),
              ("f16x2", False), ("f16x2", True), ("bf16x2", False), ("bf16x2", True)]:
    f = elem(t)
    a, b, c = num(f, 2), num(f, 3), num(f, -7)
    if packed(t):
        a, b = a | (num(f, Fraction(1, 2)) << 16), b | (num(f, -4) << 16)
        CASES.append(case(t, False, False, rl, r(a), r(b), r(b)))
    else:
        CASES.append(case(t, False, False, rl, r(a), r(b), r(c)))

# A case is there once: the lists above meet.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def strict(k):
    """A case `ptxas` takes and the section does not have: an `.f16x2` register, or a
    component of a `.v2` or `.v4 .f16x2` one, as an operand of `fma.f16x2`, whose operands
    "have `.b32` type". The model does not define it (`STRICTER`); what the device gives is
    compared with the section's result all the same, and recorded."""
    vts = [o[4] for o in (k["a"], k["b"], k["c"]) if o != "a" and o[0] == "creg"]
    return "f16x2" in k["regs"] or "f16x2" in vts or (k["dst"].startswith("comp") and k["dvt"] == "f16x2")


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. Observed on 2026-12-10 with CUDA 13.2, with `ptxas -O0`,
    for every case of the kind:

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`OTHER`), for the
      four types and every form. The first component keeps its value;
    * D2: `fma.rn.sat.f16` and `fma.rn.sat.f16x2` (with `.ftz` and without) with a component
      of a vector register as destination and no guard do not clamp: the result is that of
      the same form without `.sat`, `.ftz` applied, in each element, a NaN `0x7fff`. Under a
      guard that holds the result is clamped. `.relu` clamps to a component as to a
      register, in every form that has it."""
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


# --- `.oob`: an observation, not the model ------------------------------------------------
#
# "`fma.oob` ... clamps the result to 0 if either of the operands is OOB NaN (defined under
# Tensors) value", which 5.5.3.3 calls "a special NaN" and does not encode. The model
# refuses the forms. What the device does, recorded for the unit that defines them and so
# that a later toolkit that changes it shows: of every 16-bit value as `a`, as `b` and as `c`
# with 1 in the other two (`scripts/probes/fma-half-oob.py`, run by hand; `.f16` and `.bf16`,
# with `.relu` and without), the result is `+0` exactly when `a` or `b` is `0x7ff7` or
# `0xfff7`, in both formats; with `c` `0x7ff7` or `0xfff7` it is the NaN `0x7fff`, although the
# text says "either of the operands" (an observation, which is to be a deviation when the
# forms are defined); every other NaN input gives `0x7fff`.
# These cases check that reading on a few values in each position, and element by element.
OOB_BITS = (0x7ff7, 0xfff7)


def oob_observed(t, rl, a, b, c):
    """The device's result of `fma.rn.oob{.relu}.t`: in each element `+0` where `a` or `b`
    is `0x7ff7` or `0xfff7`, and otherwise the result without `.oob`, a NaN `0x7fff`."""
    f = elem(t)
    out = 0
    for i in range(2 if packed(t) else 1):
        x, y, z = ((v >> (16 * i)) & 0xffff for v in (a, b, c))
        if x in OOB_BITS or y in OOB_BITS:
            e = 0
        else:
            e = elem_bits(f, False, False, rl, x, y, z)
            e = 0x7fff if e is None else e
        out |= e << (16 * i)
    return out


OOB_CASES = []
for t in TYPES:
    f = elem(t)
    one, q = num(f, 1), f.inf | (1 << (f.m - 1))
    for rl in (False, True):
        vals = [(0x7ff7, one, one), (one, 0x7ff7, one), (one, one, 0x7ff7), (0xfff7, one, one),
                (one, 0xfff7, num(f, -2)), (0x7ff6, one, one), (0x7fff, one, one), (q, one, one),
                (one, q, one), (num(f, -1), one, num(f, Fraction(1, 2))), (num(f, 3), num(f, 2), one),
                (0x7ff7, 0, f.inf), (0x7ff7, 0x7ff7, 0x7ff7)]
        if packed(t):
            vals = [(a | (a2 << 16), b | (b2 << 16), c | (c2 << 16))
                    for (a, b, c), (a2, b2, c2) in zip(vals, vals[9:] + vals[:9])]
        for a, b, c in vals:
            OOB_CASES.append(case(t, False, False, rl, r(a), r(b), r(c), oob=True))


# --- The device ------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a
    component the three other components of its vector register (a `.v2` has one)."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vts = sorted({o[4] or default_reg(k["t"]) for k in cases for o in (k["a"], k["b"], k["c"])
                  if o != "a" and o[0] == "creg"} |
                 {k["dvt"] or k["regs"][0] for k in cases if k["dst"].startswith("comp")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %c_{t};")
    for t in vts:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t}, %vc_{t};")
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
        rd, ra, rb, rc = k["regs"]
        a = source(k, k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k, k["b"], "b", rb)
        c = a if k["c"] == "a" else source(k, k["c"], "c", rc)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"].startswith("same_"):
            dst = {"a": a, "b": b, "c": c}[k["dst"][5:]]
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
        body.append(f" {guard}fma.{mods(k)} {dst}, {a}, {b}, {c};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src_, image = os.path.join(TMP, "fma.ptx"), os.path.join(TMP, "fma.o")
    code, mem, out = kernel(cases)
    open(src_, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src_], check=True)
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
    for i in range(0, len(cases), 1200):
        got += run(cases[i:i + 1200], runner, opt)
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
    print(f"ok    triples: {len(TRIPLES['f16'])} of binary16, {len(TRIPLES['bf16'])} of the format with "
          f"8 exponent bits; {len(forms())} forms")
    results = observe(CASES + OOB_CASES, opt=opt)
    for k, (d, others) in results:
        n = name(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        if k["oob"]:
            want = oob_observed(k["t"], k["relu"], k["a"][1], k["b"][1], k["c"][1])
            if record:
                print(f"    {n!r}: {d:#x},   recorded {want:#x}")
            elif d == want:
                print(f"ok    {n}   (not defined: the spec gives no encoding of the OOB-NaN; the device gives {d:#x})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {want:#x}")
                fail = 1
            continue
        want = spec(k)
        good = agrees(k, want, d) and kept_others(k, others)
        note = "   (STRICTER: an .f16x2 register, not defined)" if strict(k) else ""
        if (want is None or (isinstance(want, list) and None in want)) and k["guard"] is not False:
            note += f"   (the device's NaN: {d:#x})"
            for i, wv in enumerate(want if isinstance(want, list) else [want]):
                if wv is None:
                    e = (d >> (16 * i)) & 0xffff
                    key = (elem(k["t"]).name, "relu" if k["relu"] else "", e)
                    nans[key] = nans.get(key, 0) + 1
        dev = deviates(k)
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif dev and not agrees(k, want, dev[0]):
            rec, entry = dev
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
    print(f"ok    {len(seen)} cases ({len(OOB_CASES)} of them with .oob); the NaNs of the device, by format, "
          ".relu and bits: " + ", ".join(f"{fmt}{' relu' if rl else ''} {b:#06x} {c} times"
                                          for (fmt, rl, b), c in sorted(nans.items())))
    return fail


if __name__ == "__main__":
    sys.exit(main())
