#!/usr/bin/env python3
"""Floating-point `div` on the device (PTX ISA 9.7.3.8).

```
div.approx{.ftz}.f32  d, a, b;  // fast, approximate divide
div.full{.ftz}.f32    d, a, b;  // full-range approximate divide
div.rnd{.ftz}.f32     d, a, b;  // IEEE 754 compliant rounding
div.rnd.f64           d, a, b;  // IEEE 754 compliant rounding

.rnd = { .rn, .rz, .rm, .rp };
```

This runs each of the 16 forms of the section on the local GPU, the module assembled by
`ptxas -O0` (the toolchain the model is of), and compares every result with what the
section says, read here in Python from the text and not from the model.

**The rounded forms** (`div.rnd{.ftz}.f32`, `div.rnd.f64`): "IEEE 754 compliant
rounding". The reference is exact: the operands are decoded into `Fraction`s (or a zero
with its sign, an infinity, a NaN), divided exactly, and the quotient rounded once by
`round_to` of `scripts/probes/add-float.py`, which takes the two neighbours in the format
and picks one as the mode says (`.rn` to nearest, a tie to even; `.rz`, `.rm`, `.rp`;
beyond the largest number an infinity, or the largest number where the mode rounds toward
zero from there). IEEE 754 for the rest: a nonzero number by zero is the infinity of the
sign of the quotient, zero by zero and infinity by infinity are a NaN, an infinity by a
number the infinity, a number by an infinity the zero, a zero by a number the zero, each
with the sign of the quotient; any NaN operand gives a NaN. A NaN result must be some NaN
of the format ("Single-precision instructions return an unspecified NaN"; for double
precision "NaN payloads are supported", without a rule for which); what the device gives
is printed beside it. `.ftz` "flushes subnormal inputs and results to sign-preserving
zero": an input below the smallest normal number is a zero of its sign; a result is
flushed if it is below the smallest normal number after rounding to the precision of the
format with no lower bound on the exponent (`PTXLean/Instructions/Floats.lean`, "When a
result is flushed": the spec does not say, and this is what the device was seen to do for
`fma`; for `div` the two readings do not differ, `ftz_boundary` says why and has cases
just below the smallest normal number).

**The approximate forms** have a set of results. The reference is the set, as the header
of `PTXLean/Instructions/DivFloat.lean` reads the Notes, written here a second time:

* `div.approx.f32` "computed as `d = a * (1/b)`. For `|b|` in `[2^-126, 2^126]`, the
  maximum ulp error is 2. For `2^126 < |b| < 2^128`, if `a` is infinity, `div.approx.f32`
  returns NaN, otherwise it returns a sign-preserving zero." So: with `|b|` in the range,
  for a number `a` other than zero a result of the sign of the quotient within 2 units in
  the last place of `a / b`;
  for a zero, an infinity, a NaN `a` the product `a * c` with a number `c`: the zero or the
  infinity of the sign of the quotient, a NaN. Above the range: for an infinite `a` a NaN;
  for a zero or a number the zero of the sign of the quotient; for a NaN either a NaN or
  a zero (the text says "otherwise ... a sign-preserving zero", the formula gives a NaN).
  For a `b` that is a zero, an infinity or a NaN, `a * (1/b)` by IEEE 754 with `1/b` the
  infinity or the zero of the sign of `b`, or a NaN. A subnormal `b`: the text says
  nothing, and every result is allowed but for a NaN `a` (a NaN), with `.ftz` none
  subnormal (a subnormal `b` is a zero there).
* `div.full.f32`: "The maximum ulp error is 2 across the full range of inputs." Within 2
  units in the last place of the exact quotient, where that is a zero (a zero of either
  sign, or a number at most 2 units of the smallest subnormal number from zero) or an
  infinity by the rules of IEEE 754, that infinity (a number beyond the largest one is
  measured from `2^128`); where the exact quotient is no number (a NaN operand, `0/0`,
  `inf/inf`) any NaN.
* the unit in the last place: the distance between the numbers of the format next to a
  number, as though the exponent had no upper bound, and the larger of the one at the
  exact value and the one at the result (`Floats.lean`, "Results within a bound").
* `.ftz`: the inputs are flushed, and no result is below the smallest normal number; a
  zero of the sign of the quotient is allowed where a subnormal result would be.

The check is exact, and the definition's. After the tests of `.ftz` and of the sign, a
result within 1.9 units of the result's own unit of the host's double quotient (which is
within `2^-29` units of the exact one) is allowed without more; otherwise the exact test
decides.

**The sweep**: pairs drawn on the device from a fixed seed (xorshift64), for each form and
each of nine ranges of operands (six for `.f64`, `RANGES`): 8,192 pairs for each
approximate form and range, 1,024 for each rounded one; every result is checked, exactly.

**What is printed besides** (the lines `observed, not a check`; they begin with `ok` as
every line of a probe the gate runs must): for each approximate
form, over the cases and over each range of the sweep, the largest distance of the
device's results from the exact quotient, in units in the last place at the exact
quotient, where the Notes bound it: for `div.approx` with `|b|` in the range, for
`div.full` everywhere, of a quotient that is a number, of the inputs as `.ftz` sees them,
and with `.ftz` not where the quotient is below the smallest normal number (a zero is
allowed there).

What else is run, for some forms: constants (`0f`, `0d`, decimal, the example of the
section `3.14159`) as either source and both; registers of the bit-size type of the size;
components of vector registers as sources (not with `.rz`, `.rm`, `.rp`, which `ptxas`
does not take); a guard that holds and one that does not; the destination as a source; a
component of a vector register as destination, the first and the second of a `.v2`, the
third and the fourth of a `.v4 .f32`, without a guard and with a guard that holds and one
that does not (`docs/deviations.md`, D1); and a single-precision constant in `div.rn.f64`,
which the section does not have (`STRICT_CASES`).

  div-float.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  div-float.py --record   print what the device gives beside what the section says
  div-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, math, os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)
F32, F64 = af.F32, af.F64
decode, encode, num, round_to, flush = af.decode, af.encode, af.num, af.round_to, af.flush
TWO = Fraction(2)


def fmt_of(t):
    return F32 if t == "f32" else F64


def is_nan(f, bits):
    return decode(f, bits)[0] == "nan"


def sign_of(v):
    """The sign of a decoded value that is not a NaN."""
    return v[1] if v[0] in ("zero", "inf") else v[1] < 0


# --- The rounded forms ------------------------------------------------------------------------

def quotient(a, b):
    """The exact quotient of two decoded values, by IEEE 754: ('nan',), ('inf', neg),
    ('zero', neg) or ('num', Fraction)."""
    if a[0] == "nan" or b[0] == "nan":
        return ("nan",)
    neg = sign_of(a) != sign_of(b)
    if a[0] == "inf":
        return ("nan",) if b[0] == "inf" else ("inf", neg)
    if b[0] == "inf":
        return ("zero", neg)
    if b[0] == "zero":
        return ("nan",) if a[0] == "zero" else ("inf", neg)
    if a[0] == "zero":
        return ("zero", neg)
    return ("num", a[1] / b[1])


class Unbounded:
    """A format with the precision of `f` and no lower bound on the exponent, for the
    question whether a result is flushed."""
    def __init__(self, f):
        self.e, self.m, self.p = f.e, f.m, f.p
        self.emin = -100000
        self.maxf = f.maxf


def tiny(f, v):
    return v[0] == "num" and abs(v[1]) < f.minnorm


def rounded_value(f, mode, ftz, a, b):
    """What a rounded form gives for two decoded operands: a decoded value, or ('nan',)."""
    if ftz:
        a, b = flush(f, a), flush(f, b)
    q = quotient(a, b)
    if q[0] != "num":
        return q
    if ftz and tiny(f, round_to(Unbounded(f), q[1], mode)):
        return ("zero", q[1] < 0)
    return round_to(f, q[1], mode)


def rounded_bits(f, mode, ftz, a, b):
    """The bits the section gives for the bits of two operands, or None for a NaN."""
    r = rounded_value(f, mode, ftz, decode(f, a), decode(f, b))
    return None if r[0] == "nan" else encode(f, r)


# --- The approximate forms -----------------------------------------------------------------

def ulp_at(f, x):
    """The unit in the last place at a number other than zero, no upper bound."""
    e = max(af.floor_log2(abs(x)), f.emin)
    return TWO ** (e - f.m)


BEYOND = {32: TWO ** 128, 64: TWO ** 1024}


def within(f, k, q, r):
    """`r` (decoded) is within `k` units of the exact number `q` (not zero): the unit is
    the larger of the one at `q` and the one at `r`; a zero or an infinity has the sign of
    `q`; an infinity counts as `2^128` (`2^1024`); a NaN is not within."""
    if r[0] == "nan":
        return False
    if r[0] == "num":
        u = max(ulp_at(f, q), ulp_at(f, r[1]))
        return abs(r[1] - q) <= k * u
    if r[1] != (q < 0):
        return False
    if r[0] == "zero":
        return abs(q) <= k * f.minsub
    big = BEYOND[f.w]
    return big - abs(q) <= k * max(ulp_at(f, q), ulp_at(f, big))


def within_ftz(f, k, q, r):
    """The same with `.ftz`: no subnormal result; a zero of the sign of `q` where `q` is at
    most `k - 1` units above the smallest normal number."""
    if r[0] == "zero":
        return r[1] == (q < 0) and abs(q) <= f.minnorm + (k - 1) * f.minsub
    return not tiny(f, r) and within(f, k, q, r)


def within_value(f, k, ftz, v, r):
    """`r` within `k` units of the exact value `v`, a number, a zero or an infinity."""
    if v[0] == "num":
        return (within_ftz if ftz else within)(f, k, v[1], r)
    if ftz and tiny(f, r):
        return False
    if v[0] == "zero":
        return r[0] == "zero" or (r[0] == "num" and abs(r[1]) <= k * f.minsub)
    q = BEYOND[f.w] * (-1 if v[1] else 1)
    return within(f, k, q, r)


LOW, HIGH = TWO ** -126, TWO ** 126


def approx_region(f, ftz, a, b):
    """Which part of the Notes a pair of decoded operands falls under: 'range', 'above'
    or 'open'."""
    if ftz:
        b = flush(f, b)
    if b[0] != "num":
        return "open"
    y = abs(b[1])
    return "range" if LOW <= y <= HIGH else "above" if y > HIGH else "open"


def product(a, c):
    """`a * c` of two decoded values by IEEE 754."""
    if a[0] == "nan" or c[0] == "nan":
        return ("nan",)
    neg = sign_of(a) != sign_of(c)
    if (a[0] == "inf" and c[0] == "zero") or (a[0] == "zero" and c[0] == "inf"):
        return ("nan",)
    if a[0] == "inf" or c[0] == "inf":
        return ("inf", neg)
    return ("zero", neg)


def approx_allows(f, ftz, a, b, r, fast=None):
    """`div.approx{.ftz}.f32` may give `r` for the decoded operands: as the header of
    `DivFloat.lean` reads the Notes (review round 1, findings 1 to 3)."""
    if ftz:
        a, b = flush(f, a), flush(f, b)
    if b[0] in ("zero", "inf", "nan"):
        # "computed as d = a * (1/b)", 1/b definite: of a zero an infinity, of an infinity
        # a zero, of a NaN a NaN, each of the sign of b.
        recip = ("nan",) if b[0] == "nan" else ("inf" if b[0] == "zero" else "zero", b[1])
        p = product(a, recip)
        return r[0] == "nan" if p[0] == "nan" else r == p
    region = approx_region(f, False, a, b)
    if region == "open":
        # A subnormal `b`: open, but a NaN times anything is a NaN (review round 2).
        if a[0] == "nan":
            return r[0] == "nan"
        return not (ftz and tiny(f, r))
    neg = sign_of(b) != (sign_of(a) if a[0] != "nan" else False)
    if region == "range":
        if a[0] == "num":
            q = a[1] / b[1]
            if r[0] == "nan" or sign_of(r) != (q < 0):
                return False
            if ftz and tiny(f, r):
                return False
            if fast is not None and fast(r):
                return True
            return (within_ftz if ftz else within)(f, 2, q, r)
        if a[0] == "nan":
            return r[0] == "nan"
        return r == (a[0], neg)
    if a[0] == "inf":
        return r[0] == "nan"
    if a[0] == "nan":
        return r[0] == "nan" or r[0] == "zero"
    return r == ("zero", neg)


def full_allows(f, ftz, a, b, r, fast=None):
    """`div.full{.ftz}.f32` may give `r` for the decoded operands; where the quotient is
    no number, any NaN (review round 1, finding 4)."""
    if ftz:
        a, b = flush(f, a), flush(f, b)
    v = quotient(a, b)
    if v[0] == "nan":
        return r[0] == "nan"
    if v[0] == "inf":
        # Exactly infinite by IEEE 754: that infinity (review round 2).
        return r == v
    if ftz and tiny(f, r):
        return False
    if v[0] == "num" and fast is not None and fast(r):
        return True
    return within_value(f, 2, ftz, v, r)


def fast_check(fa, fb, rbits, f):
    """A test that `r` is within 1.9 units at `r` of the host's double quotient, which
    suffices; or None where it does not apply."""
    x = struct.unpack("<f", struct.pack("<I", fa))[0]
    y = struct.unpack("<f", struct.pack("<I", fb))[0]
    if not (math.isfinite(x) and math.isfinite(y)) or y == 0 or x == 0:
        return None
    q = x / y

    def test(r):
        if r[0] != "num":
            return False
        rv = float(r[1])
        return abs(rv - q) <= 1.9 * float(ulp_at(f, r[1]))
    return test


def error_ulps(f, a, b, r):
    """How far the result is from the exact quotient, in units at the quotient; None
    where the quotient or the result is not a number."""
    if a[0] != "num" or b[0] != "num" or r[0] not in ("num", "zero"):
        return None
    q = a[1] / b[1]
    x = r[1] if r[0] == "num" else Fraction(0)
    return float(abs(x - q) / ulp_at(f, q))


# --- Constants ------------------------------------------------------------------------------

const_bits = af.const_bits


# --- The cases ------------------------------------------------------------------------------

MODES = ["rn", "rz", "rm", "rp"]


def forms():
    """The 16 forms of the section: (type, mode, ftz)."""
    out = [("f32", m, ftz) for m in ["approx", "full"] for ftz in (False, True)]
    out += [("f32", m, ftz) for m in MODES for ftz in (False, True)]
    out += [("f64", m, False) for m in MODES]
    return out


def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2"): return ("creg", v, comp, vec)
def k0f(bits): return ("const", ("0f", f"0f{bits:08x}"))
def k0d(bits): return ("const", ("0d", f"0d{bits:016x}"))
def kdec(text): return ("const", ("dec", text))


def case(t, mode, ftz, a, b, dst="reg", guard=None, regs=None, tag=""):
    """One instruction: `div.mode{.ftz}.t dst, a, b`; as in `add-float.py`."""
    return {"t": t, "mode": mode, "ftz": ftz, "a": a, "b": b, "dst": dst, "guard": guard,
            "regs": regs or (t, t, t), "tag": tag}


def width(t):
    return 32 if t == "f32" else 64


def mods(k):
    return ".".join(x for x in [k["mode"], "ftz" if k["ftz"] else None, k["t"]] if x)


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
    t = k["t"]
    types = "" if k["regs"] == (t, t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    tag = f" [{k['tag']}]" if k["tag"] else ""
    return f"div.{mods(k)} {op(k['a'])} / {op(k['b'])}{where}{g}{types}{tag}"


BEFORE = {32: 0x0D0C0B0A, 64: 0x0D0C0B0A0D0C0B0A}
# What the other components of a vector register hold: each its own value, so that a
# component that changes shows which one it came from (review round 1, finding 7).
OTHER_BYTE = {"x": 0x11, "y": 0x22, "z": 0x33, "w": 0x44}


def other(w, c):
    """The starting value of component `c` of a vector register of `w` bits."""
    return int(f"{OTHER_BYTE[c]:02x}" * (w // 8), 16)


def comps_of(kind):
    return ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]


def before(k):
    if k["dst"] == "same_a":
        return operand_bits(k, k["a"])
    if k["dst"] == "same_b":
        return operand_bits(k, k["a"] if k["b"] == "a" else k["b"])
    return BEFORE[width(k["t"])]


def sources(k):
    a = operand_bits(k, k["a"])
    b = operand_bits(k, k["a"] if k["b"] == "a" else k["b"])
    return a, b


def spec(k):
    """For a rounded form the bits the section gives, None for a NaN; for an approximate
    form the string 'set'. Under a guard that does not hold, the destination as it was."""
    if k["guard"] is False:
        return before(k)
    if k["mode"] in ("approx", "full"):
        return "set"
    a, b = sources(k)
    return rounded_bits(fmt_of(k["t"]), k["mode"], k["ftz"], a, b)


def allows(k, got):
    """The device's bits are what the section allows."""
    f = fmt_of(k["t"])
    want = spec(k)
    if want == "set":
        a, b = sources(k)
        da, db, dr = decode(f, a), decode(f, b), decode(f, got)
        fast = fast_check(a, b, got, f)
        test = approx_allows if k["mode"] == "approx" else full_allows
        return test(f, k["ftz"], da, db, dr, fast)
    if want is None:
        return is_nan(f, got)
    return got == want


def show(k, want):
    if want == "set":
        return "a result of the set"
    return "a NaN" if want is None else f"{want:#x}"


def specials(f):
    """Zeros, infinities, NaNs, numbers of both signs, subnormal numbers, the ends of the
    format."""
    n = lambda x: num(f, x)
    s, inf = f.sign, f.inf
    q = inf | (1 << (f.m - 1))
    return [0, s, inf, inf | s, q, q | s | 0x2a5, inf | 1, inf | s | 0x12345, n(1), n(-1), n(3),
            n(-Fraction(5, 2)), n(f.minsub), n(-3 * f.minsub), n(f.minnorm), n(-f.minnorm),
            n(f.minnorm - f.minsub), n(f.maxf), n(-f.maxf)]


def pairs(f):
    """The pairs of operands every form of a type is run with, as bits."""
    n = lambda x: num(f, x)
    two, ulp = TWO, TWO ** -f.m
    out = []
    # Every combination of the special values: zeros, infinities and NaNs in every sign.
    sp = specials(f)
    out += [(x, y) for x in sp for y in sp]
    for s in (1, -1):
        out += [
            # Exact quotients.
            (n(s * 6), n(3)), (n(s), n(2)), (n(s * 3), n(-s * Fraction(3, 4))),
            (n(s * f.maxf), n(2)), (n(s * f.maxf), n(f.maxf)), (n(s * 4 * f.minnorm), n(4)),
            (n(s * two ** 100), n(two ** -20)), (n(s * 7), n(s * 7)),
            # Inexact, the modes choose: 1/3, 2/3, 1/10, 10/3.
            (n(s), n(3)), (n(s * 2), n(3)), (n(s), n(10)), (n(s * 10), n(-3)),
            # Beside a tie: 1/(1 - 2^-p) is just above the tie between 1 and the next
            # number; with 3 and with 1 + ulp; and just above a number of the format.
            (n(s), n(1 - ulp / 2)), (n(s * 3), n(1 - ulp / 2)), (n(s * (1 + ulp)), n(1 - ulp / 2)),
            (n(s), n(1 + ulp)), (n(s * (1 - ulp / 2)), n(1 + ulp)), (n(s * (2 - ulp)), n(1 + ulp)),
            # Overflow: the quotient beyond the largest number, at it, and just below.
            (n(s * f.maxf), n(Fraction(1, 2))), (n(s * f.maxf), n(1 - ulp / 2)),
            (n(s * two ** f.emax), n(Fraction(1, 2))), (n(s * f.maxf), n(Fraction(1, 2) + ulp)),
            (n(s * f.maxf / 2), n(Fraction(1, 2))), (n(s), n(f.minsub)), (n(s), n(f.minnorm / 2)),
            # Subnormal quotients, a tie among subnormal numbers (3/2 and 5/2 of the
            # smallest), underflow to zero.
            (n(s * f.minnorm), n(2)), (n(s * f.minnorm), n(3)), (n(s * f.minnorm), n(-3)),
            (n(s * 3 * f.minsub), n(2)), (n(s * 5 * f.minsub), n(2)), (n(s * f.minsub), n(2)),
            (n(s * f.minsub), n(4)), (n(s * f.minsub), n(3)), (n(s * f.minnorm), n(two ** 30)),
            (n(s * f.minsub), n(f.maxf)),
            # Subnormal operands.
            (n(s * f.minsub), n(1)), (n(s * 3 * f.minsub), n(-3)), (n(s * (f.minnorm - f.minsub)), n(1)),
            (n(s), n(3 * f.minsub)), (n(s * f.minnorm), n(f.minsub)), (n(s * f.minsub), n(f.minnorm)),
            (n(s * 3 * f.minsub), n(f.minsub)), (n(s * f.minnorm / 2), n(f.minnorm / 4)),
        ]
    # Where a flushed result after rounding and a flushed exact value differ.
    out += ftz_boundary(f)
    # Pairs of pseudo-random bits, and of numbers whose quotient is near 1.
    rng = random.Random(9738 + f.w)
    for _ in range(40):
        out.append((rng.getrandbits(f.w), rng.getrandbits(f.w)))
    bias = (1 << (f.e - 1)) - 1
    for _ in range(40):
        ea, eb = rng.randint(bias - 20, bias + 20), rng.randint(bias - 20, bias + 20)
        a = (rng.getrandbits(1) << (f.w - 1)) | (ea << f.m) | rng.getrandbits(f.m)
        b = (rng.getrandbits(1) << (f.w - 1)) | (eb << f.m) | rng.getrandbits(f.m)
        out.append((a, b))
    return list(dict.fromkeys(out))


def ftz_boundary(f):
    """Pairs of normal numbers whose exact quotient is just below the smallest normal
    number: `a` the number below `2^emin * b`, so that the quotient is between one and two
    units of `2^(emin - p)` below it (with the other sign too). Whether `.ftz` flushes a
    result by its exact value or by its value rounded without a lower bound on the exponent
    (`Floats.lean`) does not matter for `div`: of two normal numbers, a quotient below the
    smallest normal number is at least a unit of `2^(emin - p)` below it, and so is its
    rounding to the precision of the format in every mode (`a = m_a 2^i` and
    `b = m_b 2^j` with `p`-bit integers `m_a` and `m_b`: being closer would ask for
    `0 < m_b - 2 m_a < 1` or `0 < m_b - m_a < 1`). These cases show it on the device."""
    out = []
    rng = random.Random(97380 + f.w)
    bias = (1 << (f.e - 1)) - 1
    for _ in range(8):
        b = ((bias + rng.randint(0, 3)) << f.m) | rng.getrandbits(f.m)
        a = encode(f, ("num", f.minnorm * decode(f, b)[1])) - 1
        out += [(a, b), (a ^ f.sign, b)]
    return out


CASES = []
P32, P64 = pairs(F32), pairs(F64)
for t, mode, ftz in forms():
    for a, b in (P32 if t == "f32" else P64):
        CASES.append(case(t, mode, ftz, r(a), r(b)))

# The edges of the range of `div.approx`: `b` at `2^-126` and `2^126`, the numbers next to
# them, above the range up to the largest number, and subnormal, with every `a` of
# `specials` and some more.
EDGE_B = [0x00800000, 0x00800001, 0x007fffff, 0x00400000, 0x7e800000, 0x7e7fffff, 0x7e800001,
          0x7ec00000, 0x7f000000, 0x7f7fffff]
EDGE_A = specials(F32) + [0x3eaaaaab, 0x7e800000, 0x00800000, 0x3f7fffff, 0x7f000000]
for mode in ["approx", "full"]:
    for ftz in (False, True):
        for b in EDGE_B:
            for s in (0, F32.sign):
                for a in EDGE_A:
                    CASES.append(case("f32", mode, ftz, r(a), r(b | s), tag="edge"))

# Operands and destinations, for some forms of each type.
ONE32, ONE64 = 0x3f800000, 0x3ff0000000000000
for t, mode, ftz in [("f32", "approx", False), ("f32", "approx", True), ("f32", "full", False), ("f32", "rn", True),
                     ("f32", "full", True), ("f32", "rn", False), ("f32", "rz", True),
                     ("f32", "rp", False), ("f64", "rn", False), ("f64", "rm", False)]:
    K = dict(t=t, mode=mode, ftz=ftz)
    f = fmt_of(t)
    x, y = num(f, 7), num(f, Fraction(3, 2))
    directed = mode in ("rz", "rm", "rp")
    if t == "f32":
        for c in [k0f(ONE32), k0f(0x7fc12345), k0f(0xff800000), k0f(0x00000003), k0f(0x80000000),
                  kdec("3.14159"), kdec("0.1"), kdec("-2.75"), k0d(0x3fb999999999999a),
                  k0d(0x400921f9f01b866e), k0d(0x47efffffefffffff), k0d(0x3810000000000000)]:
            CASES += [case(a=r(num(f, 7)), b=c, **K), case(a=c, b=r(num(f, -7)), **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), **K), case(a=k0f(0x7f7fffff), b=k0f(0x3f000000), **K),
                  case(a=k0f(0x3f800000), b=k0f(0x40400000), **K), case(a=k0f(0x00000001), b=k0f(0x40000000), **K)]
    else:
        for c in [k0d(ONE64), k0d(0x7ff8000000012345), k0d(0xfff0000000000000), k0d(0x0000000000000003),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75")]:
            CASES += [case(a=r(num(f, 7)), b=c, **K), case(a=c, b=r(num(f, -7)), **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), **K),
                  case(a=k0d(0x3ff0000000000000), b=k0d(0x4008000000000000), **K)]
    bits = f"b{width(t)}"
    for regs in [(bits, t, t), (t, bits, t), (t, t, bits), (bits, bits, bits)]:
        CASES.append(case(a=r(x), b=r(y), regs=regs, **K))
    if not directed:
        CASES += [case(a=cr(x, "x"), b=cr(y, "y"), **K), case(a=cr(x, "y"), b=r(y), **K),
                  case(a=r(x), b=cr(y, "x"), **K)]
        if t == "f32":
            CASES += [case(a=cr(x, "z", "v4"), b=cr(y, "w", "v4"), **K)]
    CASES += [case(a=r(x), b=r(y), guard=True, **K), case(a=r(x), b=r(y), guard=False, **K),
              case(a=r(x), b=r(y), dst="same_a", **K), case(a=r(x), b=r(y), dst="same_b", **K),
              case(a=r(x), b=r(y), dst="same_a", guard=True, **K),
              case(a=r(x), b=r(y), dst="same_a", guard=False, **K),
              case(a=r(x), b="a", **K)]
    if not directed:
        for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
            CASES += [case(a=r(x), b=r(y), dst=d, **K), case(a=r(x), b=r(y), dst=d, guard=True, **K),
                      case(a=r(x), b=r(y), dst=d, guard=False, **K)]
        # A NaN and a zero by zero, to a component.
        CASES += [case(a=r(f.inf | 1), b=r(y), dst="comp:y", **K), case(a=r(0), b=r(0), dst="comp:x", **K)]
# The examples of the section: `div.approx.ftz.f32 diam,circum,3.14159;`,
# `div.full.ftz.f32 x, y, z;`, `div.rn.f64 xd, yd, zd;`.
CASES += [case("f32", "approx", True, r(num(F32, 10)), kdec("3.14159")),
          case("f32", "full", True, r(num(F32, -10)), r(num(F32, 3))),
          case("f64", "rn", False, r(num(F64, 10)), r(num(F64, 3)))]

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. D1: under a guard that does not hold, the second
    component of a `.v2` register, and the third and the fourth of a `.v4`, get the value
    of the first (its starting value, `other(w, "x")`); the first keeps its value."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return other(width(k["t"]), "x"), "D1"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `div.rn.f64`. The device's reading is recorded: the 32 bits extended with zeros.
STRICT_CASES = [case("f64", "rn", False, r(num(F64, 3)), k0f(c)) for c in [0x40400000, 0x3f800000, 0x7f800000]]
STRICT_CASES += [case("f64", "rz", False, k0f(0x40400000), r(num(F64, 3))),
                 case("f64", "rn", False, k0f(0x40400000), k0f(0x40400000))]


# --- The device ------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin (32 bytes for each: the destination, and for a component
    the other components of its vector register)."""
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
                    body.append(f" mov.b{w} {v}.{c}, {other(w, c)};")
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
                body.append(f" mov.b{w} {o}, {other(w, o[-1])};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}div.{mods(k)} {dst}, {a}, {b};")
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


def launch(code, size, hexin, opt):
    src, image = os.path.join(TMP, "div.ptx"), os.path.join(TMP, "div.o")
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    res = subprocess.run([runner(), image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    return bytes.fromhex("".join(res.split()))


def run(cases, opt):
    code, mem, out = kernel(cases)
    data = launch(code, out + 32 * len(cases), b"".join(struct.pack("<Q", v) for v in mem).hex(), opt)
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
    if k["dst"].startswith("comp"):
        n = 1 if k["dst"].startswith("comp:") else 3
        kind, comp = k["dst"].split(":")
        want = [other(width(k["t"]), c) for c in comps_of(kind) if c != comp]
        return list(others[:n]) == want
    return True


# --- The sweep: pairs drawn on the device -------------------------------------------------------

# For each type, ranges of the biased exponent fields of `a` and `b` (sign and fraction
# drawn), or None for all bits drawn.
RANGES = {
    "f32": [("random bits", None, None), ("quotients near 1", (107, 147), (107, 147)),
            ("|b| at the low end of [2^-126, 2^126]", (1, 254), (1, 8)),
            ("|b| at the high end of [2^-126, 2^126]", (1, 254), (245, 252)),
            ("2^126 <= |b| < 2^128", (0, 254), (253, 254)),
            ("subnormal b", (0, 254), (0, 0)), ("subnormal a", (0, 0), (1, 254)),
            ("quotients near the largest number", (240, 254), (113, 127)),
            ("quotients near the smallest normal number", (1, 15), (127, 141))],
    "f64": [("random bits", None, None), ("quotients near 1", (1003, 1043), (1003, 1043)),
            ("subnormal b", (0, 2046), (0, 0)), ("subnormal a", (0, 0), (1, 2046)),
            ("quotients near the largest number", (2032, 2046), (1009, 1023)),
            ("quotients near the smallest normal number", (1, 15), (1023, 1037))],
}
SWEEP_APPROX, SWEEP_ROUNDED = 8192, 1024


def sweep_kernel(jobs):
    """One thread draws the pairs of each job from xorshift64 and stores `a`, `b` and the
    result, 8 bytes each. A job is (mods, type, range, count, seed)."""
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %p, %x, %s, %t, %u, %i, %ea, %eb; .reg .pred %c;",
             " .reg .b32 %a32, %b32, %d32; .reg .b64 %a64, %b64, %d64;",
             " ld.param.u64 %p, [pbuf];"]

    def draw(reg):
        lines.extend([f" shl.b64 %t, %x, 13; xor.b64 %x, %x, %t;", f" shr.u64 %t, %x, 7; xor.b64 %x, %x, %t;",
                      f" shl.b64 %t, %x, 17; xor.b64 %x, %x, %t;", f" mov.b64 {reg}, %x;"])

    def shape(reg, rng, t):
        if rng is None:
            return
        lo, hi = rng
        m, sign = (23, 0x807fffff) if t == "f32" else (52, 0x800fffffffffffff)
        draw("%u")
        lines.extend([f" rem.u64 %u, %u, {hi - lo + 1}; add.u64 %u, %u, {lo}; shl.b64 %u, %u, {m};",
                      f" and.b64 {reg}, {reg}, {sign}; or.b64 {reg}, {reg}, %u;"])

    for j, (mods_, t, ra, rb, count, seed) in enumerate(jobs):
        lines.extend([f" mov.u64 %x, {seed};", " mov.u64 %i, 0;", f"L{j}:"])
        draw("%s")
        shape("%s", ra, t)
        draw("%ea")
        shape("%ea", rb, t)
        if t == "f32":
            lines.extend([" cvt.u32.u64 %a32, %s; cvt.u32.u64 %b32, %ea;",
                          f" div.{mods_} %d32, %a32, %b32;",
                          " st.global.b32 [%p], %a32; st.global.b32 [%p+8], %b32; st.global.b32 [%p+16], %d32;"])
        else:
            lines.extend([" mov.b64 %a64, %s; mov.b64 %b64, %ea;", f" div.{mods_} %d64, %a64, %b64;",
                          " st.global.b64 [%p], %a64; st.global.b64 [%p+8], %b64; st.global.b64 [%p+16], %d64;"])
        lines.extend([" add.u64 %p, %p, 24; add.u64 %i, %i, 1;", f" setp.lt.u64 %c, %i, {count};",
                      f" @%c bra L{j};"])
    lines += [" ret;", "}"]
    return "\n".join(lines) + "\n"


def sweep(opt):
    """Run the sweep; give for each form and range the form, the range and the triples
    (a, b, d)."""
    jobs, which, out = [], [], []
    for t, mode, ftz in forms():
        count = SWEEP_APPROX if mode in ("approx", "full") else SWEEP_ROUNDED
        for i, (label, ra, rb) in enumerate(RANGES[t]):
            m = ".".join(x for x in [mode, "ftz" if ftz else None, t] if x)
            jobs.append((m, t, ra, rb, count, 0x9e3779b97f4a7c15 ^ (1000 * i + 7)))
            which.append(((t, mode, ftz), label))
    total = sum(j[4] for j in jobs)
    data = launch(sweep_kernel(jobs), 24 * total, "", opt)
    pos = 0
    for (m, t, ra, rb, count, _), (form, label) in zip(jobs, which):
        mask = 2 ** width(t) - 1
        triples = [tuple(v & mask for v in struct.unpack_from("<QQQ", data, pos + 24 * i))
                   for i in range(count)]
        pos += 24 * count
        out.append((form, label, triples))
    return out


# --- Checks ----------------------------------------------------------------------------------

def check_reference():
    """A check of the code of the reference, not a reference for it: double precision to
    nearest against the host's division (IEEE 754 binary64), on the pairs of `P64` and
    20,000 more of pseudo-random bits. A pair with a zero divisor is left out and counted
    apart: there the host's division raises and gives nothing to compare with."""
    rng = random.Random(20261208)
    todo = P64 + [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(20000)]
    as_float = lambda b: struct.unpack("<d", struct.pack("<Q", b))[0]
    as_bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
    bad = zeros = 0
    for a, b in todo:
        x, y = as_float(a), as_float(b)
        if y == 0:
            zeros += 1
            continue
        want, z = rounded_bits(F64, "rn", False, a, b), x / y
        if (z != z and want is not None) or (z == z and want != as_bits(z)):
            bad += 1
    n = len(todo) - zeros
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's double division on {n - bad} of {n} pairs "
          f"({zeros} pairs with a zero divisor left out: the host's division raises there)")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    if not record:
        fail = check_reference()
    worst = {}

    def note(form, label, a, b, d):
        """Keep the largest error where the Notes give a bound: for `div.approx` with
        `|b|` in the range, for `div.full` everywhere, of a quotient that is a number, of
        the inputs as `.ftz` sees them, and with `.ftz` not below the smallest normal
        number (there a zero is allowed)."""
        t, mode, ftz = form
        f = fmt_of(t)
        da, db, dd = decode(f, a), decode(f, b), decode(f, d)
        if mode == "approx" and approx_region(f, ftz, da, db) != "range":
            return
        if ftz:
            da, db = flush(f, da), flush(f, db)
        e = error_ulps(f, da, db, dd)
        if e is None or (ftz and abs(da[1] / db[1]) < f.minnorm):
            return
        if e > worst.get((form, label), (-1,))[0]:
            worst[(form, label)] = (e, a, b, d)

    for k, (d, others) in observe(opt=opt):
        n = name(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        want = spec(k)
        good = (k["guard"] is False and d == want) or (k["guard"] is not False and allows(k, d))
        good = good and kept_others(k, others)
        if k["mode"] in ("approx", "full") and k["guard"] is not False and k["dst"] in ("reg", "same_a", "same_b"):
            note((k["t"], k["mode"], k["ftz"]), "the cases of the probe", *sources(k), d)
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(k, want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(k, want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(k, want)}")
                fail = 1
        elif good:
            nan_note = ""
            f = fmt_of(k["t"])
            if want is None or (want == "set" and is_nan(f, d)):
                nan_note = f"   (the device's NaN: {d:#x})"
            print(f"ok    {n}{nan_note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(k, want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    for k, (d, _) in observe(STRICT_CASES, opt):
        n = name(k)
        a, b = sources(k)
        reading = rounded_bits(F64, k["mode"], False, a, b)
        if record:
            print(f"    {n!r}: {d:#x},   with the 32 bits extended with zeros {show(k, reading)}")
        elif d == reading:
            print(f"ok    {n}   (STRICTER: not defined; the device reads the constant's 32 bits "
                  f"extended with zeros and gives {d:#x})")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {show(k, reading)}")
            fail = 1
    # The sweep.
    for (t, mode, ftz), label, triples in sweep(opt):
        f = fmt_of(t)
        bad = 0
        for a, b, d in triples:
            da, db, dd = decode(f, a), decode(f, b), decode(f, d)
            if mode == "approx":
                ok_ = approx_allows(f, ftz, da, db, dd, fast_check(a, b, d, f))
            elif mode == "full":
                ok_ = full_allows(f, ftz, da, db, dd, fast_check(a, b, d, f))
            else:
                want = rounded_bits(f, mode, ftz, a, b)
                ok_ = is_nan(f, d) if want is None else d == want
            if not ok_:
                bad += 1
                if bad <= 5:
                    print(f"FAIL  sweep div.{mode}{'.ftz' if ftz else ''}.{t}: {a:#x} / {b:#x} gives {d:#x}")
            if mode in ("approx", "full"):
                note((t, mode, ftz), label, a, b, d)
        form = f"div.{mode}{'.ftz' if ftz else ''}.{t}"
        if bad:
            fail = 1
        print(("ok    " if not bad else "FAIL  ") +
              f"sweep {form}, {label}: {len(triples) - bad} of {len(triples)} results drawn on the "
              f"device are what the section {'allows' if mode in ('approx', 'full') else 'gives'}")
    # The observation.
    for (form, label), (e, a, b, d) in sorted(worst.items(), key=lambda x: (str(x[0][0]), x[0][1])):
        t, mode, ftz = form
        print(f"ok    observed, not a check: div.{mode}{'.ftz' if ftz else ''}.{t}, {label}: the largest error where the "
              f"Notes bound it is {e:.4f} units in the last place at the exact quotient "
              f"({a:#x} / {b:#x} gives {d:#x})")
    return fail


if __name__ == "__main__":
    sys.exit(main())
