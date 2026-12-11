#!/usr/bin/env python3
"""Mixed-precision `fma` on the device (PTX ISA 9.7.5.3).

```
fma{.rnd}{.sat}.cdtype.abtype  d, a, b, c;

.abtype = { .f16, .bf16 };
.cdtype = { .f32 };
.rnd    = { .rn, .rz, .rm, .rp };
```

"Converts input operands a, b and c to .cdtype/.dtype type", `d = convert(a) * convert(b)
+ c`, and "fma.f32.{f16/bf16} computes the product of a and b to infinite precision and
then adds c to this product, again in infinite precision. The resulting value is then
rounded to single precision using the rounding mode specified by .rnd." This runs each of
the sixteen forms of the section on `.f32` (a rounding modifier is required: "no default",
and `ptxas` rejects a form without one) on the local GPU, the module assembled by
`ptxas -O0`, which is the toolchain the model is of, and compares every result with what
the section says. The forms on packed types (PTX 9.4, `sm_107f`) are not known to the
`ptxas` of CUDA 13.2, and the RTX 5090 is `sm_120`: they are not run.

**The reference** is computed here, from the text of the spec and not from the model, with
the exact arithmetic of `scripts/probes/fma.py` (`fma_values`, imported from there, which
takes the formats and the rounding of `scripts/probes/add-float.py`): `a` and `b` are
decoded in their format, half precision (5 bits of exponent, 10 of fraction) or `.bf16` (8
and 7), each number of which keeps its value as a single; `c` is a single; the product and
the sum are exact, and the result is rounded once to single precision in the mode of the
instruction. The rules taken from the spec:

* the rounding modes (Notes): `.rn` to nearest, a tie to the even neighbour; `.rz`, `.rm`,
  `.rp` toward zero, minus infinity, plus infinity. The rest as IEEE 754 has it, as for
  `fma` (9.7.3.6): an overflow, the sign of a zero result, infinities, a NaN for any NaN
  operand, for zero times infinity whatever `c` is, and for an infinite product and an
  infinity of the other sign;
* "By default, subnormal numbers are supported": nothing is flushed, there is no `.ftz`;
* `.sat` "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN, a
  negative result and `-0` give `+0`, a result above 1 gives 1;
* a NaN result: the section does not say which; the model says only that it is a NaN, the
  oracle's choice. What the device gives is printed beside it;
* a constant as `c`: `0f` is its 32 bits; a `0d` or decimal constant is a double, "converted
  to the appropriate floating-point size" (4.5.2), to the nearest single (as in
  `add-float.py`). `a` and `b` are not constants: `ptxas` rejects one.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does, in every form:

* each rounding mode at ties of the exact result and just beside them, in both signs, at 1
  and in a higher binade, the tie made by the product or by `c`;
* products whose low bits decide the rounding of the sum;
* results that are exact, that cancel to zero (the sign of a zero result in each mode, zero
  products with zeros of either sign), that overflow, that are subnormal singles;
* for `.bf16`, where a product can leave the range of single precision: a product above
  the largest single brought back by `c` (a rounded product would be an infinity and the
  result an infinity or a NaN), a product below the smallest subnormal single beside a
  zero and beside 1;
* subnormal operands of each format; infinities; zero times infinity; quiet and signalling
  NaNs of either sign with payloads, in each position;
* `.sat` at 0, 1, below 0, above 1, for `-0`, a NaN and infinities;
* triples of pseudo-random bits from a fixed seed, and triples whose `c` nearly cancels
  the product;

and for six forms (`.f16` with `.rn`, with `.rz` and `.sat`, the example of the section,
and with `.rp`; `.bf16` with `.rm`, with `.rp` and `.sat`, and with `.rn`):

* constants as `c`: `0f`, `0d` and decimal, special values among them;
* registers of `.b16` as `a` and `b` (`.f16`; for `.bf16` it is the only type), of `.b32`
  as `c` and as the destination;
* components of `.v2` and `.v4` registers as `a`, `b` and `c`; one register as both `a` and
  `b`;
* a guard that holds and one that does not, on a register destination;
* the destination as `c`;
* a component of a vector register as destination, the first and the second of a `.v2`, the
  third and the fourth of a `.v4`, without a guard and under a guard that holds and one
  that does not (`docs/deviations.md`, D1), and with `.sat` where it clamps (D2).

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case
is `ok` as long as the device gives what was recorded, and fails when a later toolkit
changes it.

  fma-mixed.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  fma-mixed.py --record   print what the device gives beside what the section says
  fma-mixed.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

_spec = importlib.util.spec_from_file_location("fma_probe", os.path.join(HERE, "fma.py"))
fp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fp)
af = fp.af

af.FMT.update({"f16": (5, 10), "bf16": (8, 7)})
F16, BF16, F32 = af.F("f16"), af.F("bf16"), af.F32
NARROW = {"f16": F16, "bf16": BF16}
ROUNDINGS = ["rn", "rz", "rm", "rp"]
decode, encode, num = af.decode, af.encode, af.num


def exact(f, x):
    """The bits of `x` in the format, if the format holds it exactly; else None."""
    x = Fraction(x)
    if x == 0:
        return 0
    if abs(x) > f.maxf:
        return None
    r = af.round_to(f, x, "rn")
    return encode(f, r) if r[0] == "num" and r[1] == x else None


def fma_bits(rnd, sat, n, a, b, c):
    """The bits the section gives for `a` and `b` of type `n` and the single `c`, or None
    for a NaN."""
    fn = NARROW[n]
    r = fp.fma_values(F32, rnd, False, sat, decode(fn, a), decode(fn, b), decode(F32, c))
    return None if r[0] == "nan" else encode(F32, r)


# --- The cases ------------------------------------------------------------------------------

def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2"): return ("creg", v, comp, vec)
SAME_A = ("same_a",)
k0f, k0d, kdec = af.k0f, af.k0d, af.kdec


def case(n, rnd, sat, a, b, c, dst="reg", guard=None, regs=None):
    """One instruction: `fma.rnd{.sat}.f32.n dst, a, b, c`. `dst` is a register (`reg`), a
    component of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a
    `.v4`), or the register of `c` (`same_c`). `a` and `b` are registers or components
    (`cr`); `b` may be the register of `a` (`SAME_A`); `c` also a constant. `guard` is
    None, True or False. `regs` are the types of the registers of `dst`, `a`, `b` and
    `c`."""
    h = "f16" if n == "f16" else "b16"
    return {"n": n, "rnd": rnd, "sat": sat, "a": a, "b": b, "c": c, "dst": dst, "guard": guard,
            "regs": regs or ("f32", h, h, "f32")}


def mods(k):
    return ".".join(x for x in [k["rnd"], "sat" if k["sat"] else None, "f32", k["n"]] if x)


def operand_bits(k, o):
    if o == SAME_A:
        return operand_bits(k, k["a"])
    if o[0] in ("reg", "creg"):
        return o[1]
    return af.const_bits("f32", o[1])


def name(k):
    def op(o, w):
        if o == SAME_A:
            return "a"
        if o[0] == "reg":
            return f"{o[1]:#0{w // 4 + 2}x}"
        if o[0] == "creg":
            return f"{o[1]:#0{w // 4 + 2}x} in .{o[2]} of a .{o[3]}"
        return f"const {o[1][1]}"

    where = {"reg": "", "same_c": " to c"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    default = case(k["n"], None, False, None, None, None)["regs"]
    types = "" if k["regs"] == default else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"fma.{mods(k)} {op(k['a'], 16)} * {op(k['b'], 16)} + {op(k['c'], 32)}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other components of a
# vector register.
BEFORE = 0x0D0C0B0A
OTHER = {16: 0x1111, 32: 0x11111111}


def before(k):
    return operand_bits(k, k["c"]) if k["dst"] == "same_c" else BEFORE


def spec(k):
    """The result the section gives: the bits, or None for a NaN."""
    if k["guard"] is False:
        return before(k)
    return fma_bits(k["rnd"], k["sat"], k["n"], operand_bits(k, k["a"]), operand_bits(k, k["b"]),
                    operand_bits(k, k["c"]))


def agrees(want, got):
    return af.is_nan(F32, got) if want is None else got == want


def show(want):
    return "a NaN" if want is None else f"{want:#010x}"


def triples(n):
    """The triples of operands every form with the 16-bit type `n` is run with, as bits."""
    fn = NARROW[n]
    two = Fraction(2)
    half = two ** -24                       # half the distance between 1 and the next single
    ulp = two ** -fn.m                      # the distance between 1 and the next number of n
    out = []

    def bits(b):
        return ("bits", b)

    def add(a, b, c):
        """`a` and `b` in the format of `n` and `c` a single, as numbers or as bits; left out
        where a format does not hold a number."""
        ab = exact(fn, a) if not isinstance(a, tuple) else a[1]
        bb = exact(fn, b) if not isinstance(b, tuple) else b[1]
        cb = exact(F32, c) if not isinstance(c, tuple) else c[1]
        if ab is not None and bb is not None and cb is not None:
            out.append((ab, bb, cb))

    for s in (1, -1):
        inf_n = fn.inf | (fn.sign if s < 0 else 0)
        inf_f = F32.inf | (F32.sign if s < 0 else 0)
        # Ties at 1 made by c: the even one below; beside it. Made by the product: a tie
        # from 1, and one from the next number, whose even neighbour is above.
        add(1, s, s * half)
        add(1, s, s * half * Fraction(9, 8))
        add(1, s, s * half * Fraction(7, 8))
        add(two ** -12, s * two ** -12, s)
        add(two ** -12, s * two ** -12, s * (1 + 2 * half))
        add(two ** -12, s * two ** -12 * Fraction(3, 2), s)
        add(-two ** -12, s * two ** -13, s)
        # A tie between 1 and the number below it, from a product of the other sign.
        add(two ** -13, -s * two ** -13, s)
        # Products whose low bits the sum keeps in part: their last bits decide.
        add(1 + ulp, s * (1 + ulp), s * two ** 12)
        add(1 + ulp, s * (1 + ulp), -s * two ** 12)
        add(1 + 3 * ulp, s * (1 + 5 * ulp), s * two ** 10)
        add(1 + ulp, s * (1 + ulp), -s)
        add(1 + ulp, s * (1 - ulp / 2), -s)
        # Ties in a higher binade: 3072 and half its last place, beside it.
        add(s * 3, two ** 10, s * two ** -13)
        add(s * 3, two ** 10, s * 3 * two ** -14)
        add(s * 3, two ** 10, -s * two ** -13)
        # Exact results.
        add(s * 3, 2, 1)
        add(s * Fraction(1, 2), Fraction(1, 4), Fraction(1, 8))
        add(s * Fraction(3, 2), Fraction(5, 2), -Fraction(3, 4))
        # Cancellation to zero.
        add(s * 3, 2, -s * 6)
        add(s * fn.maxf, 1, -s * fn.maxf)
        add(s * fn.minsub, 1, -s * fn.minsub)
        add(s * fn.minnorm, Fraction(1, 2), -s * fn.minnorm / 2)
        add(s * (1 + ulp), 1 - ulp, -s * (1 - ulp * ulp))
        # Zero products, with zeros of either sign and with numbers as c.
        add(0, s, 0)
        add(0, s, bits(F32.sign))
        add(bits(fn.sign), s, 0)
        add(bits(fn.sign), s, bits(F32.sign))
        add(0, s * 5, -3)
        add(s, bits(fn.sign), F32.minsub)
        add(s * fn.minsub, 0, bits(F32.sign))
        # Overflow: by c at the largest single (`.f16`, whose products stay below 2^32), and
        # by the product (`.bf16`): an infinity or the largest single by mode; a product
        # above the largest single brought back by c.
        add(s * fn.maxf, fn.maxf, s * F32.maxf)
        add(s * fn.maxf, 1, s * F32.maxf)
        add(s * fn.maxf, 2, 0)
        add(s * two ** 127, 2, 0)
        add(s * two ** 127, 2, -s * F32.maxf)
        add(s * two ** 64, two ** 64, -s * F32.maxf)
        add(s * fn.maxf, fn.maxf, -s * F32.maxf)
        add(s * two ** 127, 2, -s * two ** 127)
        # Subnormal results: exact, at a tie of the smallest subnormal single, and products
        # below it, beside a zero and beside 1.
        add(s * two ** -63, two ** -64, 0)
        add(s * two ** -70, two ** -70, 0)
        add(s * 3 * two ** -75, two ** -75, 0)
        add(s * 5 * two ** -76, two ** -75, 0)
        add(s * fn.minsub, fn.minsub, 0)
        add(s * fn.minsub, fn.minsub, bits(F32.sign))
        add(s * fn.minsub, fn.minsub, s)
        add(s * fn.minsub, fn.minsub, -s)
        add(s * fn.minsub, fn.minsub, s * F32.minsub)
        add(s * fn.minsub, 1, -s * (fn.minsub - F32.minsub))
        add(s * fn.minnorm, fn.minnorm, -s * F32.minnorm)
        add(0, s, s * F32.minsub)
        add(1, s * F32.minnorm / 2 if fn is BF16 else s * fn.minsub, s * (F32.minnorm - F32.minsub))
        # Subnormal operands in each position.
        add(s * fn.minsub, 1, 0)
        add(s * fn.minsub, fn.maxf, 0)
        add(s * (fn.minnorm - fn.minsub), 2, 0)
        add(1, 1, s * F32.minsub)
        add(s * fn.minsub, 1, s * F32.minsub)
        add(s * fn.minsub, two ** fn.m, -s * fn.minnorm)
        # Infinities: of one sign, of opposite signs, beside a product that overflows.
        add(bits(inf_n), 1, 1)
        add(bits(inf_n), -1, 5)
        add(2, bits(inf_n), bits(inf_f))
        add(bits(inf_n), 1, bits(inf_f ^ F32.sign))
        add(bits(inf_n), -1, bits(inf_f))
        add(s * fn.maxf, 2, bits(inf_f ^ F32.sign))
        add(1, 1, bits(inf_f))
        add(s * fn.minsub, bits(fn.inf), 0)
        add(bits(inf_n), bits(fn.inf | fn.sign), 1)
        # Zero times infinity, with a NaN, a number, an infinity and a zero as c.
        add(0, bits(inf_n), 1)
        add(bits(inf_n), 0, bits(F32.inf | (1 << 22)))
        add(bits(fn.sign), bits(inf_n), bits(F32.inf))
        add(bits(inf_n), bits(fn.sign), s * F32.maxf)
        add(0, bits(inf_n ^ fn.sign), bits(F32.sign))
    # For `.sat`: 1 exactly, above 1, below 0, between, -0, just below 1, a tiny number.
    add(Fraction(1, 2), 1, Fraction(1, 2))
    add(Fraction(3, 4), 1, Fraction(3, 4))
    add(-Fraction(1, 2), 1, Fraction(1, 4))
    add(Fraction(1, 4), 1, Fraction(1, 8))
    add(bits(fn.sign), 1, bits(F32.sign))
    add(Fraction(1, 2), 2, -two ** -26)
    add(Fraction(1, 2), 2, -two ** -24)
    add(fn.minsub, 1, 0)
    add(2, 2, -3)
    # NaNs: quiet and signalling, of either sign, with payloads, in each position.
    qn = fn.inf | (1 << (fn.m - 1))
    qf = F32.inf | (1 << 22)
    nans_n = [qn, qn | fn.sign, qn | 0x15, qn | fn.sign | 0x2a, fn.inf | 1, fn.inf | fn.sign | 0x13,
              fn.inf | (1 << (fn.m - 2)), (fn.inf | (1 << fn.m) - 1) | fn.sign]
    nans_f = [qf, qf | F32.sign, qf | 0x12345, F32.inf | 1, F32.inf | F32.sign | 0x2a5,
              (F32.inf | (1 << 23) - 1) | F32.sign]
    one_n, one_f = exact(fn, 1), num(F32, 1)
    for i, x in enumerate(nans_n):
        y = nans_f[i % len(nans_f)]
        out += [(x, one_n, one_f), (exact(fn, -2), x, one_f), (x, fn.inf, 0), (0, x, y),
                (x, nans_n[(i + 1) % len(nans_n)], y)]
    for y in nans_f:
        out += [(one_n, one_n, y), (fn.inf, 0, y), (exact(fn, -2), fn.inf | fn.sign, y)]
    # Triples of pseudo-random bits; products of pseudo-random numbers with c the negated
    # product rounded to nearest, or a single near it.
    rng = random.Random(9753 + fn.e)
    for _ in range(40):
        out.append((rng.getrandbits(16), rng.getrandbits(16), rng.getrandbits(32)))

    def finite():
        while True:
            x = rng.getrandbits(16)
            v = decode(fn, x)
            if v[0] == "num" and Fraction(2) ** -60 < abs(v[1]) < Fraction(2) ** 60:
                return x

    for i in range(40):
        a, b = finite(), finite()
        p = af.round_to(F32, decode(fn, a)[1] * decode(fn, b)[1], "rn")
        c = (encode(F32, p) ^ F32.sign) if p[0] == "num" else 0
        if i % 2:
            c = (c + rng.choice([-3, -1, 1, 2, rng.getrandbits(6)])) & 0xffffffff
        if (c >> 23) & 0xff == 0xff:
            c = 0
        out.append((a, b, c))
    return list(dict.fromkeys(out))


def forms():
    """The sixteen forms on `.f32`: (16-bit type, rounding modifier, sat)."""
    return [(n, rnd, sat) for n in ("f16", "bf16") for rnd in ROUNDINGS for sat in (False, True)]


CASES = []
TRIPLES = {n: triples(n) for n in NARROW}
for n, rnd, sat in forms():
    for a, b, c in TRIPLES[n]:
        CASES.append(case(n, rnd, sat, r(a), r(b), r(c)))

# Operands and destinations, for six forms.
ONE32 = 0x3f800000
for n, rnd, sat in [("f16", "rn", False), ("f16", "rz", True), ("f16", "rp", False),
                    ("bf16", "rm", False), ("bf16", "rp", True), ("bf16", "rn", False)]:
    K = dict(n=n, rnd=rnd, sat=sat)
    fn = NARROW[n]
    x, w, y = exact(fn, Fraction(3, 2)), exact(fn, Fraction(-1, 4)), num(F32, Fraction(5, 2))
    seven = exact(fn, 7)
    h = "f16" if n == "f16" else "b16"
    # Constants as `c`.
    for c in [k0f(ONE32), k0f(0x7fc12345), k0f(0xff800000), k0f(0x00000003), k0f(0x80000000),
              kdec("1.5"), kdec("0.1"), kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123),
              k0d(0x47efffffefffffff), k0d(0x3810000000000000), k0d(0xfff0000000000000)]:
        CASES.append(case(a=r(seven), b=r(x), c=c, **K))
    # Registers of the bit-size types.
    for regs in ([("f32", "b16", "b16", "f32"), ("f32", "f16", "b16", "f32")] if n == "f16" else []) + \
            [("b32", h, h, "f32"), ("f32", h, h, "b32"), ("b32", "b16", "b16", "b32")]:
        CASES.append(case(a=r(x), b=r(w), c=r(y), regs=regs, **K))
    # Components as sources; one register as both factors.
    CASES += [case(a=cr(x, "x"), b=cr(w, "y"), c=cr(y, "y"), **K), case(a=cr(x, "y"), b=r(w), c=r(y), **K),
              case(a=r(x), b=cr(w, "x"), c=cr(y, "x"), **K),
              case(a=cr(x, "z", "v4"), b=cr(w, "w", "v4"), c=cr(y, "w", "v4"), **K),
              case(a=cr(x, "w", "v4"), b=cr(w, "z", "v4"), c=cr(y, "z", "v4"), regs=("f32", "b16", "b16", "b32"), **K),
              case(a=r(x), b=SAME_A, c=r(y), **K), case(a=r(w), b=SAME_A, c=r(y), **K)]
    # Guards on a register destination, the destination as `c`.
    CASES += [case(a=r(x), b=r(w), c=r(y), guard=True, **K), case(a=r(x), b=r(w), c=r(y), guard=False, **K),
              case(a=r(x), b=r(w), c=r(y), dst="same_c", **K),
              case(a=r(x), b=r(w), c=r(y), dst="same_c", guard=True, **K),
              case(a=r(x), b=r(w), c=r(y), dst="same_c", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard.
    for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
        CASES += [case(a=r(x), b=r(w), c=r(y), dst=d, **K), case(a=r(x), b=r(w), c=r(y), dst=d, guard=True, **K),
                  case(a=r(x), b=r(w), c=r(y), dst=d, guard=False, **K)]
    CASES.append(case(a=r(x), b=r(w), c=r(y), dst="comp:y", regs=("b32", h, h, "f32"), **K))
    if sat:
        # Where `.sat` clamps, to a component: above 1, below 0, -0, a NaN from zero times
        # infinity and from a NaN operand, an infinity; and within the range.
        one = exact(fn, 1)
        for a, b, c in [(exact(fn, Fraction(3, 4)), one, num(F32, Fraction(3, 4))),
                        (exact(fn, Fraction(-1, 2)), one, num(F32, Fraction(1, 4))),
                        (fn.sign, one, F32.sign), (fn.inf, one, F32.inf | F32.sign),
                        (fn.inf | (1 << (fn.m - 1)), one, ONE32), (0, fn.inf, ONE32),
                        (fn.inf | fn.sign, one, ONE32), (exact(fn, 2), one, 0x7f7fffff),
                        (exact(fn, Fraction(1, 4)), one, num(F32, Fraction(1, 8))), (1, one, 4),
                        (exact(fn, Fraction(1, 2)), one, num(F32, Fraction(1, 2)))]:
            for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
                CASES.append(case(a=r(a), b=r(b), c=r(c), dst=d, **K))
                CASES.append(case(a=r(a), b=r(b), c=r(c), dst=d, guard=True, **K))
# The example of the section, `fma.rz.sat.f32.f16 fd, ha, hb, fc`, is among the forms above.

# A case is there once: the lists above meet.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. Observed on 2026-12-11 with CUDA 13.2, with `ptxas -O0`
    and with `-O3`, for every case of the kind:

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`OTHER`), for both
      16-bit types and every form tried. The first component keeps its value;
    * D2: `fma.rz.sat.f32.f16` and `fma.rp.sat.f32.bf16` with a component of a vector
      register as destination and no guard do not clamp: the result is that of the same
      form without `.sat`, for the first, the second, the third and the fourth component,
      above 1, below 0, `-0`, an infinity and a NaN (`0x7fffffff`, the device's NaN).
      Within the range the result is the same either way. Under a guard that holds the
      result is clamped."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return OTHER[32], "D1"
    if k["sat"] and comp and k["guard"] is None:
        plain = spec(dict(k, sat=False))
        return (0x7fffffff if plain is None else plain), "D2"
    return None


# --- The device ------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a
    component the three other components of its vector register (a `.v2` has one)."""
    regs32 = sorted({t for k in cases for t in (k["regs"][0], k["regs"][3])})
    regs16 = sorted({t for k in cases for t in (k["regs"][1], k["regs"][2])})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o32;"]
    for t in regs32:
        lines += [f" .reg .{t} %d_{t}, %c_{t};", f" .reg .v2 .{t} %v_{t}, %vc_{t};",
                  f" .reg .v4 .{t} %w_{t}, %wc_{t};"]
    for t in regs16:
        lines += [f" .reg .{t} %a_{t}, %b_{t};", f" .reg .v2 .{t} %va_{t}, %vb_{t};",
                  f" .reg .v4 .{t} %wa_{t}, %wb_{t};"]
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(o, which, rt, w):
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
        rd, ra, rb, rc = k["regs"]
        a = source(k["a"], "a", ra, 16)
        b = a if k["b"] == SAME_A else source(k["b"], "b", rb, 16)
        c = source(k["c"], "c", rc, 32)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] == "same_c":
            dst = c
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b32 {dst}, {BEFORE};")
        else:
            kind, comp = k["dst"].split(":")
            vec = f"%v_{rd}" if kind == "comp" else f"%w_{rd}"
            comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
            others = [f"{vec}.{x}" for x in comps if x != comp]
            for o in others:
                body.append(f" mov.b32 {o}, {OTHER[32]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b32 {dst}, {BEFORE};")
        body.append(f" {guard}fma.{mods(k)} {dst}, {a}, {b}, {c};")
        body.append(f" mov.b32 %o32, {dst}; st.global.b32 [%buf+OUT+{32 * i}], %o32;")
        for j, o in enumerate(others):
            body.append(f" mov.b32 %o32, {o}; st.global.b32 [%buf+OUT+{32 * i + 8 * (j + 1)}], %o32;")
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
        vals = struct.unpack_from("<QQQQ", data, out + 32 * i)
        got.append((vals[0] & 0xffffffff, [v & 0xffffffff for v in vals[1:]]))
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
        return all(o == OTHER[32] for o in others[:n])
    return True


def check_reference():
    """A check of the code of the reference, not a reference for it: the conversion of
    every 16-bit operand of each format to a single against the host (`struct`'s half
    precision; `.bf16` as the upper half of a single), and `fma.rn` of two of them and a
    single against the host's double arithmetic rounded to single, where the double result
    is exact (the product of two 16-bit numbers always is in a double)."""
    bad = total = 0
    host = {"f16": lambda h: struct.unpack("<e", struct.pack("<H", h))[0],
            "bf16": lambda h: struct.unpack("<f", struct.pack("<I", h << 16))[0]}
    for h in range(1 << 16):
        for n in NARROW:
            ref = struct.unpack("<f", struct.pack("<f", host[n](h)))[0]
            total += 1
            v = decode(NARROW[n], h)
            want = af.encode(F32, v) if v[0] != "nan" else None
            got = struct.unpack("<I", struct.pack("<f", ref))[0]
            if (want is None) != (ref != ref) or (want is not None and want != got):
                bad += 1
    rng = random.Random(20261211)
    for i in range(20000):
        n = "f16" if i % 2 else "bf16"
        a, b, c = rng.getrandbits(16), rng.getrandbits(16), rng.getrandbits(32)
        if i % 4 < 2:
            # Narrow the exponents, so that most sums are exact in a double.
            a, b = a & 0xbfff | 0x3800 if n == "f16" else a & 0xbfff | 0x3f00, \
                b & 0xbfff | 0x3800 if n == "f16" else b & 0xbfff | 0x3f00
            c = c & 0xbfffffff | 0x3f000000
        x, y, z = host[n](a), host[n](b), struct.unpack("<f", struct.pack("<I", c))[0]
        want = fma_bits("rn", False, n, a, b, c)
        if any(v != v or v in (float("inf"), float("-inf")) for v in (x, y, z)):
            continue
        d = x * y + z
        if Fraction(x) * Fraction(y) + Fraction(z) != Fraction(d) if d == d and abs(d) != float("inf") else True:
            continue                        # the double is not exact: left out
        total += 1
        try:
            got = struct.unpack("<I", struct.pack("<f", d))[0]
        except OverflowError:
            got = 0x7f800000 if d > 0 else 0xff800000
        if d == 0:
            continue                        # the sign of a zero: left to the cases
        bad += want != got
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host on {total - bad} of {total} conversions and fmas")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen, nans, others_nan = 0, set(), {}, 0
    if not record:
        fail = check_reference()
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(want, d) and kept_others(k, others)
        if want is None and good:
            nans[d] = nans.get(d, 0) + 1
        elif want is not None and af.is_nan(F32, d):
            others_nan = others_nan + 1
        nan_note = f"   (the device's NaN: {d:#x})" if want is None else ""
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{nan_note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    if not record:
        # A summary, as a line of its own: `ok` where every case was, `FAIL` otherwise.
        print(("ok    " if not fail else "FAIL  ") + f"{len(seen)} cases; the NaN results of the device "
              "where the section gives a NaN: " +
              ", ".join(f"{v:#x} ({c} times)" for v, c in sorted(nans.items())) +
              f"; NaNs where it gives a number (D2): {others_nan}")
    return fail


if __name__ == "__main__":
    sys.exit(main())
