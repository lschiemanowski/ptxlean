#!/usr/bin/env python3
"""`sqrt` on the device (PTX ISA 9.7.3.15).

```
sqrt.approx{.ftz}.f32  d, a; // fast, approximate square root
sqrt.rnd{.ftz}.f32     d, a; // IEEE 754 compliant rounding
sqrt.rnd.f64           d, a; // IEEE 754 compliant rounding

.rnd = { .rn, .rz, .rm, .rp };
```

"Compute sqrt(a) and store the result in d." This runs each of the 14 forms of the section on
the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is of,
and compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model, in
exact arithmetic. An operand is decoded into a `Fraction` (or a zero with its sign, an
infinity, a NaN) by the helpers of `scripts/probes/add-float.py`. The root of a positive
number `x` is rounded directly, without a stand-in: the binade of the root is
`floor(floor(log2 x) / 2)`, the distance `q` between neighbours there is known, the
neighbour toward zero is `isqrt(floor(x / q^2)) * q` (`math.isqrt`, exact), the root is that
neighbour exactly if its square is `x`, and it is above the midpoint between the
neighbours exactly if `4 x / q^2 > (2 n + 1)^2`. That is a different computation from the
core's (`FloatFormat.sqrtStandIn`), which rounds a rational near the root. A check of this
code against the host comes first (`check_reference`: double and single precision to
nearest against the host's `math.sqrt` and a rounding of it, on the operands of the probe and
20,000 more). The rules taken from the spec:

* the rounding modes (the section's table): `.rn` to nearest, a tie to even (a root of a
  number of the format is never a tie); `.rz` toward zero; `.rm` toward minus infinity;
  `.rp` toward plus infinity. A root of a number of the format is neither beyond the
  largest number nor subnormal;
* the table of the section: `-Inf` gives a NaN, a negative normal number a NaN, `-0` gives
  `-0`, `+0` gives `+0`, `+Inf` gives `+Inf`, a NaN a NaN. A negative subnormal number
  has no row; it is a negative number, and IEEE 754 gives a NaN (the model too);
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": a subnormal
  operand is a zero of its sign, whose root is that zero;
* `sqrt.approx.f32`: "The maximum relative error over the entire positive finite
  floating-point range is 2^-23" (the HTML of the spec has `2<sup>-23</sup>`). A result is
  allowed if it is positive and `|r - sqrt(x)| <= 2^-23 * sqrt(x)`, tested exactly as
  `(1 - 2^-23)^2 x <= r^2 <= (1 + 2^-23)^2 x`; the special operands follow the table. The
  largest relative error seen is printed, in units of 2^-23, computed against the exact
  root (`math.isqrt` of the operand scaled by 4^200);
* a NaN result: "Single-precision instructions return an unspecified NaN", and "NaN
  payloads are supported for double-precision instructions" (9.7.3); the model says only
  that the result is a NaN. So a NaN result must be some NaN of the format; what the
  device gives is printed beside it;
* a constant: `0f` and `0d` are the bits they spell; a decimal constant is a double; a
  double constant "is converted to the appropriate floating-point size" (4.5.2), to the
  nearest single for `.f32`.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does,
in every form:

* perfect squares, and operands whose root is just below or above a number of the format
  (the numbers of the format next to the square of a number of the format) or a midpoint
  between two (next to the square of a midpoint), around 1, at the edges of a binade, in a
  high and a low binade;
* the smallest and the largest number, the smallest normal number, subnormal operands, with
  `.ftz` and without;
* both zeros, both infinities, negative numbers (normal, subnormal, the largest);
* quiet and signalling NaNs of either sign, with payloads;
* operands of pseudo-random bits from a fixed seed;

and for some forms of each type:

* constants: `0f` and `0d` constants of special values, decimal ones, a double constant that
  is not a single (0.1) for `.f32`;
* registers of the bit-size type of the size as the source and as the destination;
* components of vector registers as the source (`.v2` and `.v4`);
* a guard that holds and one that does not, on a register destination, also where the
  destination is the source;
* a component of a vector register as destination: the first and the second of a `.v2`,
  the third and the fourth of a `.v4` for `.f32`, without a guard, with a guard that holds
  and with one that does not (`docs/deviations.md`, D1); not for `sqrt.{rz,rm,rp}.f64`,
  where `ptxas` takes no component, as destination or as source.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component through
a scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not
know its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant in `sqrt.rnd.f64`. The section has no such operand; the device's result is
recorded, and the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes
it.

The approximate form is also run on every one of the 2^32 operands by
`scripts/probes/sqrt-exhaustive.c`, a program run by hand (it takes minutes); this probe has
the operands above, in every operand kind.

  sqrt.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  sqrt.py --record   print what the device gives beside what the section says
  sqrt.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, math, os, random, re, struct, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F32, F64 = af.F32, af.F64
decode, encode, num, floor_log2, flush = af.decode, af.encode, af.num, af.floor_log2, af.flush
const_bits, is_nan = af.const_bits, af.is_nan
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec
ROUNDINGS = ["rn", "rz", "rm", "rp"]
BOUND = Fraction(1, 2 ** 23)


# --- The reference ----------------------------------------------------------------------------

def root_round(f, x, mode):
    """The square root of the positive Fraction `x`, rounded once to the format in the mode:
    ('num', q). Exact: integer square roots only."""
    e = max(floor_log2(x) // 2, f.emin)      # the binade of the root (or the lowest)
    q = Fraction(2) ** (e - f.m)             # the distance between neighbours there
    s = x / (q * q)
    n = math.isqrt(s.numerator // s.denominator)   # floor(sqrt(x) / q)
    exact = n * n == s
    above_half = 4 * s > (2 * n + 1) ** 2         # sqrt(x)/q > n + 1/2 (never equal)
    if exact:
        k = n
    elif mode == "rn":
        k = n + 1 if above_half else n
    elif mode in ("rz", "rm"):
        k = n
    else:
        k = n + 1
    v = k * q
    assert 0 < v <= f.maxf
    return ("num", v)


def sqrt_values(f, mode, ftz, a):
    """What the section gives for a decoded operand of a rounded form: a decoded value, or
    ('nan',)."""
    if ftz:
        a = flush(f, a)
    if a[0] == "nan":
        return ("nan",)
    if a[0] == "inf":
        return ("nan",) if a[1] else a
    if a[0] == "zero":
        return a
    if a[1] < 0:
        return ("nan",)
    return root_round(f, a[1], mode)


def sqrt_bits(f, mode, ftz, a):
    """The bits the section gives for the bits of the operand, or None for a NaN."""
    v = sqrt_values(f, mode, ftz, decode(f, a))
    return None if v[0] == "nan" else encode(f, v)


def approx_allows(ftz, a, got):
    """`got` is a result `sqrt.approx{.ftz}.f32` may give for the bits `a`."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] == "nan":
        return y[0] == "nan"
    if x[0] == "inf":
        return y[0] == "nan" if x[1] else y == ("inf", False)
    if x[0] == "zero":
        return y == x
    if x[1] < 0:
        return y[0] == "nan"
    if y[0] != "num" or y[1] <= 0:
        return False
    return (1 - BOUND) ** 2 * x[1] <= y[1] ** 2 <= (1 + BOUND) ** 2 * x[1]


def rel_error(a, got, ftz):
    """|r - sqrt(x)| / sqrt(x) in units of 2^-23, as a float, for a positive operand and a
    positive finite result; None otherwise. The root is `isqrt(x * 4^200) / 2^200`, which is
    within 2^-200 of it."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] != "num" or x[1] <= 0 or y[0] != "num":
        return None
    s = x[1] * 4 ** 200
    root = Fraction(math.isqrt(s.numerator // s.denominator), 2 ** 200)
    return float(abs(y[1] - root) / root / BOUND)


# --- The cases ---------------------------------------------------------------------------------

def case(t, mode, ftz, a, dst="reg", guard=None, regs=None):
    """One instruction: `sqrt.mode{.ftz}.t dst, a`; `mode` is `approx` or a rounding
    modifier. `dst` is a register (`reg`), a component of a vector register (`comp:x`,
    `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a `.v4`), or the register of `a` (`same`).
    `a` is a register, a component (`cr`) or a constant. `guard` is None, True or False.
    `regs` are the types of the registers of `dst` and `a`."""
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
    return f"sqrt.{mods(k)} {op}{where}{g}{types}"


BEFORE = af.BEFORE
OTHER = af.OTHER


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
    b = sqrt_bits(fmt(k["t"]), k["mode"], k["ftz"], operand_bits(k, k["a"]))
    return ("nan",) if b is None else ("bits", b)


def agrees(k, want, got):
    if want[0] == "bits":
        return got == want[1]
    if want[0] == "nan":
        return is_nan(fmt(k["t"]), got)
    return approx_allows(k["ftz"], operand_bits(k, k["a"]), got)


def show(want):
    return {"bits": lambda: f"{want[1]:#x}", "nan": lambda: "a NaN",
            "approx": lambda: "a result within 2^-23"}[want[0]]()


def operands(f):
    """The operands every form of a type is run with, as bits."""
    n = lambda x: num(f, x)
    two = Fraction(2)
    u = two ** -f.m                      # the distance between 1 and the next number
    out = []

    def near(y):
        """The numbers of the format just below and just above `y`, a positive Fraction,
        and `y` itself if it is one."""
        e = max(floor_log2(y), f.emin)
        q = two ** (e - f.m)
        lo = (y / q).numerator // (y / q).denominator * q
        res = [lo, lo + q] if lo != y else [lo - (q if y > two ** e else q / 2), lo, lo + q]
        return [n(v) for v in res if 0 < v <= f.maxf]

    # Perfect squares: of small integers, of powers of two, of the largest odd integers whose
    # square the format holds, of 1 + u.
    for y in [1, 2, 3, 5, 7, 1 + u * 2 ** ((f.m + 1) // 2), Fraction(1, 2), Fraction(3, 4)]:
        out.append(n(Fraction(y) ** 2))
    half_bits = f.p // 2
    out += [n(Fraction(2 ** half_bits - 1) ** 2), n(Fraction(2 ** (half_bits - 1) + 1) ** 2)]
    for k in [-60, -2, 0, 2, 60]:
        out.append(n(two ** (2 * k)))
    # Operands whose root is just below or above a number of the format: the numbers next to
    # the square of a number of the format; or just below or above a midpoint between two:
    # next to the square of a midpoint. Around 1, at the top of a binade, high and low.
    for y in [1 + u, 1 + 3 * u, 2 - u, 1 + u / 2, 1 + 5 * u / 2, 2 - u / 2, Fraction(3, 2) + u / 2,
              Fraction(5, 4) * two ** 30, (1 + 7 * u / 2) * two ** -40, (2 - 3 * u / 2) * two ** 50]:
        out += near(y * y)
    # Next to a power of four, whose root is a power of two: the binade of the root changes.
    for k in [0, 1, -3]:
        out += near(two ** (2 * k))
        out += near(two ** (2 * k + 1))
    # The ends of the format: the smallest number (subnormal), the largest subnormal number,
    # the smallest normal number, the largest number, the square of the largest number's root.
    out += [1, 3, (1 << f.m) - 1, 1 << f.m, (1 << f.m) + 1, n(f.maxf), n(f.maxf) - 1,
            n(f.minsub * 4), n(f.minsub * 2 ** (f.m - 1))]
    # Negative numbers: normal, subnormal, the largest; both zeros; both infinities.
    for x in [n(-1), n(-2), n(-f.maxf), n(-f.minnorm), f.sign | 1, f.sign | ((1 << f.m) - 1),
              0, f.sign, f.inf, f.inf | f.sign]:
        out.append(x)
    # NaNs: quiet and signalling, of either sign, with payloads.
    q = f.inf | (1 << (f.m - 1))
    out += [q, q | f.sign, q | 0x12345, q | f.sign | 0x2a5, f.inf | 1, f.inf | f.sign | 0x12345,
            f.inf | (1 << (f.m - 2)), (f.inf | (1 << f.m) - 1) | f.sign]
    # Pseudo-random bits; most of them positive.
    rng = random.Random(97315 + f.w)
    for i in range(60):
        x = rng.getrandbits(f.w)
        out.append(x & (f.sign - 1) if i % 4 else x)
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
                     ("f32", "rp", True), ("f64", "rn", False), ("f64", "rm", False)]:
    K = dict(t=t, mode=mode, ftz=ftz)
    f = fmt(t)
    x = num(f, 2)
    bits_reg = f"b{width(t)}"
    # Constants.
    if t == "f32":
        consts = [k0f(0x40800000), k0f(0x40000000), k0f(0x7fc12345), k0f(0xff800000), k0f(0x7f800000),
                  k0f(0x00000003), k0f(0x80000000), k0f(0xbf800000), kdec("2.25"), kdec("0.1"),
                  kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123), k0d(0x4010000000000000)]
    else:
        consts = [k0d(0x4010000000000000), k0d(0x4000000000000000), k0d(0x7ff8000000012345),
                  k0d(0xfff0000000000000), k0d(0x0000000000000003), k0d(0x8000000000000000),
                  kdec("2.25"), kdec("0.1"), kdec("-2.75")]
    CASES += [case(a=c, **K) for c in consts]
    # Registers of the bit-size type.
    for regs in [(bits_reg, t), (t, bits_reg), (bits_reg, bits_reg)]:
        CASES.append(case(a=r(x), regs=regs, **K))
    # Components as the source; `ptxas` takes none in `sqrt.{rz,rm,rp}.f64`.
    comps = t == "f32" or mode == "rn"
    if comps:
        CASES += [case(a=cr(x, "x"), **K), case(a=cr(x, "y"), **K)]
    if t == "f32":
        CASES += [case(a=cr(x, "z", "v4"), **K), case(a=cr(x, "w", "v4"), **K)]
    # Guards on a register destination; the destination as the source.
    CASES += [case(a=r(x), guard=True, **K), case(a=r(x), guard=False, **K),
              case(a=r(x), dst="same", **K), case(a=r(x), dst="same", guard=True, **K),
              case(a=r(x), dst="same", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with a NaN
    # result too.
    for d in (["comp:x", "comp:y"] if comps else []) + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), dst=d, **K), case(a=r(x), dst=d, guard=True, **K),
                  case(a=r(x), dst=d, guard=False, **K), case(a=r(num(f, -1)), dst=d, **K)]
# The examples of the section: `sqrt.approx.ftz.f32 r,x;`, `sqrt.rn.ftz.f32 r,x;`,
# `sqrt.rn.f64 r,x;`: in the forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`OTHER`). The first
      component keeps its value."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return OTHER[width(k["t"])], "D1"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `sqrt.rnd.f64`. The model does not define it (`STRICTER`); the device's reading is recorded.
STRICT_CASES = [case("f64", m, False, k0f(c)) for m in ROUNDINGS for c in [0x40800000, 0x7f800000]]


# --- The device --------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a component
    the other components of its vector register."""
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
            comps = ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]
            for c in comps:
                if c != comp:
                    body.append(f" mov.b{w} {v}.{c}, {OTHER[w]};")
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
            comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
            others = [f"{vec}.{c}" for c in comps if c != comp]
            for o in others:
                body.append(f" mov.b{w} {o}, {OTHER[w]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}sqrt.{mods(k)} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "sqrt.ptx"), os.path.join(TMP, "sqrt.o")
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
    """Every case with what the device gives: the destination, and the other components of
    the vector register where the destination is a component."""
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
    """A check of the code of the reference, not a reference for it: to nearest, against the
    host's `math.sqrt` (IEEE 754 binary64, correctly rounded) for double precision, and for
    single precision against `math.sqrt` rounded to a single, which is the correctly rounded
    root as well (a double has more than twice the bits of a single plus two); on the operands
    of the probe and 20,000 more of pseudo-random bits for each. The other modes have no such
    counterpart on the host; the device checks them."""
    rng = random.Random(20261208)
    as_d = lambda b: struct.unpack("<d", struct.pack("<Q", b))[0]
    d_bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
    as_s = lambda b: struct.unpack("<f", struct.pack("<I", b))[0]
    s_bits = lambda x: struct.unpack("<I", struct.pack("<f", x))[0]
    bad, total = 0, 0
    for f, ops, host in [(F64, O64, lambda b: d_bits(math.sqrt(as_d(b)))),
                         (F32, O32, lambda b: s_bits(math.sqrt(as_s(b))))]:
        for a in ops + [rng.getrandbits(f.w) & (f.sign - 1) for _ in range(20000)]:
            v = decode(f, a)
            if v[0] != "num" or v[1] <= 0:
                continue
            total += 1
            if sqrt_bits(f, "rn", False, a) != host(a):
                bad += 1
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's square root on {total - bad} of {total} operands")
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
            e = rel_error(operand_bits(k, k["a"]), d, k["ftz"])
            note = f"   (the device gives {d:#x}" + ("" if e is None else f", relative error {e:.4f} * 2^-23") + ")"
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
        print(f"ok    an observation: the largest relative error of sqrt.approx{'.ftz' if ftz else ''}.f32 "
              f"among these cases is {e:.4f} * 2^-23 ({n})")
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for k, (d, _) in observe(STRICT_CASES, opt):
        n, reading = name(k), spec(k)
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
