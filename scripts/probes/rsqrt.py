#!/usr/bin/env python3
"""`rsqrt` on the device (PTX ISA 9.7.3.16).

```
rsqrt.approx{.ftz}.f32  d, a;
rsqrt.approx.f64        d, a;
```

"Compute 1/sqrt(a) and store the result in d." This runs each of the three forms of the
section on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model
is of, and tests every result against what the section allows.

**The reference** is computed here, from the text of the spec and not from the model, in
exact arithmetic. An operand is decoded into a `Fraction` (or a zero with its sign, an
infinity, a NaN) by the helpers of `scripts/probes/add-float.py`. The rules taken from the
spec:

* the table of the section: `-Inf` gives a NaN, a negative normal number a NaN, `-0` gives
  `-Inf`, `+0` gives `+Inf`, `+Inf` gives `+0`, a NaN a NaN. A negative subnormal number has
  no row; it is a negative number, whose square root is not real: a NaN (the model too);
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": a subnormal operand
  is a zero of its sign, and its result is that of the zero, an infinity of its sign;
* "The maximum relative error for rsqrt.f32 over the entire positive finite floating-point
  range is 2^-22.9" (the HTML of the spec has `2<sup>-22.9</sup>`). The model takes the
  rational bound `E = 1.071773462537 * 2^-23`, `2^0.1` rounded up at the twelfth decimal. A
  result `r` for a positive `x` is allowed if it is positive and
  `|r - 1/sqrt(x)| <= E / sqrt(x)`, tested exactly as `(1 - E)^2 <= r^2 x <= (1 + E)^2`;
* `rsqrt.approx.f64`: the section gives no bound; it "implements an approximation to the
  reciprocal square root", which for a positive finite number is a positive finite number. The
  probe asks of a result for a positive finite number what the model asks: that it is a
  positive finite number, and nothing more; and prints the largest relative error it saw as an
  observation;
* a NaN result: "Single-precision instructions return an unspecified NaN", and "NaN payloads
  are supported for double-precision instructions" (9.7.3); the model says only that the
  result is a NaN. What the device gives is printed beside it;
* a constant: `0f` and `0d` are the bits they spell; a decimal constant is a double; a
  double constant "is converted to the appropriate floating-point size" (4.5.2), to the
  nearest single for `.f32`.

The largest relative error seen, `|r * sqrt(x) - 1|`, is computed against the exact value:
`r^2 x` is exact, and its root is `isqrt(r^2 x * 4^200) / 2^200`, within `2^-200` of it. It
is printed in units of `2^-23` for `.f32` and of `2^-52` for `.f64`.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does,
in every form:

* powers of four, whose result is a power of two, and the numbers next to them, where the
  binade of the result changes; perfect squares; odd powers of two;
* the smallest and the largest number, the smallest normal number, subnormal operands, with
  `.ftz` and without;
* both zeros, both infinities, negative numbers (normal, subnormal, the largest);
* quiet and signalling NaNs of either sign, with payloads;
* operands of pseudo-random bits from a fixed seed, and for `.f64` 2,000 more positive ones,
  for the observation of its error;

and for each form:

* constants: `0f` and `0d` constants of special values, decimal ones, a double constant that
  is not a single (0.1) for `.f32`;
* registers of the bit-size type of the size as the source and as the destination;
* components of vector registers as the source (`.v2`, and `.v4` for `.f32`);
* a guard that holds and one that does not, on a register destination, also where the
  destination is the source;
* a component of a vector register as destination: the first and the second of a `.v2`,
  and the third and the fourth of a `.v4` for `.f32`, without a guard, with a guard that
  holds and with one that does not (`docs/deviations.md`, D1), each with a starting value of
  its own in each component.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component through
a scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not
know its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant in `rsqrt.approx.f64`. The section has no such operand; the device's result is
recorded, and the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes
it.

`rsqrt.approx{.ftz}.f32` is also run on every one of the 2^32 operands by
`scripts/probes/rsqrt-exhaustive.c`, a program run by hand.

  rsqrt.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  rsqrt.py --record   print what the device gives beside what the section says
  rsqrt.py -O3        the same with the optimizer of the assembler on, which is not the model's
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

# The bound of `.f32`: 1.071773462537 * 2^-23, the least of twelve decimals not below
# 2^-22.9 = 2^0.1 * 2^-23.
BOUND = Fraction(1071773462537, 10 ** 12) / 2 ** 23
assert BOUND ** 10 * 2 ** 229 >= 1 and (BOUND - Fraction(1, 10 ** 12 * 2 ** 23)) ** 10 * 2 ** 229 < 1


# --- The reference ----------------------------------------------------------------------------

def special(f, ftz, a):
    """What the table of the section gives for a decoded operand that is not a positive
    number: ('nan',), a decoded value; or None for a positive number."""
    if ftz:
        a = flush(f, a)
    if a[0] == "nan":
        return ("nan",)
    if a[0] == "inf":
        return ("nan",) if a[1] else ("zero", False)
    if a[0] == "zero":
        return ("inf", a[1])
    if a[1] < 0:
        return ("nan",)
    return None


def allows(t, ftz, a, got):
    """`got` is a result `rsqrt.approx{.ftz}.t` may give for the bits `a`."""
    f = fmt(t)
    x, y = decode(f, a), decode(f, got)
    s = special(f, ftz, x)
    if s is not None:
        return y[0] == "nan" if s[0] == "nan" else y == s
    if y[0] != "num" or y[1] <= 0:
        return False
    if t == "f64":
        return True
    p = y[1] ** 2 * x[1]
    return (1 - BOUND) ** 2 <= p <= (1 + BOUND) ** 2


def rel_error(t, ftz, a, got):
    """|r sqrt(x) - 1| in units of 2^-23 (.f32) or 2^-52 (.f64), as a float, for a positive
    operand and a positive finite result; None otherwise."""
    f = fmt(t)
    x, y = decode(f, a), decode(f, got)
    if ftz:
        x = flush(f, x)
    if x[0] != "num" or x[1] <= 0 or y[0] != "num" or y[1] <= 0:
        return None
    s = y[1] ** 2 * x[1] * 4 ** 200
    root = Fraction(math.isqrt(s.numerator // s.denominator), 2 ** 200)
    return float(abs(root - 1) * 2 ** (23 if t == "f32" else 52))


# --- The cases ---------------------------------------------------------------------------------

def case(t, ftz, a, dst="reg", guard=None, regs=None):
    """One instruction: `rsqrt.approx{.ftz}.t dst, a`. `dst` is a register (`reg`), a
    component of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a
    `.v4`), or the register of `a` (`same`). `a` is a register, a component (`cr`) or a
    constant. `guard` is None, True or False. `regs` are the types of the registers of `dst`
    and `a`."""
    return {"t": t, "ftz": ftz, "a": a, "dst": dst, "guard": guard, "regs": regs or (t, t)}


def width(t):
    return 32 if t == "f32" else 64


def fmt(t):
    return F32 if t == "f32" else F64


def mods(k):
    return ".".join(x for x in ["approx", "ftz" if k["ftz"] else None, k["t"]] if x)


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
    return f"rsqrt.{mods(k)} {op}{where}{g}{types}"


BEFORE = af.BEFORE
# The starting values of the components of a vector register: one of its own in each.
COMP_START = {32: {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444},
              64: {"x": 0x1111111111111111, "y": 0x2222222222222222}}
COMPS = {"comp": ["x", "y"], "comp4": ["x", "y", "z", "w"]}


def before(k):
    if k["dst"] == "same":
        return operand_bits(k, k["a"])
    if k["dst"] == "reg":
        return BEFORE[width(k["t"])]
    _, comp = k["dst"].split(":")
    return COMP_START[width(k["t"])][comp]


def spec(k):
    """What the section gives: ('bits', b) for one result, or ('approx',) for a result the
    section allows (which may be a NaN, or one value of the table)."""
    if k["guard"] is False:
        return ("bits", before(k))
    return ("approx",)


def agrees(k, want, got):
    if want[0] == "bits":
        return got == want[1]
    return allows(k["t"], k["ftz"], operand_bits(k, k["a"]), got)


def show(k, want):
    if want[0] == "bits":
        return f"{want[1]:#x}"
    s = special(fmt(k["t"]), k["ftz"], decode(fmt(k["t"]), operand_bits(k, k["a"])))
    if s is None:
        return "a result within 1.071773462537 * 2^-23" if k["t"] == "f32" else "a positive finite result"
    return "a NaN" if s[0] == "nan" else f"{encode(fmt(k['t']), s):#x}"


def operands(f):
    """The operands every form of a type is run with, as bits."""
    n = lambda x: num(f, x)
    two = Fraction(2)
    u = two ** -f.m                      # the distance between 1 and the next number
    out = []
    # Powers of four (the result is a power of two) and odd powers of two, high and low.
    for k in [-60, -3, -1, 0, 1, 2, 30, 60]:
        out += [n(two ** (2 * k)), n(two ** (2 * k + 1))]
    # The numbers next to a power of four, below and above: the binade of the result changes.
    for k in [0, 1, -2, 40]:
        p = two ** (2 * k)
        out += [n(p - u * p / 2), n(p + u * p), n(p + 2 * u * p), n(p - u * p)]
    # Perfect squares and others whose result is not a number of the format.
    for y in [9, 25, 49, Fraction(9, 64), 2, 3, 10, 100, 1 + u, 2 - u, Fraction(3, 2), 1 + 3 * u]:
        out.append(n(y))
    # The ends of the format: the smallest number (subnormal), small subnormal numbers, the
    # largest subnormal number, the smallest normal number and the next, the largest number
    # and the one below it.
    out += [1, 2, 3, 0x1234, (1 << f.m) - 1, 1 << f.m, (1 << f.m) + 1, n(f.maxf), n(f.maxf) - 1,
            n(f.minsub * 4), n(f.minsub * 2 ** (f.m - 1))]
    # Negative numbers: normal, subnormal, the largest; both zeros; both infinities.
    for x in [n(-1), n(-2), n(-4), n(-f.maxf), n(-f.minnorm), f.sign | 1, f.sign | ((1 << f.m) - 1),
              0, f.sign, f.inf, f.inf | f.sign]:
        out.append(x)
    # NaNs: quiet and signalling, of either sign, with payloads.
    q = f.inf | (1 << (f.m - 1))
    out += [q, q | f.sign, q | 0x12345, q | f.sign | 0x2a5, f.inf | 1, f.inf | f.sign | 0x12345,
            f.inf | (1 << (f.m - 2)), (f.inf | (1 << f.m) - 1) | f.sign]
    # Pseudo-random bits; most of them positive.
    rng = random.Random(97316 + f.w)
    for i in range(60):
        x = rng.getrandbits(f.w)
        out.append(x & (f.sign - 1) if i % 4 else x)
    return list(dict.fromkeys(out))


def forms():
    """The three forms of the section: (type, ftz)."""
    return [("f32", False), ("f32", True), ("f64", False)]


O32, O64 = operands(F32), operands(F64)
CASES = []
for t, ftz in forms():
    for a in (O32 if t == "f32" else O64):
        CASES.append(case(t, ftz, r(a)))
# More positive double-precision operands, for the observation of the error of `.f64`.
_rng = random.Random(9731664)
SAMPLE64 = [x for x in (_rng.getrandbits(63) for _ in range(2100)) if x < F64.inf][:2000]
CASES += [case("f64", False, r(a)) for a in SAMPLE64]

# Operands and destinations, for each form.
for t, ftz in forms():
    K = dict(t=t, ftz=ftz)
    f = fmt(t)
    x = num(f, 4)
    bits_reg = f"b{width(t)}"
    # Constants.
    if t == "f32":
        consts = [k0f(0x40800000), k0f(0x40000000), k0f(0x7fc12345), k0f(0xff800000), k0f(0x7f800000),
                  k0f(0x00000003), k0f(0x80000000), k0f(0x00000000), k0f(0xbf800000), kdec("2.25"),
                  kdec("0.1"), kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123),
                  k0d(0x4010000000000000)]
    else:
        consts = [k0d(0x4010000000000000), k0d(0x4000000000000000), k0d(0x7ff8000000012345),
                  k0d(0xfff0000000000000), k0d(0x7ff0000000000000), k0d(0x0000000000000003),
                  k0d(0x8000000000000000), k0d(0x0000000000000000), kdec("2.25"), kdec("0.1"),
                  kdec("-2.75")]
    CASES += [case(a=c, **K) for c in consts]
    # Registers of the bit-size type.
    for regs in [(bits_reg, t), (t, bits_reg), (bits_reg, bits_reg)]:
        CASES.append(case(a=r(x), regs=regs, **K))
    # Components as the source.
    CASES += [case(a=cr(x, "x"), **K), case(a=cr(x, "y"), **K)]
    if t == "f32":
        CASES += [case(a=cr(x, "z", "v4"), **K), case(a=cr(x, "w", "v4"), **K)]
    # Guards on a register destination; the destination as the source.
    CASES += [case(a=r(x), guard=True, **K), case(a=r(x), guard=False, **K),
              case(a=r(x), dst="same", **K), case(a=r(x), dst="same", guard=True, **K),
              case(a=r(x), dst="same", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with a NaN
    # and an infinity as result too.
    for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), dst=d, **K), case(a=r(x), dst=d, guard=True, **K),
                  case(a=r(x), dst=d, guard=False, **K), case(a=r(num(f, -1)), dst=d, **K),
                  case(a=r(f.sign), dst=d, **K)]
# The examples of the section: `rsqrt.approx.ftz.f32 isr, x;`, `rsqrt.approx.f64 ISR, X;`: in
# the forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first. The first component
      keeps its value."""
    kind, _, comp = k["dst"].partition(":")
    if k["guard"] is False and comp in ("y", "z", "w"):
        return COMP_START[width(k["t"])]["x"], "D1"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `rsqrt.approx.f64`. The model does not define it (`STRICTER`); the device's result is
# recorded (an RTX 5090 with CUDA 13.2, `ptxas -O0`). It is that of the constant's 32 bits
# extended with zeros, read as a double (a subnormal number, or zero): `strict_reading`.
STRICT_CASES = [(case("f64", False, k0f(c)), got) for c, got in
                [(0x40800000, 0x608fe02fb08b05cb), (0x00000000, 0x7ff0000000000000),
                 (0x7f800000, 0x6086abf7390648dc)]]


def strict_reading(k, got):
    """`got` is within 2^-40 of 1/sqrt of the constant's 32 bits extended with zeros."""
    a = int(k["a"][1][1][2:], 16)
    x, y = decode(F64, a), decode(F64, got)
    if x[0] == "zero":
        return y == ("inf", x[1])
    e = rel_error("f64", False, a, got)
    return e is not None and e < 2 ** 12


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
                    body.append(f" mov.b{w} {v}.{c}, {COMP_START[w].get(c, 0x5555555555555555 & (2 ** w - 1))};")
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
            for c in COMPS[kind]:
                body.append(f" mov.b{w} {vec}.{c}, {COMP_START[w][c]};")
            others = [f"{vec}.{c}" for c in COMPS[kind] if c != comp]
            dst = f"{vec}.{comp}"
        body.append(f" {guard}rsqrt.{mods(k)} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "rsqrt.ptx"), os.path.join(TMP, "rsqrt.o")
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
        kind, comp = k["dst"].split(":")
        want = [COMP_START[width(k["t"])][c] for c in COMPS[kind] if c != comp]
        return others[:len(want)] == want
    return True


def check_reference():
    """A check of the code of the reference, not a reference for it: the host's
    `1 / math.sqrt(x)` in double precision, rounded to a single, is within the bound of
    `.f32` for the operands of the probe and 20,000 more of pseudo-random bits (its error is
    about 2^-24); and the results of the table are what `allows` asks."""
    rng = random.Random(20261208)
    as_s = lambda b: struct.unpack("<f", struct.pack("<I", b))[0]
    s_bits = lambda x: struct.unpack("<I", struct.pack("<f", x))[0]
    bad, total = 0, 0
    for a in O32 + [rng.getrandbits(32) & 0x7fffffff for _ in range(20000)]:
        v = decode(F32, a)
        if v[0] != "num" or v[1] <= 0:
            continue
        total += 1
        good = s_bits(1 / math.sqrt(as_s(a)))
        # The number three units above is outside the bound: the bound is below 2.2 units.
        far = good + 3
        if not allows("f32", False, a, good) or allows("f32", False, a, far):
            bad += 1
    table = [(0xff800000, 0x7fffffff), (0xbf800000, 0x7fffffff), (0x80000000, 0xff800000),
             (0x00000000, 0x7f800000), (0x7f800000, 0x00000000), (0x7fc00000, 0x7fffffff)]
    bad += sum(1 for a, y in table if not allows("f32", False, a, y))
    bad += sum(1 for a, y in table if y != 0x7fffffff and allows("f32", False, a, y ^ 0x80000000))
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference allows the host's reciprocal root and not one three units from it, "
          f"on {total} operands, and the table of the section ({bad} differences)")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    worst = {("f32", False): (0.0, None), ("f32", True): (0.0, None), ("f64", False): (0.0, None)}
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
        if want[0] == "approx":
            e = rel_error(k["t"], k["ftz"], operand_bits(k, k["a"]), d)
            unit = "2^-23" if k["t"] == "f32" else "2^-52"
            note = f"   (the device gives {d:#x}" + ("" if e is None else f", relative error {e:.4f} * {unit}") + ")"
            key = (k["t"], k["ftz"])
            if e is not None and e > worst[key][0]:
                worst[key] = (e, n)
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
    for (t, ftz), (e, n) in worst.items():
        unit = "2^-23" if t == "f32" else "2^-52"
        print(f"ok    an observation: the largest relative error of rsqrt.approx{'.ftz' if ftz else ''}.{t} "
              f"among these cases is {e:.4f} * {unit} ({n})")
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for (k, rec), (_, (d, _)) in zip(STRICT_CASES, observe([k for k, _ in STRICT_CASES], opt)):
        n = name(k)
        if record:
            print(f"    {n!r}: {d:#x}")
        elif d == rec and strict_reading(k, d):
            print(f"ok    {n}   (STRICTER: not defined; the device gives {d:#x}, as recorded: "
                  f"that of the constant's 32 bits extended with zeros)")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec and hex(rec)}")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
