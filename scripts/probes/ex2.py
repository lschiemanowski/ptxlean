#!/usr/bin/env python3
"""`ex2` on the device (PTX ISA 9.7.3.21).

```
ex2.approx{.ftz}.f32  d, a;
```

"Raise 2 to the power a." This runs both forms of the section on the local GPU, the module
assembled by `ptxas -O0`, which is the toolchain the model is of, and tests every result
against what the section allows.

**The reference** is computed here, from the text of the spec and not from the model.
`2^x` is computed with Python's `decimal` module, at 80 significant digits, as
`exp(x * ln 2)` (`exp` and `ln` of `decimal` are correctly rounded; the product and the
conversion of `x` lose at most a few units of the 80th digit, which `x * ln 2 <= 150`
makes an error below `10^-74` relative), and widened outward by `10^-70` relative into an
interval of rationals (`exp2_interval`); for an integer `x` the value is exact. The
correctly rounded result `RN(2^x)` (to nearest, the reading of "correctly rounded" the
model takes) is the rounding of either end of the interval, which agree for every operand
of the probe, or the case fails (`correctly_rounded`). The rules taken from the spec:

* the table of the section: `-Inf` gives `+0`, `-0` and `+0` give `+1`, `+Inf` gives
  `+Inf`, a NaN gives a NaN; exactly these;
* "The maximum ulp error is 2 ulp from correctly rounded result across the full range of
  inputs": a result is allowed if it is within two units in the last place of
  `RN(2^x)`. The unit is the larger of the one at `RN(2^x)` and the one at the result (the
  reading of `Instructions/Floats.lean`, which allows more at a power of two); where
  `RN(2^x)` is `+Inf` it counts as `2^128`, and where it is `+0` the numbers within two
  units of it are `+0` and the two smallest subnormal numbers (`within`); a result has the
  sign of `RN(2^x)`, which is positive: no negative number and no `-0`;
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": a subnormal
  operand is a zero of its sign, and `2^0 = 1`; no result is subnormal, and `+0` is
  allowed where a subnormal number would be.

For each form the probe prints, as an observation, the largest distance of a result from
`RN(2^x)` in numbers of the format (steps), the largest error against the exact `2^x` in
units in the last place at it, and how often each step was seen.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does,
in both forms:

* a grid over the range in which `2^x` is a number of the format: every quarter from
  `-150` to `128`, every integer there (the exact powers of two), and halves;
* the edges: `x` near 128, where `2^x` leaves the format (`128 - 2^-17`, the largest
  number below 128, gives `2^128 · (1 - 5.3 · 10^-6)`); near -126, below which `2^x` is
  subnormal and `.ftz` flushes it; near -149 and -150, the smallest subnormal number and
  half of it; far beyond both ends (`200`, the largest number, `-1000`, the most negative
  number);
* tiny `x`, both signs: the smallest subnormal number, the largest one, the smallest normal
  number, `2^-30`, `2^-25`, `2^-24`, `2^-23`, where `2^x` is 1 or its neighbours;
* both zeros, both infinities, quiet and signalling NaNs of either sign with payloads;
* 300 operands of pseudo-random bits in the range, and 60 of any bits, from a fixed seed;

and for both forms:

* constants: `0f` constants (special values among them), `0d` and decimal ones, negative
  ones;
* registers of the bit-size type `.b32` as the source and as the destination;
* components of vector registers as the source (`.v2` and `.v4`);
* a guard that holds and one that does not, on a register destination, also where the
  destination is the source;
* a component of a vector register as destination: the first and the second of a `.v2`,
  the third and the fourth of a `.v4`, without a guard, with a guard that holds and with one
  that does not (`docs/deviations.md`, D1), each other component with a starting value of
  its own (`START`), and the result a number, a NaN or a subnormal number.

A register operand is loaded from memory (`ld.global.b32`), and a component through a
scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not
know its value.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes
it.

Both forms are also run on every one of the 2^32 operands by
`scripts/probes/ex2-exhaustive.c`, a program run by hand.

  ex2.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  ex2.py --record   print what the device gives beside what the section says
  ex2.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, random, re, struct, subprocess, sys
from decimal import Decimal, Context, ROUND_HALF_EVEN
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F32 = af.F32
decode, encode, num, floor_log2, flush, round_to = (af.decode, af.encode, af.num,
                                                    af.floor_log2, af.flush, af.round_to)
const_bits, is_nan = af.const_bits, af.is_nan
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec
ULPS = 2
BEYOND = Fraction(2) ** 128


# --- The reference ----------------------------------------------------------------------------

DIGITS = 80
CTX = Context(prec=DIGITS, rounding=ROUND_HALF_EVEN, Emax=10 ** 6, Emin=-10 ** 6)
MARGIN = Fraction(1, 10 ** 70)


def to_decimal(x):
    return CTX.divide(Decimal(x.numerator), Decimal(x.denominator))


def exp2_interval(x):
    """Rationals `lo <= 2^x <= hi`, for a rational `x` with `|x| <= 10^4`: exact for an
    integer `x`, otherwise `exp(x * ln 2)` in `decimal` widened by `10^-70` relative."""
    x = Fraction(x)
    if x.denominator == 1:
        v = Fraction(2) ** int(x)
        return v, v
    y = Fraction(CTX.exp(CTX.multiply(to_decimal(x), CTX.ln(Decimal(2)))))
    return y * (1 - MARGIN), y * (1 + MARGIN)


def exp_interval(x):
    """Rationals `lo <= e^x <= hi`, for a rational `x` with `|x| <= 10^4`: `exp(x)` in
    `decimal` widened by `10^-70` relative (`e^0 = 1` exactly)."""
    x = Fraction(x)
    if x == 0:
        return Fraction(1), Fraction(1)
    y = Fraction(CTX.exp(to_decimal(x)))
    return y * (1 - MARGIN), y * (1 + MARGIN)


def rn(q):
    """A positive rational rounded to nearest in single precision, as a decoded value."""
    return round_to(F32, q, "rn")


def correctly_rounded(x):
    """`RN(2^x)` for a rational `x`, or None if the two ends of the interval round apart."""
    if x >= 128:
        return ("inf", False)
    if x <= -150:
        return ("zero", False)
    lo, hi = exp2_interval(x)
    a, b = rn(lo), rn(hi)
    return a if a == b else None


def ulp_at(q):
    """The unit in the last place at a number that is not zero."""
    return Fraction(2) ** (max(floor_log2(abs(q)), F32.emin) - F32.m)


def within(c, y, ftz):
    """The decoded result `y` is within two units in the last place of the decoded value
    `c`, and has its sign: no number and no zero of the other sign; with `ftz` no result is
    subnormal."""
    if y[0] == "nan":
        return False
    if ftz and y[0] == "num" and abs(y[1]) < F32.minnorm:
        return False
    if c[0] == "zero":
        if y[0] == "zero":
            return y[1] == c[1]
        return (not ftz and y[0] == "num" and (y[1] < 0) == c[1]
                and abs(y[1]) <= ULPS * F32.minsub)
    q = BEYOND if c[0] == "inf" else c[1]
    neg = c[1] if c[0] == "inf" else q < 0
    if c[0] == "inf" and neg:
        q = -q
    if y[0] == "zero":
        if y[1] != neg:
            return False
        if ftz:
            return abs(q) <= F32.minnorm + (ULPS - 1) * F32.minsub
        return abs(q) <= ULPS * F32.minsub
    x = (-BEYOND if y[1] else BEYOND) if y[0] == "inf" else y[1]
    if y[0] == "inf" and y[1] != neg:
        return False
    if y[0] == "num" and (y[1] < 0) != neg:
        return False
    return abs(x - q) <= ULPS * max(ulp_at(q), ulp_at(x))


def allows(ftz, a, got):
    """`got` is a result `ex2.approx{.ftz}.f32` may give for the bits `a`: True, False, or
    None where the reference cannot tell."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] == "nan":
        return y[0] == "nan"
    if x[0] == "inf":
        return y == ("zero", False) if x[1] else y == ("inf", False)
    if x[0] == "zero":
        return y == ("num", 1)
    c = correctly_rounded(x[1])
    if c is None:
        return None
    return within(c, y, ftz)


def steps(a, got, ftz):
    """The distance of the result from `RN(2^x)` in numbers of the format (positive above;
    with `ftz` from `RN(2^x)` flushed), and its error against `2^x` in units in the last place
    at `2^x` (None where `ftz` flushes `RN(2^x)`); None for a special operand or result."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] != "num" or y[0] not in ("num", "zero"):
        return None
    if not -150 < x[1] < 128:
        return None
    c = correctly_rounded(x[1])
    if c is None:
        return None
    if ftz:
        c = flush(F32, c)
        if c[0] == "zero":
            return got - encode(F32, c), None
    lo, _ = exp2_interval(x[1])
    yv = y[1] if y[0] == "num" else Fraction(0)
    return got - encode(F32, c), float(abs(yv - lo) / ulp_at(lo))


# --- The cases ---------------------------------------------------------------------------------

def case(ftz, a, dst="reg", guard=None, regs=None):
    """One instruction: `ex2.approx{.ftz}.f32 dst, a`. `dst` is a register (`reg`), a
    component of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a
    `.v4`), or the register of `a` (`same`). `a` is a register, a component (`cr`) or a
    constant. `guard` is None, True or False. `regs` are the types of the registers of `dst`
    and `a`."""
    return {"t": "f32", "ftz": ftz, "a": a, "dst": dst, "guard": guard,
            "regs": regs or ("f32", "f32")}


def mods(k):
    return "approx." + ("ftz." if k["ftz"] else "") + "f32"


def operand_bits(k, o):
    if o[0] in ("reg", "creg"):
        return o[1]
    return const_bits("f32", o[1])


def name(k):
    o = k["a"]
    if o[0] == "reg":
        op = f"{o[1]:#010x}"
    elif o[0] == "creg":
        op = f"{o[1]:#010x} in .{o[2]} of a .{o[3]}"
    else:
        op = f"const {o[1][1]}"
    where = {"reg": "", "same": " to a"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == ("f32", "f32") else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"ex2.{mods(k)} {op}{where}{g}{types}"


BEFORE = af.BEFORE
# The starting value of each component of a vector register that is not the destination:
# one of its own, so that a copy shows which component it came from.
START = {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444}


def before(k):
    if k["dst"] == "same":
        return operand_bits(k, k["a"])
    return BEFORE[32]


def spec(k):
    """What the section gives: ('bits', b) where nothing is executed, or ('approx',)."""
    if k["guard"] is False:
        return ("bits", before(k))
    return ("approx",)


def agrees(k, want, got):
    if want[0] == "bits":
        return got == want[1]
    return allows(k["ftz"], operand_bits(k, k["a"]), got) is True


def show(want):
    return f"{want[1]:#x}" if want[0] == "bits" else "a result within 2 ulp of RN(2^a)"


def near(x):
    """The bits of the number of single precision nearest to the rational `x`."""
    x = Fraction(x)
    return 0 if x == 0 else encode(F32, round_to(F32, x, "rn"))


def operands():
    """The operands both forms are run with, as bits."""
    n = near
    two = Fraction(2)
    out = []
    # The grid: every quarter from -150 to 128, so every integer and half among them.
    out += [n(Fraction(k, 4)) for k in range(-600, 513)]
    # The top: 128 and the numbers just below it; beyond.
    top = n(128)
    out += [top - 1, top - 2, top - 3, top, top + 1, n(129), n(200), n(F32.maxf),
            n(Fraction(255, 2)), n(127 + Fraction(1, 3))]
    # Near -126, below which 2^a is subnormal; near -149 and -150; beyond.
    for c in (-126, -127, -149, -150):
        b = n(c)
        out += [b - 2, b - 1, b, b + 1, b + 2]
    out += [n(-151), n(-1000), n(-F32.maxf), n(Fraction(-299, 2)), n(-126 - Fraction(1, 3))]
    # Tiny operands of both signs: subnormal ones, the smallest normal one, and those for
    # which 2^a is 1 or next to it.
    for b in [1, 2, (1 << 23) - 1, 1 << 23, n(two ** -30), n(two ** -25), n(two ** -24),
              n(two ** -23), n(two ** -22), n(Fraction(1, 10 ** 7))]:
        out += [b, b | F32.sign]
    # Zeros, infinities, NaNs.
    q = F32.inf | (1 << 22)
    out += [0, F32.sign, F32.inf, F32.inf | F32.sign, q, q | F32.sign, q | 0x12345,
            F32.inf | 1, F32.inf | F32.sign | 0x2a5, F32.inf | (1 << 21)]
    # Pseudo-random bits: in the range, and any.
    rng = random.Random(973221)
    inside = 0
    while inside < 300:
        b = rng.getrandbits(32)
        v = struct.unpack("<f", struct.pack("<I", b))[0]
        if v == v and -150.0 < v < 128.0:
            out.append(b)
            inside += 1
    out += [rng.getrandbits(32) for _ in range(60)]
    return list(dict.fromkeys(out))


OPS = operands()
CASES = []
for ftz in (False, True):
    for a in OPS:
        CASES.append(case(ftz, r(a)))

# Operands and destinations, for both forms.
for ftz in (False, True):
    K = dict(ftz=ftz)
    x = num(F32, Fraction(3, 2))
    consts = [k0f(0x3fc00000), k0f(0x40000000), k0f(0xc2fc0000), k0f(0x7fc12345), k0f(0xff800000),
              k0f(0x7f800000), k0f(0x00000003), k0f(0x80000000), k0f(0x43000000), kdec("0.5"),
              kdec("0.1"), kdec("-2.75"), kdec("-149.5"), k0d(0x3fb999999999999a),
              k0d(0x7ff8000000000123), k0d(0x4010000000000000)]
    CASES += [case(a=c, **K) for c in consts]
    for regs in [("b32", "f32"), ("f32", "b32"), ("b32", "b32")]:
        CASES.append(case(a=r(x), regs=regs, **K))
    CASES += [case(a=cr(x, "x"), **K), case(a=cr(x, "y"), **K),
              case(a=cr(x, "z", "v4"), **K), case(a=cr(x, "w", "v4"), **K)]
    CASES += [case(a=r(x), guard=True, **K), case(a=r(x), guard=False, **K),
              case(a=r(x), dst="same", **K), case(a=r(x), dst="same", guard=True, **K),
              case(a=r(x), dst="same", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with a
    # NaN result and a subnormal one too.
    for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
        CASES += [case(a=r(x), dst=d, **K), case(a=r(x), dst=d, guard=True, **K),
                  case(a=r(x), dst=d, guard=False, **K), case(a=r(F32.inf | (1 << 22)), dst=d, **K),
                  case(a=r(num(F32, -140)), dst=d, **K)]
# The example of the section: `ex2.approx.ftz.f32 xa, a;`: in the forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`START["x"]`); the
      other components keep theirs. The first component keeps its value."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return START["x"], "D1"
    return None


# --- The device --------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a component
    the other components of its vector register."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
        lines.append(f" .reg .v4 .{t} %w_{t}, %wa_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(o, rt):
        if o[0] == "const":
            return o[1][1]
        reg = f"%a_{rt}"
        body.append(f" ld.global.b32 {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, vec = o
            v = f"%{'va' if vec == 'v2' else 'wa'}_{rt}"
            comps = ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]
            for c in comps:
                if c != comp:
                    body.append(f" mov.b32 {v}.{c}, {START[c]};")
            body.append(f" mov.b32 {v}.{comp}, {reg};")
            return f"{v}.{comp}"
        return reg

    for i, k in enumerate(cases):
        rd, ra = k["regs"]
        a = source(k["a"], ra)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] == "same":
            dst = a
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b32 {dst}, {BEFORE[32]};")
        else:
            kind, comp = k["dst"].split(":")
            vec = f"%v_{rd}" if kind == "comp" else f"%w_{rd}"
            comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
            others = [c for c in comps if c != comp]
            for c in others:
                body.append(f" mov.b32 {vec}.{c}, {START[c]};")
            others = [f"{vec}.{c}" for c in others]
            dst = f"{vec}.{comp}"
            body.append(f" mov.b32 {dst}, {BEFORE[32]};")
        body.append(f" {guard}ex2.{mods(k)} {dst}, {a};")
        body.append(f" mov.b32 %o32, {dst}; st.global.b32 [%buf+OUT+{32 * i}], %o32;")
        for j, o in enumerate(others):
            body.append(f" mov.b32 %o32, {o}; st.global.b32 [%buf+OUT+{32 * i + 8 * (j + 1)}], %o32;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "ex2.ptx"), os.path.join(TMP, "ex2.o")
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
        comps = [c for c in (["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]) if c != comp]
        return all(o == START[c] for o, c in zip(others, comps))
    return True


def check_reference():
    """A check of the code of the reference, not a reference for it: `RN(2^x)` against the
    host's `2.0 ** x` in double precision rounded to single, where the double is not within
    `2^-40` relative of a midpoint between two singles (the host's power is within an ulp of
    a double or so), on the operands of the probe in the range and 20,000 more."""
    rng = random.Random(20261208)
    bad, total = 0, 0
    for a in [b for b in OPS] + [rng.getrandbits(32) for _ in range(20000)]:
        v = decode(F32, a)
        if v[0] != "num" or not (-149 < v[1] < 127):
            continue
        d = 2.0 ** float(v[1])
        q = Fraction(d)
        s = rn(q)
        up = q * (1 + Fraction(1, 2 ** 40))
        down = q * (1 - Fraction(1, 2 ** 40))
        if rn(up) != s or rn(down) != s:
            continue
        total += 1
        if correctly_rounded(v[1]) != s:
            bad += 1
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's power on {total - bad} of {total} operands")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    worst = {False: (0, None, 0.0, None), True: (0, None, 0.0, None)}
    hist = {False: {}, True: {}}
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
            st = steps(operand_bits(k, k["a"]), d, k["ftz"])
            note = f"   (the device gives {d:#x}" + ("" if st is None else f", {st[0]:+d} from RN(2^a)" +
                                                    ("" if st[1] is None else f", {st[1]:.4f} ulp from 2^a")) + ")"
            if st is not None:
                hist[k["ftz"]][st[0]] = hist[k["ftz"]].get(st[0], 0) + 1
                w = worst[k["ftz"]]
                u = -1.0 if st[1] is None else st[1]
                worst[k["ftz"]] = (max(w[0], abs(st[0])), n if abs(st[0]) > w[0] else w[1],
                                   max(w[2], u), n if u > w[2] else w[3])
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
            why = "" if allows(k["ftz"], operand_bits(k, k["a"]), d) is not None else \
                " (the reference cannot round 2^a: the ends of its interval round apart)"
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}{why}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    for ftz in (False, True):
        s, sn, u, un = worst[ftz]
        h = ", ".join(f"{k:+d}: {v}" for k, v in sorted(hist[ftz].items()))
        print(f"ok    an observation: ex2.approx{'.ftz' if ftz else ''}.f32 among these cases: the "
              f"largest distance from RN(2^a) is {s} numbers of the format ({sn}); the largest "
              f"error against 2^a is {u:.4f} ulp ({un}); results by their distance: {h}")
    return fail


if __name__ == "__main__":
    sys.exit(main())
