#!/usr/bin/env python3
"""`tanh` on the device (PTX ISA 9.7.3.22).

```
tanh.approx.f32 d, a;
```

"Take hyperbolic tangent value of a." This runs the form of the section on the local GPU,
the module assembled by `ptxas -O0`, which is the toolchain the model is of, and tests every
result against what the section allows.

**The reference** is computed here, from the text of the spec and not from the model.
`tanh x` for `0 < x < 400` is computed with `mpmath` (`mpmath.tanh`) at 2,000 bits, and
checked against a second computation with Python's `decimal` module at 650 digits,
`(e^(2x) - 1) / (e^(2x) + 1)` (`exp` of `decimal` is correctly rounded; the subtraction loses
about `-log10 (2x)` digits, 45 for the smallest subnormal `x` and 60 for `x = 2^-200`): the
two must agree within `2^-1850` relative, or the probe fails. The `mpmath` value, widened by
`2^-1800` relative, is the interval of the reference (`tanh_interval`); its upper end is
below 1 (`1 - tanh 400 = 2 / (e^800 + 1) > 2^-1154`, far more than `2^-1800`). For `x ≥ 400`
neither library is asked: `1 - tanh x` is `2 / (e^(2x) + 1)`, which for the largest numbers of
single precision has no representation of any use. There the interval is `[1 - 2^-1150, 1]`,
which holds `tanh x` because `tanh` grows and is below 1 and
`1 - tanh 400 = 2 / (e^800 + 1) < 2^-1153`; its upper end 1 is not a value of `tanh`, and the
test at that end is made as a limit from below (`within_below_one`). `tanh` is odd. The rules
taken from the spec:

* the table of the section: `-Inf` gives `-1.0`, `-0.0` gives `-0.0`, `+0.0` gives `+0.0`,
  `+Inf` gives `+1.0`, a NaN gives a NaN; exactly these;
* "The maximum relative error over the entire floating point range is 2^-11": for a number
  `x`, a result is allowed if it is a number of the format with the sign of `x` and
  `|r - tanh x| ≤ 2^-11 · |tanh x|`; no zero, no infinity, no NaN. The test is made at both
  ends of the interval of the reference; where they disagree the reference cannot tell, and
  the case fails as such (`allows` gives None).
* "The subnormal numbers are supported": a subnormal operand is a number like any other.

For the form the probe prints, as an observation, the largest relative error of a result
against `tanh x`, and how the results lie relative to `RN(tanh x)` (in numbers of the
format).

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does:

* a grid: every eighth from -12 to 12, every power of two from `2^-149` to `2^7`, both signs;
* the edges of what the bound allows: the numbers next to `0x40851692` (4.159), from which
  `1.0` is allowed, `0x41051692` (8.318), from which `1 + 2^-11 - 2^-23` is, and
  `0x41102cb4` (9.011), from which `tanh x` rounds to 1;
  subnormal `x = k · 2^-149` with `k` near `2^11` and `2^12`, where the bound reaches the
  neighbours of `x`; the smallest normal number;
* the branches of the model's enclosure of `tanh` (`Enclosure.tanh`): next to `2^-16` and
  next to 32;
* far out: 100, `2^64`, the largest number, both signs;
* both zeros, both infinities, quiet and signalling NaNs of either sign with payloads;
* 300 operands of pseudo-random bits with `|x| < 20`, 100 with an exponent drawn evenly,
  and 60 of any bits, from a fixed seed;

and:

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

The form is also run on every one of the 2^32 operands by `scripts/probes/tanh-exhaustive.c`,
a program run by hand.

  tanh.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  tanh.py --record   print what the device gives beside what the section says
  tanh.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, random, re, struct, subprocess, sys
from decimal import Decimal, Context, ROUND_HALF_EVEN
from fractions import Fraction

import mpmath

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F32 = af.F32
decode, encode, num, floor_log2, round_to = af.decode, af.encode, af.num, af.floor_log2, af.round_to
const_bits = af.const_bits
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec
BOUND = Fraction(1, 2 ** 11)
TWO = Fraction(2)


# --- The reference ----------------------------------------------------------------------------

BITS = 2000
DIGITS = 650
CTX = Context(prec=DIGITS, rounding=ROUND_HALF_EVEN, Emax=10 ** 6, Emin=-10 ** 6)
WIDEN = TWO ** -1800
AGREE = TWO ** -1850
FAR = 400


def mp_fraction(v):
    """An `mpmath` number as a Fraction, exactly."""
    m, e = mpmath.frexp(v)
    return Fraction(int(mpmath.ldexp(m, BITS))) * TWO ** (e - BITS)


def tanh_mp(x):
    with mpmath.workprec(BITS):
        return mp_fraction(mpmath.tanh(mpmath.mpf(x.numerator) / x.denominator))


def tanh_decimal(x):
    e = CTX.exp(CTX.multiply(Decimal(2), CTX.divide(Decimal(x.numerator), Decimal(x.denominator))))
    return Fraction(CTX.divide(CTX.subtract(e, Decimal(1)), CTX.add(e, Decimal(1))))


_cache = {}


def tanh_interval(x):
    """Rationals `lo <= tanh x <= hi`, for a rational `x > 0`: `hi < 1` for `x < 400`, and
    `hi = 1`, a bound that `tanh x` does not reach, from 400 on."""
    x = Fraction(x)
    assert x > 0
    if x in _cache:
        return _cache[x]
    if x >= FAR:
        out = (1 - TWO ** -1150, Fraction(1))
    else:
        t = tanh_mp(x)
        d = tanh_decimal(x)
        if abs(t - d) > AGREE * t:
            raise SystemExit(f"FAIL  the two references of tanh differ at {x}: {float(t)} and {float(d)}")
        out = (t * (1 - WIDEN), t * (1 + WIDEN))
        assert out[1] < 1
    _cache[x] = out
    return out


def within(t, y):
    """`y` is within the relative bound of the positive value `t`."""
    return abs(y - t) <= BOUND * t


def within_below_one(y):
    """`y` is within the relative bound of every value `t < 1` close enough to 1: the test
    at an upper end 1 of the interval that `tanh x` does not reach.
    `t (1 - 2^-11) <= y` for all such `t` exactly if `1 - 2^-11 <= y`, and `y <= t (1 + 2^-11)`
    for all `t` close enough to 1 exactly if `y < 1 + 2^-11`."""
    return 1 - BOUND <= y < 1 + BOUND


def allows(a, got):
    """`got` is a result `tanh.approx.f32` may give for the bits `a`: True, False, or None
    where the reference cannot tell."""
    x = decode(F32, a)
    y = decode(F32, got)
    if x[0] == "nan":
        return y[0] == "nan"
    if x[0] == "inf":
        return y == ("num", Fraction(-1 if x[1] else 1))
    if x[0] == "zero":
        return y == x
    if y[0] != "num" or (y[1] < 0) != (x[1] < 0):
        return False
    lo, hi = tanh_interval(abs(x[1]))
    v = within(lo, abs(y[1]))
    w = within_below_one(abs(y[1])) if hi == 1 else within(hi, abs(y[1]))
    return v if v == w else None


def observation(a, got):
    """The relative error of the result against `tanh x` (the lower end of the interval
    of the reference), and its distance from `RN(tanh x)` in numbers of the format; None for
    a special operand or result, or a result of the other sign."""
    x = decode(F32, a)
    y = decode(F32, got)
    if x[0] != "num" or y[0] != "num" or (y[1] < 0) != (x[1] < 0):
        return None
    lo, hi = tanh_interval(abs(x[1]))
    c = round_to(F32, lo, "rn")
    if c != round_to(F32, hi, "rn"):
        return None
    step = (got & 0x7fffffff) - encode(F32, c)
    return float(abs(abs(y[1]) - lo) / lo), step


# --- The cases ---------------------------------------------------------------------------------

def case(a, dst="reg", guard=None, regs=None):
    """One instruction: `tanh.approx.f32 dst, a`. `dst` is a register (`reg`), a component
    of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a `.v4`), or
    the register of `a` (`same`). `a` is a register, a component (`cr`) or a constant.
    `guard` is None, True or False. `regs` are the types of the registers of `dst` and `a`."""
    return {"a": a, "dst": dst, "guard": guard, "regs": regs or ("f32", "f32")}


MODS = "approx.f32"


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
    return f"tanh.{MODS} {op}{where}{g}{types}"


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
    return allows(operand_bits(k, k["a"]), got) is True


def show(want):
    return f"{want[1]:#x}" if want[0] == "bits" else "a result within 2^-11 of tanh a, relative"


def near(x):
    """The bits of the number of single precision nearest to the rational `x`."""
    x = Fraction(x)
    return 0 if x == 0 else encode(F32, round_to(F32, x, "rn"))


def operands():
    """The operands the form is run with, as bits."""
    n = near
    out = []
    # The grid: every eighth from -12 to 12; every power of two from 2^-149 to 2^7.
    out += [n(Fraction(k, 8)) for k in range(-96, 97)]
    for e in range(-149, 8):
        out += [n(TWO ** e), n(-TWO ** e)]
    # The edges of what the bound allows near 1, and of the model's branches: the numbers
    # of the format next to each.
    for b in (0x40851692, 0x41051692, 0x41102cb4, n(TWO ** -16), n(32)):
        out += [b - 2, b - 1, b, b + 1, b + 2, (b - 1) | F32.sign, b | F32.sign]
    # Subnormal operands: where the bound reaches the neighbours of x; the largest one, the
    # smallest normal one.
    for k in (1, 2, 3, 1023, 1024, 1025, 2047, 2048, 2049, 4096, 0x400000, 0x7fffff, 0x800000):
        out += [k, k | F32.sign]
    # Far out.
    for c in (100, TWO ** 64, F32.maxf):
        out += [n(c), n(-c)]
    # Zeros, infinities, NaNs.
    q = F32.inf | (1 << 22)
    out += [0, F32.sign, F32.inf, F32.inf | F32.sign, q, q | F32.sign, q | 0x12345,
            F32.inf | 1, F32.inf | F32.sign | 0x2a5, F32.inf | (1 << 21)]
    # Pseudo-random bits: |x| < 20; an exponent drawn evenly; any.
    rng = random.Random(2026120922)
    inside = 0
    while inside < 300:
        b = rng.getrandbits(32)
        v = struct.unpack("<f", struct.pack("<I", b))[0]
        if v == v and abs(v) < 20.0:
            out.append(b)
            inside += 1
    for _ in range(100):
        out.append((rng.getrandbits(1) << 31) | (rng.randrange(0, 255) << 23) | rng.getrandbits(23))
    out += [rng.getrandbits(32) for _ in range(60)]
    return list(dict.fromkeys(out))


OPS = operands()
CASES = [case(r(a)) for a in OPS]

# Operands and destinations.
x = num(F32, Fraction(3, 4))
consts = [k0f(0x3f400000), k0f(0x40000000), k0f(0xc1000000), k0f(0x7fc12345), k0f(0xff800000),
          k0f(0x7f800000), k0f(0x00000003), k0f(0x80000000), k0f(0x3a800000), kdec("0.5"),
          kdec("0.1"), kdec("-2.75"), kdec("20.0"), k0d(0x3fb999999999999a),
          k0d(0x7ff8000000000123), k0d(0xc010000000000000)]
CASES += [case(a=c) for c in consts]
for regs in [("b32", "f32"), ("f32", "b32"), ("b32", "b32")]:
    CASES.append(case(a=r(x), regs=regs))
CASES += [case(a=cr(x, "x")), case(a=cr(x, "y")), case(a=cr(x, "z", "v4")), case(a=cr(x, "w", "v4"))]
CASES += [case(a=r(x), guard=True), case(a=r(x), guard=False),
          case(a=r(x), dst="same"), case(a=r(x), dst="same", guard=True),
          case(a=r(x), dst="same", guard=False)]
# A component of a vector register as destination, with and without a guard; with a NaN
# result and a subnormal one too.
for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
    CASES += [case(a=r(x), dst=d), case(a=r(x), dst=d, guard=True),
              case(a=r(x), dst=d, guard=False), case(a=r(F32.inf | (1 << 22)), dst=d),
              case(a=r(3), dst=d)]
# The example of the section: `tanh.approx.f32 ta, a;`: in the forms above.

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
        body.append(f" {guard}tanh.{MODS} {dst}, {a};")
        body.append(f" mov.b32 %o32, {dst}; st.global.b32 [%buf+OUT+{32 * i}], %o32;")
        for j, o in enumerate(others):
            body.append(f" mov.b32 %o32, {o}; st.global.b32 [%buf+OUT+{32 * i + 8 * (j + 1)}], %o32;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "tanh.ptx"), os.path.join(TMP, "tanh.o")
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
    """A check of the code of the reference, not a reference for it: the interval against
    the host's `math.tanh` in double precision, which is within a few units of `2^-52` of
    it, on the operands of the probe and 20,000 more of pseudo-random bits."""
    import math
    rng = random.Random(20261209)
    bad, total = 0, 0
    for a in OPS + [rng.getrandbits(32) for _ in range(20000)]:
        v = decode(F32, a)
        if v[0] != "num" or v[1] < 0:
            continue
        total += 1
        lo, hi = tanh_interval(v[1])
        h = Fraction(math.tanh(float(v[1])))
        if abs(h - lo) > TWO ** -48 * lo or hi > 1:
            bad += 1
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's tanh on {total - bad} of {total} operands")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    worst, worst_name, hist = 0.0, None, {}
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
            ob = observation(operand_bits(k, k["a"]), d)
            note = f"   (the device gives {d:#x}" + ("" if ob is None else
                                                    f", {ob[1]:+d} from RN(tanh a), relative error {ob[0]:.3e}") + ")"
            if ob is not None:
                hist[ob[1]] = hist.get(ob[1], 0) + 1
                if ob[0] > worst:
                    worst, worst_name = ob[0], n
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
            why = "" if want[0] == "bits" or allows(operand_bits(k, k["a"]), d) is not None else \
                " (the reference cannot tell: the ends of its interval disagree)"
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}{why}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    h = ", ".join(f"{k:+d}: {v}" for k, v in sorted(hist.items()))
    print(f"ok    an observation: tanh.approx.f32 among these cases: the largest relative error "
          f"against tanh a is {worst:.4e} = 2^{__import__('math').log2(worst) if worst else float('-inf'):.3f} "
          f"({worst_name}); results by their distance from RN(tanh a): {h}")
    return fail


if __name__ == "__main__":
    sys.exit(main())
