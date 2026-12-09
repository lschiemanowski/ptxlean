#!/usr/bin/env python3
"""`lg2` on the device (PTX ISA 9.7.3.20).

```
lg2.approx{.ftz}.f32  d, a;
```

"Determine the log2 of a." This runs both forms of the section on the local GPU, the module
assembled by `ptxas -O0`, which is the toolchain the model is of, and tests every result
against what the section allows.

**The reference** is computed here, from the text of the spec and not from the model.
`log2 x` is computed with Python's `decimal` module at 80 significant digits as
`ln(x) / ln(2)` (`ln` of `decimal` is correctly rounded; the conversion of `x`, the two
logarithms and the quotient lose a few units of the 80th digit, which moves `log2 x` by
below `10^-78 * (1 + |log2 x|)`), and widened by `10^-70 * (1 + |log2 x|)` into an interval
of rationals (`log2_interval`); for a power of two `2^e` the value is the integer `e`
exactly. A result is allowed if it is within the bound of some point of that interval, as
`Lg2.allowed` has it of the model's enclosure. The rules taken from the spec:

* the table of the section: `-Inf` and a negative number give a NaN, `-0` and `+0` give
  `-Inf`, `+Inf` gives `+Inf`, a NaN gives a NaN; exactly these. The table has "-normal";
  a negative subnormal number without `.ftz` is read as a negative number, and gives a NaN
  (`log2` of a negative number);
* "The maximum absolute error is 2^-22 when the input operand is in the range (0.5, 2). For
  positive finite inputs outside of this interval, maximum relative error is 2^-22." A result
  `r` for `0.5 < x < 2` is allowed if `|r - y| <= 2^-22`, and otherwise if
  `|r - y| <= 2^-22 * |y|`, for `y = log2 x` (`reach`); a zero counts as `0`, of either sign;
  an infinity and a NaN are not allowed;
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": a subnormal operand
  is a zero of its sign, and gives `-Inf`; no result is subnormal, and a zero of a sign is
  allowed where a number of that sign below the smallest normal number, or zero, would be
  (`flushed_in`).

For each form the probe prints, as an observation, the largest error in each range of the
operand, in units of the bound of the range (absolute in `(0.5, 2)`, relative outside), and
the results that are zeros or subnormal numbers.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does,
in both forms:

* every power of two from `2^-149` to `2^127`, where `log2 x` is an integer;
* the numbers next to 1 (256 on either side), where `log2 x` passes through zero and the
  bound is absolute, and `1` itself; the numbers next to `0.5` and `2` (16 on either side),
  where the bound changes from absolute to relative, and `0.5` and `2` themselves;
* a grid: `m * 2^e` for `m = 1 + j/8` and every fifth `e` from -149 to 127, and
  `1 + j/256` and `(1 + j/256) / 2`, the range of the absolute bound;
* the edges of the format: the smallest subnormal numbers, the largest one, the smallest
  normal number and its neighbours, the largest number;
* the operands where the run over all `2^32` operands found the largest errors;
* negative numbers (normal and subnormal), both zeros, both infinities, quiet and signalling
  NaNs of either sign with payloads;
* 300 positive operands of pseudo-random bits, and 60 of any bits, from a fixed seed;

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
  its own (`START`), and the result a number, a NaN or an infinity.

A register operand is loaded from memory (`ld.global.b32`), and a component through a
scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not
know its value.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes
it.

Both forms are also run on every one of the 2^32 operands by
`scripts/probes/lg2-exhaustive.c`, a program run by hand.

  lg2.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  lg2.py --record   print what the device gives beside what the section says
  lg2.py -O3        the same with the optimizer of the assembler on, which is not the model's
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
BOUND = Fraction(1, 2 ** 22)


# --- The reference ----------------------------------------------------------------------------

DIGITS = 80
CTX = Context(prec=DIGITS, rounding=ROUND_HALF_EVEN, Emax=10 ** 6, Emin=-10 ** 6)
MARGIN = Fraction(1, 10 ** 70)


def log2_interval(x):
    """Rationals `lo <= log2 x <= hi`, for a rational `x > 0`: exact for a power of two,
    otherwise `ln(x) / ln(2)` in `decimal` widened by `10^-70 * (1 + |log2 x|)`."""
    x = Fraction(x)
    e = floor_log2(x)
    if Fraction(2) ** e == x:
        return Fraction(e), Fraction(e)
    d = CTX.divide(Decimal(x.numerator), Decimal(x.denominator))
    y = Fraction(CTX.divide(CTX.ln(d), CTX.ln(Decimal(2))))
    w = MARGIN * (1 + abs(y))
    return y - w, y + w


def in_range(x):
    return Fraction(1, 2) < x < 2


def reach(x):
    """The numbers within the bound of some point of the interval of `log2 x`, for `x > 0`:
    `[lo - B, hi + B]` with the absolute bound, `[lo - B |lo|, hi + B |hi|]` with the
    relative one (the ends around a point `y` grow with `y`)."""
    lo, hi = log2_interval(x)
    if in_range(x):
        return lo - BOUND, hi + BOUND
    return lo - BOUND * abs(lo), hi + BOUND * abs(hi)


def flushed_in(neg, lo, hi):
    """A number of the format in `[lo, hi]` of the sign `neg` (or zero) below the smallest
    normal number in magnitude: one that `.ftz` makes a zero of that sign."""
    if neg:
        lo, hi = -hi, -lo
    c = max(lo, Fraction(0)) / F32.minsub
    c = -((-c.numerator) // c.denominator) * F32.minsub
    return c <= hi and c < F32.minnorm


def allows(ftz, a, got):
    """`got` is a result `lg2.approx{.ftz}.f32` may give for the bits `a`."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] == "nan":
        return y[0] == "nan"
    if x[0] == "inf":
        return y[0] == "nan" if x[1] else y == ("inf", False)
    if x[0] == "zero":
        return y == ("inf", True)
    if x[1] < 0:
        return y[0] == "nan"
    lo, hi = reach(x[1])
    if y[0] == "num":
        if ftz and abs(y[1]) < F32.minnorm:
            return False
        return lo <= y[1] <= hi
    if y[0] == "zero":
        return flushed_in(y[1], lo, hi) if ftz else lo <= 0 <= hi
    return False


def error(a, got, ftz):
    """The range of the operand (`in`, `low`, `high`, `sub`) and the error of the result
    in units of the bound of the range: `|r - y| / 2^-22` in `(0.5, 2)`, `|r - y| / (2^-22 |y|)`
    outside, against the middle of the interval of `log2 x`; None for a special operand or
    result."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] != "num" or x[1] < 0 or y[0] not in ("num", "zero"):
        return None
    lo, hi = log2_interval(x[1])
    v = (lo + hi) / 2
    rv = y[1] if y[0] == "num" else Fraction(0)
    if abs(x[1]) < F32.minnorm:
        kind = "sub"
    elif in_range(x[1]):
        kind = "in"
    else:
        kind = "low" if x[1] <= Fraction(1, 2) else "high"
    if kind == "in":
        return kind, float(abs(rv - v) / BOUND)
    return kind, float(abs(rv - v) / (BOUND * abs(v)))


# --- The cases ---------------------------------------------------------------------------------

def case(ftz, a, dst="reg", guard=None, regs=None):
    """One instruction: `lg2.approx{.ftz}.f32 dst, a`. `dst` is a register (`reg`), a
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
    return f"lg2.{mods(k)} {op}{where}{g}{types}"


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
    return f"{want[1]:#x}" if want[0] == "bits" else "a result within 2^-22 (absolute or relative) of log2 a"


def near(x):
    """The bits of the number of single precision nearest to the rational `x`."""
    x = Fraction(x)
    return 0 if x == 0 else encode(F32, round_to(F32, x, "rn"))


def operands():
    """The operands both forms are run with, as bits."""
    n = near
    two = Fraction(2)
    out = []
    # Every power of two of the format: log2 a is an integer.
    out += [n(two ** e) for e in range(-149, 128)]
    # Next to 1, where log2 a passes through zero; next to 0.5 and 2, where the bound
    # changes from absolute to relative.
    for c, k in [(n(1), 256), (n(Fraction(1, 2)), 16), (n(2), 16)]:
        out += [c + d for d in range(-k, k + 1)]
    # A grid: m * 2^e for every fifth e, and the range of the absolute bound more finely.
    out += [n(Fraction(8 + j, 8) * two ** e) for e in range(-149, 128, 5) for j in range(8)]
    out += [n(Fraction(256 + j, 256)) for j in range(256)]
    out += [n(Fraction(256 + j, 512)) for j in range(256)]
    # The edges of the format: subnormal numbers, the smallest normal number and its
    # neighbours, the largest number.
    out += [1, 2, 3, 0x7fffff, 0x7ffffe, 0x400000, 0x400001, 0x0a5a5a, 0x800000, 0x800001,
            0x7f7fffff, 0x7f7ffffe, 0x7f000000]
    # Where the run over all 2^32 operands found the largest errors (lg2-exhaustive.c).
    out += [0x3f075fff, 0x3ef3ffde, 0x40028060, 0x001e7e33]
    # Negative numbers, normal and subnormal.
    out += [b | F32.sign for b in (1, 0x7fffff, 0x400000, 0x800000, n(1), n(Fraction(1, 2)), n(2),
                                   n(Fraction(3, 2)), 0x7f7fffff)]
    # Zeros, infinities, NaNs.
    q = F32.inf | (1 << 22)
    out += [0, F32.sign, F32.inf, F32.inf | F32.sign, q, q | F32.sign, q | 0x12345,
            F32.inf | 1, F32.inf | F32.sign | 0x2a5, F32.inf | (1 << 21)]
    # Pseudo-random bits: positive finite numbers, and any.
    rng = random.Random(973220)
    inside = 0
    while inside < 300:
        b = rng.getrandbits(31)
        if 0 < b < F32.inf:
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
    consts = [k0f(0x3fc00000), k0f(0x40000000), k0f(0x3f800000), k0f(0x7fc12345), k0f(0xff800000),
              k0f(0x7f800000), k0f(0x00000003), k0f(0x80000003), k0f(0x80000000), k0f(0xbf800000),
              kdec("0.5"), kdec("0.1"), kdec("-2.75"), kdec("1000.0"), k0d(0x3fb999999999999a),
              k0d(0x7ff8000000000123), k0d(0x4010000000000000), k0d(0x3ff0000000000001)]
    CASES += [case(a=c, **K) for c in consts]
    for regs in [("b32", "f32"), ("f32", "b32"), ("b32", "b32")]:
        CASES.append(case(a=r(x), regs=regs, **K))
    CASES += [case(a=cr(x, "x"), **K), case(a=cr(x, "y"), **K),
              case(a=cr(x, "z", "v4"), **K), case(a=cr(x, "w", "v4"), **K)]
    CASES += [case(a=r(x), guard=True, **K), case(a=r(x), guard=False, **K),
              case(a=r(x), dst="same", **K), case(a=r(x), dst="same", guard=True, **K),
              case(a=r(x), dst="same", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with a
    # NaN result and an infinite one too.
    for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
        CASES += [case(a=r(x), dst=d, **K), case(a=r(x), dst=d, guard=True, **K),
                  case(a=r(x), dst=d, guard=False, **K), case(a=r(F32.inf | (1 << 22)), dst=d, **K),
                  case(a=r(0), dst=d, **K)]
# The example of the section: `lg2.approx.ftz.f32 la, a;`: in the forms above.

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
        body.append(f" {guard}lg2.{mods(k)} {dst}, {a};")
        body.append(f" mov.b32 %o32, {dst}; st.global.b32 [%buf+OUT+{32 * i}], %o32;")
        for j, o in enumerate(others):
            body.append(f" mov.b32 %o32, {o}; st.global.b32 [%buf+OUT+{32 * i + 8 * (j + 1)}], %o32;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "lg2.ptx"), os.path.join(TMP, "lg2.o")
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
    """A check of the code of the reference, not a reference for it: `log2_interval`
    against the host's `math.log2` in double precision (within an ulp or so of a double),
    which has to lie within `2^-50 * max(1, |log2 x|)` of the interval, on the positive
    operands of the probe and 20,000 more."""
    import math
    rng = random.Random(20261209)
    bad, total = 0, 0
    for a in OPS + [rng.getrandbits(31) for _ in range(20000)]:
        v = decode(F32, a)
        if v[0] != "num" or v[1] <= 0:
            continue
        total += 1
        lo, hi = log2_interval(v[1])
        h = Fraction(math.log2(v[1]))
        tol = Fraction(1, 2 ** 50) * max(1, abs(h))
        if not (lo - tol <= h <= hi + tol):
            bad += 1
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host's log2 on {total - bad} of {total} operands")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    worst = {f: {} for f in (False, True)}
    special = {f: {"zero": 0, "subnormal": 0} for f in (False, True)}
    if not record:
        fail = check_reference()
        print(f"ok    {len(OPS)} operands, each with both forms; {len(CASES)} cases in all")
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        note = ""
        if want[0] == "approx":
            er = error(operand_bits(k, k["a"]), d, k["ftz"])
            note = f"   (the device gives {d:#x}" + ("" if er is None else
                                                    f", {er[1]:.4f} of the bound ({er[0]})") + ")"
            if er is not None:
                w = worst[k["ftz"]].get(er[0], (-1.0, None))
                if er[1] > w[0]:
                    worst[k["ftz"]][er[0]] = (er[1], n)
                y = decode(F32, d)
                if y[0] == "zero":
                    special[k["ftz"]]["zero"] += 1
                elif y[0] == "num" and abs(y[1]) < F32.minnorm:
                    special[k["ftz"]]["subnormal"] += 1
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
    names = {"in": "in (0.5, 2), absolute", "low": "normal, at most 0.5, relative",
             "high": "normal, at least 2, relative", "sub": "subnormal, relative"}
    for ftz in (False, True):
        parts = "; ".join(f"{names[r]}: {w:.4f} ({c})" for r, (w, c) in sorted(worst[ftz].items()))
        print(f"ok    an observation: lg2.approx{'.ftz' if ftz else ''}.f32 among these cases: the "
              f"largest error in units of the bound, by the range of the operand: {parts}; "
              f"{special[ftz]['zero']} zero results, {special[ftz]['subnormal']} subnormal results")
    return fail


if __name__ == "__main__":
    sys.exit(main())
