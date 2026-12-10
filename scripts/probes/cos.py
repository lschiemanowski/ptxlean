#!/usr/bin/env python3
"""`cos` on the device (PTX ISA 9.7.3.19).

```
cos.approx{.2pi}{.ftz}.f32  d, a;
```

"Find the cosine of the angle a." This runs the two forms of the section that the `ptxas` at
hand takes, `cos.approx.f32` and `cos.approx.ftz.f32`, on the local GPU, the module assembled
by `ptxas -O0`, which is the toolchain the model is of, and tests every result against what
the section allows. `.2pi` is from PTX 9.5; the `ptxas` of CUDA 13.2 goes to `.version 9.2`
and does not parse it, which the probe checks first (`two_pi_rejected`): the module with
`cos.approx.ftz.f32` is taken, and the same with `cos.approx.2pi.ftz.f32` stops with the
diagnostic `Parsing error near 'pi'`, so the assembler does not know the qualifier at all (it
does not merely refuse it for the version); any other outcome fails the probe. The form
`cos.approx.2pi.ftz.f32` is defined from the spec only.

**The reference** is computed here, from the text of the spec and not from the model:
`cos x` with `mpmath` at 320 bits (`mpmath.cos`, whose argument reduction is done at the
precision it needs), widened by `2^-280` outward into an interval of rationals
(`cos_interval`); `x` is a number of single precision, converted exactly. `2π` and `100π`, the
ends of the ranges, are `mpmath.pi` at 320 bits, widened the same way; the probe fails if an
operand lies between the two ends of either (`range_of`), which none does. The rules taken
from the spec:

* the table of the section: `-Inf` and `+Inf` give a NaN, `-0.0` and `+0.0` give `+1.0`, a NaN
  gives a NaN; exactly these (which NaN is not fixed);
* "The maximum absolute error over input range": for `|x| <= 2π` a result `y` with
  `|y - cos x| <= 2^-20.4`, for `2π < |x| <= 100π` one with `|y - cos x| <= 2^-14.7`. The bounds
  are tested exactly as the text has them, with the distance `d` of `y` from the interval of
  the reference: `d^5 <= 2^-102` and `d^10 <= 2^-147` (`within_bound`). The model allows
  slightly more (each bound is replaced there by a rational above it, by less than `2^-32`
  relative), so a result that passes here is one the model allows. No infinity and no NaN is
  within a bound. The bound is absolute: a result of either sign, and a zero of either sign,
  is allowed where its value is within it (near the zeros of `cos`, at the odd multiples of
  `π/2`);
* "Outside of the range [-100pi .. +100pi] ... only best effort is provided. There are no
  defined error guarantees": there every result is allowed (the model has any encoding,
  `Instructions/Cos.lean`), but with `.ftz` none that is subnormal ("flushes subnormal inputs
  and results" holds for every operand); the probe observes what the device gives;
* "By default, subnormal numbers are supported. `cos.ftz.f32` flushes subnormal inputs and
  results to sign-preserving zero": without `.ftz` a subnormal operand is a number like any
  other (`cos x` is next to `1`), and a subnormal result is allowed where it is within the
  bound; with `.ftz` a subnormal operand is a zero of its sign, and the table gives `+1.0`;
  no result is subnormal, and a zero of a sign is allowed where `0` or a subnormal number of
  that sign is within the bound (`allows`).

For each form the probe prints, as observations, the largest error `|y - cos x|` in each of
the two ranges, as a power of two and with its operand; how many results were subnormal
numbers, `-0`, `+0`, above `1`, or numbers of the other sign than `cos x`; and, beyond `100π`,
how many results were NaN, how many outside `[-1, 1]`, and the largest error seen there.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does,
in both forms:

* a grid of sixteenths from -8 to 8;
* the numbers of single precision nearest to each multiple `n · π/2` with `|n| <= 200`, the
  whole range `[-100π, 100π]`; for odd `n` (the zeros of `cos`, where an absolute bound
  allows the most relative error) also the two numbers on either side of the nearest;
* the edges of the ranges: the two numbers on either side of `2π` and of `100π`, both signs;
* tiny operands, both signs: the smallest and the largest subnormal numbers, twice the
  smallest, the smallest normal number, `2^-30`, `2^-20`, `2^-12`;
* both zeros, both infinities, quiet and signalling NaNs of either sign with payloads;
* 300 operands of pseudo-random bits in `[-100π, 100π]`, 100 in `[-2π, 2π]`, 40 beyond
  `100π`, and 60 of any bits, from a fixed seed; and beyond `100π`: `400`, `1000`, `2^24`,
  `10^10`, `10^20`, `2^100`, the largest number, both signs;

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
  its own (`START`), and the result a number, a NaN or one near a zero of `cos`.

A register operand is loaded from memory (`ld.global.b32`), and a component through a
scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not
know its value.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes
it.

Both forms are also run on every one of the 2^32 operands by
`scripts/probes/cos-exhaustive.c`, a program run by hand.

  cos.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  cos.py --record   print what the device gives beside what the section says
  cos.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, math, os, random, re, struct, subprocess, sys
from fractions import Fraction
import mpmath

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F32 = af.F32
decode, encode, num, flush, round_to = af.decode, af.encode, af.num, af.flush, af.round_to
const_bits = af.const_bits
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec


# --- The reference ----------------------------------------------------------------------------

BITS = 320
MARGIN = Fraction(1, 2 ** 280)
mpmath.mp.prec = BITS


def frac(v):
    """An `mpmath` number as a Fraction, exactly."""
    sign, m, e, _ = mpmath.mpf(v)._mpf_
    return (-1 if sign else 1) * Fraction(m) * Fraction(2) ** e


def mp(x):
    return mpmath.mpf(x.numerator) / x.denominator


def cos_interval(x):
    """Rationals `lo <= cos x <= hi` for a rational `x` (not zero) with `|x| <= 2^128`: `mpmath`
    at 320 bits, widened by `2^-280`."""
    v = frac(mpmath.cos(mp(Fraction(x))))
    return v - MARGIN, v + MARGIN


PI = frac(mpmath.pi)
TWO_PI = (2 * PI - MARGIN, 2 * PI + MARGIN)
HUNDRED_PI = (100 * PI - MARGIN, 100 * PI + MARGIN)


def range_of(x):
    """The range of the section a number `x` is in: 'near' for `|x| <= 2π`, 'far' for
    `2π < |x| <= 100π`, None beyond. An `x` between the ends of the interval of `2π` or `100π`
    cannot be put in a range; it stops the probe."""
    a = abs(x)
    for (lo, hi), inside in ((TWO_PI, "near"), (HUNDRED_PI, "far")):
        if a <= lo:
            return inside
        if a <= hi:
            sys.exit(f"the operand {x} is too near an end of a range to be put in one")
    return None


def within_bound(rng, d):
    """`d >= 0` is at most the bound of the range, as the text has it: `2^-20.4` near,
    `2^-14.7` far."""
    if rng == "near":
        return d ** 5 <= Fraction(1, 2 ** 102)
    return d ** 10 <= Fraction(1, 2 ** 147)


def dist(y, lo, hi):
    """The distance of the rational `y` from `[lo, hi]`."""
    return max(Fraction(0), lo - y, y - hi)


def subnormal_near(neg, lo, hi):
    """The subnormal numbers of the sign `neg` nearest to `[lo, hi]` from below and above
    (values): one of them is the nearest of all."""
    u = F32.minsub
    out = []
    for q in (lo, hi):
        for k in (math.floor(q / u), math.ceil(q / u)):
            k = abs(k)
            k = min(max(k, 1), 2 ** 23 - 1)
            out.append(-k * u if neg else k * u)
    return out


def allows(ftz, a, got):
    """`got` is a result `cos.approx{.ftz}.f32` may give for the bits `a`."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] in ("nan", "inf"):
        return y[0] == "nan"
    if x[0] == "zero":
        return y == ("num", Fraction(1))
    rng = range_of(x[1])
    if rng is None:
        return not (ftz and y[0] == "num" and abs(y[1]) < F32.minnorm)
    if y[0] in ("nan", "inf"):
        return False
    lo, hi = cos_interval(x[1])
    if y[0] == "zero":
        if within_bound(rng, dist(Fraction(0), lo, hi)):
            return True
        return ftz and any(within_bound(rng, dist(v, lo, hi)) for v in subnormal_near(y[1], lo, hi))
    if ftz and abs(y[1]) < F32.minnorm:
        return False
    return within_bound(rng, dist(y[1], lo, hi))


def error(a, got, ftz):
    """For a number in a range and a result that is a number or a zero: the range and
    `|y - cos x|` as a float; None otherwise."""
    x = decode(F32, a)
    if ftz:
        x = flush(F32, x)
    y = decode(F32, got)
    if x[0] != "num" or y[0] not in ("num", "zero"):
        return None
    rng = range_of(x[1])
    yv = y[1] if y[0] == "num" else Fraction(0)
    lo, hi = cos_interval(x[1])
    return rng, float(abs(yv - (lo + hi) / 2))


PARSE_ERROR = "Parsing error near 'pi'"


def assemble_one(mods):
    """`ptxas -O0` on a module under `.version 9.2` whose kernel has `cos.MODS.f32 %d, %a`: None
    if it is taken, else the first diagnostic."""
    src = os.path.join(TMP, "twopi.ptx")
    open(src, "w").write(".version 9.2\n.target sm_120\n.address_size 64\n"
                         ".visible .entry k() { .reg .f32 %a, %d; mov.f32 %a, 0f3e800000;\n"
                         f" cos.{mods}.f32 %d, %a; ret; }}\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", os.devnull, src],
                       capture_output=True, text=True)
    if p.returncode == 0:
        return None
    m = re.search(r"(error|fatal) *: .*", p.stderr + p.stdout)
    return m.group(0) if m else "rejected without a message"


def two_pi_rejected():
    """What the probe establishes about `.2pi` (PTX 9.5) and the `ptxas` at hand: the same
    module without `.2pi` (`cos.approx.ftz.f32`) is taken, and with it the assembler stops with
    a parse error at `2pi` (`PARSE_ERROR`), that is, it does not know the qualifier at all,
    rather than knowing it and refusing it for the version or the target. Returns
    (True, message) if so, and (False, what was seen) otherwise."""
    control = assemble_one("approx.ftz")
    if control is not None:
        return False, f"the module without .2pi is rejected too ({control})"
    msg = assemble_one("approx.2pi.ftz")
    if msg is None:
        return False, "ptxas takes cos.approx.2pi.ftz.f32 under .version 9.2"
    if PARSE_ERROR not in msg:
        return False, f"ptxas rejects cos.approx.2pi.ftz.f32 with another diagnostic than the parse error: {msg}"
    return True, msg


# --- The cases ---------------------------------------------------------------------------------

def case(ftz, a, dst="reg", guard=None, regs=None):
    """One instruction: `cos.approx{.ftz}.f32 dst, a`. `dst` is a register (`reg`), a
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
    return f"cos.{mods(k)} {op}{where}{g}{types}"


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
    return allows(k["ftz"], operand_bits(k, k["a"]), got)


def show(want):
    return f"{want[1]:#x}" if want[0] == "bits" else "a result within the bound of cos a"


def near(x):
    """The bits of the number of single precision nearest to the rational `x`."""
    x = Fraction(x)
    return 0 if x == 0 else encode(F32, round_to(F32, x, "rn"))


def bits_of(v):
    return struct.unpack("<I", struct.pack("<f", v))[0]


def value(b):
    return struct.unpack("<f", struct.pack("<I", b))[0]


def operands():
    """The operands both forms are run with, as bits."""
    n = near
    two = Fraction(2)
    out = []
    # A grid of sixteenths from -8 to 8.
    out += [n(Fraction(k, 16)) for k in range(-128, 129)]
    # The multiples of π/2 in [-100π, 100π]; next to the zeros of cos, two neighbours on
    # either side too.
    for k in range(-200, 201):
        b = n(PI * k / 2)
        if k % 2 != 0:
            out += [b - 2, b - 1, b, b + 1, b + 2]
        else:
            out.append(b)
    # The edges of the ranges: two numbers on either side of 2π and of 100π, both signs.
    for c in (2 * PI, 100 * PI):
        b = n(c)
        below = b if Fraction(value(b)) < c else b - 1
        for e in (below - 1, below, below + 1, below + 2):
            out += [e, e | F32.sign]
    # Tiny operands of both signs.
    for b in [1, 2, (1 << 23) - 1, 1 << 23, n(two ** -30), n(two ** -20), n(two ** -12)]:
        out += [b, b | F32.sign]
    # Zeros, infinities, NaNs.
    q = F32.inf | (1 << 22)
    out += [0, F32.sign, F32.inf, F32.inf | F32.sign, q, q | F32.sign, q | 0x12345,
            F32.inf | 1, F32.inf | F32.sign | 0x2a5, F32.inf | (1 << 21)]
    # Beyond 100π.
    for x in [400, 1000, 2 ** 24, 10 ** 10, 10 ** 20, two ** 100, F32.maxf]:
        out += [n(x), n(x) | F32.sign]
    # Pseudo-random bits: in [-100π, 100π], in [-2π, 2π], beyond, and any.
    rng = random.Random(973219)
    for count, lo, hi in ((300, 0.0, 314.159), (100, 0.0, 6.283), (40, 314.16, 3.4e38)):
        got = 0
        while got < count:
            b = rng.getrandbits(32)
            v = value(b)
            if v == v and lo <= abs(v) <= hi:
                out.append(b)
                got += 1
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
    consts = [k0f(0x3fc00000), k0f(0x40490fdb), k0f(0xc0c90fdb), k0f(0x7fc12345), k0f(0xff800000),
              k0f(0x7f800000), k0f(0x00000003), k0f(0x80000000), k0f(0x439d1463), kdec("0.5"),
              kdec("0.1"), kdec("-2.75"), kdec("-300.5"), k0d(0x3fb999999999999a),
              k0d(0x7ff8000000000123), k0d(0x400921fb54442d18)]
    CASES += [case(a=c, **K) for c in consts]
    for regs in [("b32", "f32"), ("f32", "b32"), ("b32", "b32")]:
        CASES.append(case(a=r(x), regs=regs, **K))
    CASES += [case(a=cr(x, "x"), **K), case(a=cr(x, "y"), **K),
              case(a=cr(x, "z", "v4"), **K), case(a=cr(x, "w", "v4"), **K)]
    CASES += [case(a=r(x), guard=True, **K), case(a=r(x), guard=False, **K),
              case(a=r(x), dst="same", **K), case(a=r(x), dst="same", guard=True, **K),
              case(a=r(x), dst="same", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with a
    # NaN result and one near a zero of `cos` too (`π/2`, nearest; `cos` of it is
    # `-4.4 · 10^-8`).
    for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
        CASES += [case(a=r(x), dst=d, **K), case(a=r(x), dst=d, guard=True, **K),
                  case(a=r(x), dst=d, guard=False, **K), case(a=r(F32.inf | (1 << 22)), dst=d, **K),
                  case(a=r(0x3fc90fdb), dst=d, **K)]
# The example of the section: `cos.approx.ftz.f32 ca, a;`: in the forms above.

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
        body.append(f" {guard}cos.{mods(k)} {dst}, {a};")
        body.append(f" mov.b32 %o32, {dst}; st.global.b32 [%buf+OUT+{32 * i}], %o32;")
        for j, o in enumerate(others):
            body.append(f" mov.b32 %o32, {o}; st.global.b32 [%buf+OUT+{32 * i + 8 * (j + 1)}], %o32;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "cos.ptx"), os.path.join(TMP, "cos.o")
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


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    parsed_not, msg = two_pi_rejected()
    if not parsed_not:
        print(f"FAIL  {msg}; the unit says ptxas does not parse .2pi")
        fail = 1
    else:
        print(f"ok    ptxas takes cos.approx.ftz.f32 and does not parse cos.approx.2pi.ftz.f32 under "
              f".version 9.2 ({msg}): it does not know .2pi; that form is from the spec only")
    worst = {(f, g): (0.0, None) for f in (False, True) for g in ("near", "far")}
    counts = {f: {"subnormal": 0, "-0": 0, "+0": 0, "above 1": 0, "other sign": 0} for f in (False, True)}
    beyond = {f: {"cases": 0, "nan": 0, "outside [-1, 1]": 0, "largest error": (0.0, None)}
              for f in (False, True)}
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        note = ""
        if want[0] == "approx":
            a, ftz = operand_bits(k, k["a"]), k["ftz"]
            note = f"   (the device gives {d:#x})"
            x, y = decode(F32, a), decode(F32, d)
            if ftz:
                x = flush(F32, x)
            if y[0] == "num" and abs(y[1]) < F32.minnorm:
                counts[ftz]["subnormal"] += 1
            if y == ("zero", True):
                counts[ftz]["-0"] += 1
            if y == ("zero", False):
                counts[ftz]["+0"] += 1
            if y[0] == "num" and y[1] > 1:
                counts[ftz]["above 1"] += 1
            if x[0] == "num" and range_of(x[1]) is None:
                b = beyond[ftz]
                b["cases"] += 1
                if y[0] == "nan":
                    b["nan"] += 1
                elif y[0] == "inf" or abs(y[1]) > 1:
                    b["outside [-1, 1]"] += 1
                if y[0] in ("num", "zero"):
                    lo, hi = cos_interval(x[1])
                    yv = y[1] if y[0] == "num" else Fraction(0)
                    e = float(abs(yv - (lo + hi) / 2))
                    if e > b["largest error"][0]:
                        b["largest error"] = (e, n)
            else:
                er = error(a, d, ftz)
                if er is not None:
                    rng, e = er
                    if y[0] == "num" and (sum(cos_interval(x[1])) < 0) != (y[1] < 0):
                        counts[ftz]["other sign"] += 1
                    note = f"   (the device gives {d:#x}, error 2^{math.log2(e):.3f})" if e > 0 else \
                        f"   (the device gives {d:#x})"
                    if e > worst[(ftz, rng)][0]:
                        worst[(ftz, rng)] = (e, n)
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
        form = f"cos.approx{'.ftz' if ftz else ''}.f32"
        for rng, what in (("near", "[-2π, 2π] (bound 2^-20.4)"), ("far", "the rest of [-100π, 100π] (bound 2^-14.7)")):
            e, en = worst[(ftz, rng)]
            print(f"ok    an observation: {form} on {what}: the largest error is " +
                  (f"2^{math.log2(e):.3f} ({en})" if e > 0 else "0"))
        c = counts[ftz]
        print(f"ok    an observation: {form}: {c['subnormal']} subnormal results, {c['-0']} results -0, "
              f"{c['+0']} results +0, {c['above 1']} above 1, "
              f"{c['other sign']} results that are numbers of the other sign than cos a")
        b = beyond[ftz]
        e, en = b["largest error"]
        print(f"ok    an observation: {form} beyond 100π, {b['cases']} cases: {b['nan']} results NaN, "
              f"{b['outside [-1, 1]']} outside [-1, 1]; the largest error against cos a is "
              + (f"{e:.4g} ({en})" if e > 0 else "0"))
    return fail


if __name__ == "__main__":
    sys.exit(main())
