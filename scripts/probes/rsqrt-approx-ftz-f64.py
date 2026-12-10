#!/usr/bin/env python3
"""`rsqrt.approx.ftz.f64` on the device (PTX ISA 9.7.3.17).

```
rsqrt.approx.ftz.f64  d, a;
```

"Compute a double-precision (.f64) approximation of the square root reciprocal of a value.
The least significant 32 bits of the double-precision (.f64) destination d are all zeros."
The semantics: `tmp = a[63:32]; d[63:32] = 1.0 / sqrt(tmp); d[31:0] = 0x00000000`, the upper
word read in the 1.11.20 format. This runs the instruction on the local GPU, the module
assembled by `ptxas -O0`, which is the toolchain the model is of, and tests every result
against what the section allows.

**The reference** is written here from the text of the spec, on the bits, and not from the
model. The upper word `u` of the operand has a sign, an exponent field of 11 bits and a
mantissa of 20 bits. What the section fixes:

* a NaN upper word (exponent all ones, mantissa not zero) gives exactly `0x7fffffff00000000`
  ("Input NaNs map to a canonical NaN with encoding 0x7fffffff00000000");
* `+Inf` gives `+0.0`; `-Inf` gives a NaN, whose bits the section does not give (the sentence
  on the canonical NaN speaks of input NaNs): any NaN with the low word zero;
* a zero gives the infinity of its sign; a subnormal upper word (exponent zero, mantissa not
  zero) is flushed to the zero of its sign ("Subnormal inputs and results are flushed to
  sign-preserving zero"), and gives that infinity (the table);
* a negative normal upper word: the table has no row; the semantics give `1.0 / sqrt(tmp)` of
  a negative number, which is not real: a NaN, as `-Inf` and as `rsqrt.approx.f64` (9.7.3.16)
  give; any NaN with the low word zero;
* a positive normal upper word: the section gives "a fast approximation", and no bound. The
  probe asks what the model asks: the low word of the result is zero, and the result is a
  positive normal number. `1 / sqrt(t)` lies between `2^-512` and `2^511` for a normal `t`,
  far from the subnormal numbers, so no exact result is flushed. It prints, as an observation,
  the largest relative error it saw from `1 / sqrt(t)`, where `t` is the operand with its low
  word zero.

"`tmp = a[63:32]`" is tested by operands with the same upper word and another low word: the
upper words below with the low words `0x00000000`, `0x00000001`, `0x80000000` and
`0xffffffff`, and two of pseudo-random bits for each. So the operands include a NaN of double
precision whose upper word is an infinity (`0x7ff00000ffffffff`, `0xfff00000ffffffff`), and a
subnormal double whose upper word is a zero (`0x00000000ffffffff`); the section gives them the
results of their upper words.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does:

* the rows of the table, and NaNs of either sign, quiet and signalling, with payloads in the
  upper word, in the low word only, or in both;
* subnormal upper words, and zero upper words with a low word that is not zero;
* negative normal upper words;
* powers of four and of two and the numbers next to them, the smallest normal number, the
  largest number, and operands of pseudo-random bits from a fixed seed;

and:

* constants: `0d` constants of special values, decimal ones (one negative);
* registers of `.b64` as the source and as the destination;
* components of a `.v2 .f64` register as the source, also under a guard that holds and one
  that does not;
* a guard that holds and one that does not, on a register destination, also where the
  destination is the source;
* a component of a vector register as destination: the first and the second of a `.v2`,
  without a guard, with a guard that holds and with one that does not (`docs/deviations.md`,
  D1), each component with a starting value of its own, and with a NaN result.

A register operand is loaded from memory (`ld.global.b64`), and a component through a scalar
register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant (`0f`). The section has no such operand; the device's result is recorded, and the case
fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed and
the entry of `docs/deviations.md`; the model does not define those forms. Such a case is `ok`
as long as the device gives what was recorded, and fails when a later toolkit changes it.

Every one of the 2^32 upper words is run by `scripts/probes/rsqrt-approx-ftz-f64-exhaustive.c`,
a program run by hand.

  rsqrt-approx-ftz-f64.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  rsqrt-approx-ftz-f64.py --record   print what the device gives beside what the section says
  rsqrt-approx-ftz-f64.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, math, os, random, re, struct, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F64 = af.F64
decode, num, const_bits = af.decode, af.num, af.const_bits
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec

NAN = 0x7fffffff00000000
SIGN = 1 << 63


# --- The reference ----------------------------------------------------------------------------

def fields(a):
    return a >> 63, (a >> 52) & 0x7ff, (a >> 32) & 0xfffff


def fixed(a):
    """The one result the section gives for the operand `a`, or None where it gives a set."""
    s, e, m = fields(a)
    if e == 0x7ff:
        if m:
            return NAN
        return None if s else 0
    if e == 0:
        return (s << 63) | 0x7ff0000000000000
    return None


def a_nan(y):
    """A NaN with the low word zero."""
    _, ye, ym = fields(y)
    return y & 0xffffffff == 0 and ye == 0x7ff and ym != 0


def shaped(y):
    """A result for a positive normal upper word: low word zero, a positive normal number."""
    ys, ye, _ = fields(y)
    return y & 0xffffffff == 0 and ys == 0 and ye != 0x7ff and ye != 0


def allows(a, got):
    f = fixed(a)
    if f is not None:
        return got == f
    s, e, _ = fields(a)
    if s:
        return a_nan(got)          # -Inf, or a negative normal number
    return shaped(got)


def rel_error(a, got):
    """|r sqrt(t) - 1| in units of 2^-20, for a positive normal upper word and a result that is a
    number: `q = r^2 t` is exact, and `|sqrt(q) - 1| = |q - 1| / (sqrt(q) + 1)`."""
    t = decode(F64, a & ~0xffffffff)
    y = decode(F64, got)
    if fixed(a) is not None or a >> 63 or t[0] != "num" or y[0] != "num":
        return None
    q = y[1] * y[1] * t[1]
    return float(abs(q - 1) / (Fraction(math.sqrt(q)) + 1) * 2 ** 20)


# --- The cases ---------------------------------------------------------------------------------

def case(a, dst="reg", guard=None, regs=None):
    """One instruction: `rsqrt.approx.ftz.f64 dst, a`. `dst` is a register (`reg`), a component of
    a vector register (`comp:x`, `comp:y` of a `.v2`), or the register of `a` (`same`). `a` is a
    register, a component (`cr`) or a constant. `guard` is None, True or False. `regs` are the
    types of the registers of `dst` and `a`."""
    return {"a": a, "dst": dst, "guard": guard, "regs": regs or ("f64", "f64")}


def operand_bits(k, o):
    if o[0] in ("reg", "creg"):
        return o[1]
    return const_bits("f64", o[1])


def name(k):
    o = k["a"]
    if o[0] == "reg":
        op = f"{o[1]:#018x}"
    elif o[0] == "creg":
        op = f"{o[1]:#018x} in .{o[2]} of a .{o[3]}"
    else:
        op = f"const {o[1][1]}"
    where = {"reg": "", "same": " to a"}.get(k["dst"])
    if where is None:
        where = f" to .{k['dst'].split(':')[1]} of a .v2"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == ("f64", "f64") else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"rsqrt.approx.ftz.f64 {op}{where}{g}{types}"


BEFORE = af.BEFORE[64]
COMP_START = {"x": 0x1111111111111111, "y": 0x2222222222222222}


def before(k):
    if k["dst"] == "same":
        return operand_bits(k, k["a"])
    if k["dst"] == "reg":
        return BEFORE
    return COMP_START[k["dst"].split(":")[1]]


def spec(k):
    """('bits', b) for a guard that does not hold, or ('approx',) for a result the section
    allows."""
    if k["guard"] is False:
        return ("bits", before(k))
    return ("approx",)


def agrees(k, want, got):
    if want[0] == "bits":
        return got == want[1]
    return allows(operand_bits(k, k["a"]), got)


def show(k, want):
    if want[0] == "bits":
        return f"{want[1]:#x}"
    a = operand_bits(k, k["a"])
    f = fixed(a)
    if f is not None:
        return f"{f:#018x}"
    return "a NaN with the low word zero" if a >> 63 else "a positive normal number, the low word zero"


def uppers():
    """Upper words, as the operand with the low word zero."""
    two = Fraction(2)
    n = lambda x: num(F64, x) & ~0xffffffff
    out = []
    # The table: zeros, infinities; NaNs quiet and signalling, either sign, payloads.
    out += [0, SIGN, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
            0xfff8000000000000, 0x7ff0000100000000, 0xfff1234500000000, 0x7fffffff00000000,
            0xffffffff00000000]
    # Subnormal upper words: the smallest, the largest, others; either sign.
    out += [0x0000000100000000, 0x000fffff00000000, 0x0008000000000000, 0x800fffff00000000,
            0x8000000100000000, 0x0001234500000000]
    # Powers of four (whose root is exact) and of two, and their neighbours in 21 bits; either
    # sign (a negative normal number has no row in the table).
    for k in [-1022, -1021, -1000, -100, -2, -1, 0, 1, 2, 3, 100, 1000, 1022, 1023]:
        p = two ** k
        out += [n(p), n(-p), n(p) + (1 << 32), n(p) - (1 << 32) if k > -1022 else n(p)]
    for x in [3, Fraction(3, 2), 9, 10, Fraction(9, 64), Fraction(3, 1024), -7, 1000001,
              Fraction(-5, 4)]:
        out.append(n(x))
    # The ends of the format: the smallest normal number (1/sqrt is 2^511) and the largest
    # (1/sqrt about 2^-512), of either sign.
    out += [0x0010000000000000, 0x8010000000000000, 0x0010000100000000, 0x7fefffff00000000,
            0xffefffff00000000, 0x7fe0000000000000, 0xffe0000000000000]
    rng = random.Random(9731764)
    out += [rng.getrandbits(64) & ~0xffffffff for _ in range(60)]
    return list(dict.fromkeys(out))


UPPERS = uppers()
LOWS = [0x00000000, 0x00000001, 0x80000000, 0xffffffff]
# And two low words of pseudo-random bits for each upper word (review round 1: the low words
# compared were only these four).
_lrng = random.Random(9731765)
OPERANDS = list(dict.fromkeys(u | lo for u in UPPERS
                              for lo in LOWS + [_lrng.getrandbits(32), _lrng.getrandbits(32)]))
CASES = [case(r(a)) for a in OPERANDS]

x = num(F64, 4)
# Constants: `0d` and decimal.
CASES += [case(c) for c in
          [k0d(0x4010000000000000), k0d(0x4000000000000000), k0d(0x7ff8000000012345),
           k0d(0xfff0000000000000), k0d(0x7ff0000000000000), k0d(0x0000000000000003),
           k0d(0x8000000000000000), k0d(0x0000000000000000), k0d(0x7ff00000ffffffff),
           k0d(0x3ff8000012345678), kdec("2.25"), kdec("0.1"), kdec("-2.75")]]
# Registers of `.b64`.
for regs in [("b64", "f64"), ("f64", "b64"), ("b64", "b64")]:
    CASES.append(case(r(x), regs=regs))
# Components as the source.
CASES += [case(cr(x, "x")), case(cr(x, "y")), case(cr(0x3ff8000012345678, "y")),
          case(cr(x, "y"), guard=True), case(cr(x, "x"), guard=False)]
# Guards on a register destination; the destination as the source.
CASES += [case(r(x), guard=True), case(r(x), guard=False), case(r(x), dst="same"),
          case(r(x), dst="same", guard=True), case(r(x), dst="same", guard=False)]
# A component of a vector register as destination, with and without a guard; with a NaN and
# an infinity as result too.
for d in ["comp:x", "comp:y"]:
    CASES += [case(r(x), dst=d), case(r(x), dst=d, guard=True), case(r(x), dst=d, guard=False),
              case(r(0x7ff8000000000000), dst=d), case(r(SIGN), dst=d),
              case(r(0x7ff8000000000000), dst=d, guard=False)]
# The example of the section, `rsqrt.approx.ftz.f64 xi,x;`: in the forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register gets the
      value of the first. The first component keeps its value."""
    comp = k["dst"].partition(":")[2]
    if k["guard"] is False and comp == "y":
        return COMP_START["x"], "D1"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant. The model
# does not define it (`STRICTER`); the device's result is recorded (an RTX 5090 with CUDA 13.2,
# `ptxas -O0`). Each gives `+Inf`, also `0fc0400000`. Only the result is read: it is consistent
# with the constant's 32 bits extended with zeros as the low word (the upper word `+0`), but
# does not establish it; any placement that leaves a zero or subnormal upper word gives `+Inf`.
STRICT_CASES = [(case(k0f(c)), got) for c, got in
                [(0x40000000, 0x7ff0000000000000), (0x00000000, 0x7ff0000000000000),
                 (0x7f800000, 0x7ff0000000000000), (0xc0400000, 0x7ff0000000000000)]]


# --- The device --------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each), and
    where the results begin. A result has 16 bytes: the destination, and for a component the
    other component of its vector register."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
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
        body.append(f" ld.global.b64 {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, _ = o
            v = f"%va_{rt}"
            for c in ["x", "y"]:
                if c != comp:
                    body.append(f" mov.b64 {v}.{c}, {COMP_START[c]};")
            body.append(f" mov.b64 {v}.{comp}, {reg};")
            return f"{v}.{comp}"
        return reg

    for i, k in enumerate(cases):
        rd, ra = k["regs"]
        a = source(k["a"], ra)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        other = None
        if k["dst"] == "same":
            dst = a
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b64 {dst}, {BEFORE};")
        else:
            comp = k["dst"].split(":")[1]
            vec = f"%v_{rd}"
            for c in ["x", "y"]:
                body.append(f" mov.b64 {vec}.{c}, {COMP_START[c]};")
            other = f"{vec}.{'y' if comp == 'x' else 'x'}"
            dst = f"{vec}.{comp}"
        body.append(f" {guard}rsqrt.approx.ftz.f64 {dst}, {a};")
        body.append(f" mov.b64 %o64, {dst}; st.global.b64 [%buf+OUT+{16 * i}], %o64;")
        if other:
            body.append(f" mov.b64 %o64, {other}; st.global.b64 [%buf+OUT+{16 * i + 8}], %o64;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "rsqrtf64.ptx"), os.path.join(TMP, "rsqrtf64.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return [struct.unpack_from("<QQ", data, out + 16 * i) for i in range(len(cases))]


def observe(cases=None, opt="-O0"):
    """Every case with what the device gives: the destination, and the other component of the
    vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(cases), 1500):
        got += run(cases[i:i + 1500], runner, opt)
    return list(zip(cases, got))


def kept_other(k, other):
    """The other component of the vector register keeps its value."""
    if k["dst"].startswith("comp"):
        comp = k["dst"].split(":")[1]
        return other == COMP_START["y" if comp == "x" else "x"]
    return True


def check_reference():
    """A check of the code of the reference: the rows of the table, the NaN, the shape."""
    table = [(0x7ff0000000000000, 0), (0, 0x7ff0000000000000),
             (SIGN, 0xfff0000000000000), (0x800fffff00000000, 0xfff0000000000000),
             (0x000fffffffffffff, 0x7ff0000000000000), (0x7ff8000000000000, NAN),
             (0xfff0000100000000, NAN), (0x7ff00000ffffffff, 0)]
    bad = sum(1 for a, y in table if not allows(a, y))
    bad += sum(1 for a, y in table if allows(a, y ^ SIGN) or allows(a, y | 1))
    shapes = [(0x3ff0000000000000, 0x3ff0000000000000, True), (0x3ff0000000000000, 0, False),
              (0x3ff0000000000000, SIGN, False), (0x3ff0000000000000, 0x3ff0000000000001, False),
              (0x3ff0000000000000, 0x000fffff00000000, False), (0x3ff0000000000000, 0xbff0000000000000, False),
              (0x3ff0000000000000, 0x7ff0000000000000, False), (0x3ff0000000000000, NAN, False),
              (0xfff0000000000000, NAN, True), (0xfff0000000000000, 0xfff8000000000000, True),
              (0xfff0000000000000, 0xfff8000000000001, False), (0xfff0000000000000, 0, False),
              (0xc000000000000000, NAN, True), (0xc000000000000000, 0xbfe0000000000000, False),
              (0xc000000000000000, 0xfff0000000000000, False)]
    bad += sum(1 for a, y, w in shapes if allows(a, y) != w)
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference gives the table of the section and the shape of a result ({bad} differences)")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen, worst = 0, set(), (0.0, None)
    by_upper = {}
    if not record:
        fail = check_reference()
    for k, (d, other) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_other(k, other)
        note = ""
        if want[0] == "approx":
            a = operand_bits(k, k["a"])
            if k["a"][0] == "reg" and k["dst"] == "reg" and k["guard"] is None and k["regs"] == ("f64", "f64"):
                by_upper.setdefault(a >> 32, set()).add(d)
            e = rel_error(a, d)
            note = f"   (the device gives {d:#018x}" + ("" if e is None else f", relative error {e:.4f} * 2^-20") + ")"
            if e is not None and e > worst[0]:
                worst = (e, n)
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(k, want)}" +
                  ("" if kept_other(k, other) else f"; the other component is {other:#x}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(k, want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_other(k, other):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(k, want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(k, want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(k, want)}" +
                  ("" if kept_other(k, other) else f"; the other component is {other:#x}"))
            fail = 1
    differ = [u for u, ds in by_upper.items() if len(ds) > 1]
    if differ:
        print(f"FAIL  the result is not a function of the upper word for {len(differ)} upper words: "
              + ", ".join(f"{u:#010x}" for u in differ[:5]))
        fail = 1
    else:
        print(f"ok    the result is a function of the upper word: {len(by_upper)} upper words, "
              f"each with {len(LOWS) + 2} low words")
    print(f"ok    an observation: the largest relative error among these cases is {worst[0]:.4f} * 2^-20 ({worst[1]})")
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for (k, rec), (_, (d, _)) in zip(STRICT_CASES, observe([k for k, _ in STRICT_CASES], opt)):
        n = name(k)
        if record:
            print(f"    {n!r}: {d:#x}")
        elif d == rec:
            print(f"ok    {n}   (STRICTER: not defined; the device gives {d:#x}, as recorded)")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec and hex(rec)}")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
