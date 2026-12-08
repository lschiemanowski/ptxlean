#!/usr/bin/env python3
"""Floating-point `abs` on the device (PTX ISA 9.7.3.9).

```
abs{.ftz}.f32  d, a;
abs.f64        d, a;
```

"Take the absolute value of a and store the result in d": `d = |a|`. This runs each of the
three forms of the section on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model, on the
bits of the operand:

* a number, a zero or an infinity: `|a|`, which is the operand with its sign cleared. Nothing
  is rounded: the absolute value of a number of the format is one;
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero" (Notes, `sm_20+`): a
  subnormal operand is a zero of its sign, and the absolute value of that zero is `+0`. No
  result is subnormal but that of a subnormal operand, so there is nothing more to flush;
* without `.ftz` "subnormal numbers are supported": a subnormal operand gives its absolute
  value, a subnormal number;
* a NaN: "For abs.f32, NaN input yields unspecified NaN": some NaN of the format, what the
  device gives is printed beside it. "For abs.f64, NaN input is passed through unchanged":
  the bits of the operand, the sign too;
* a register a `mov` of a constant wrote just before, whose value the assembler knows: as a
  register;
* a constant: `0f` and `0d` are the bits they spell; a decimal constant is a double; a double
  constant "is converted to the appropriate floating-point size" (4.5.2), to the nearest
  single for `.f32`, a NaN with the upper bits of its payload, made quiet (the helpers of
  `scripts/probes/add-float.py`).

The cases, for each of the three forms: both zeros; the smallest and the largest subnormal
number of either sign; the smallest normal number of either sign; one and minus one; the
largest number of either sign; both infinities; quiet and signalling NaNs of either sign,
with payloads; numbers of pseudo-random bits from a fixed seed. And for each form: constants
(`0f`, `0d` and decimal; the smallest subnormal number of either sign; in single precision
a double that is not a single and NaNs of either kind; in double precision NaNs of either sign
and positive quiet NaNs with payloads); a register that a `mov` of a constant wrote just
before (a number, subnormal numbers, the smallest of either sign among them, NaNs, positive
quiet NaNs with payloads); registers of the bit-size type of the
size as the source and as the destination; the destination the same register as the source,
without a guard and under one that holds and one that does not; a guard that holds and one
that does not on a register destination; a component of a vector register as the source
(`.x` and `.y` of a `.v2`, and `.z` and `.w` of a `.v4` with `.f32`), without a guard and
under one that holds and one that does not; a component as
destination, the same components, without a guard, under a guard that holds and under one
that does not (`docs/deviations.md`, D1), with a NaN operand too. Each component of a vector
register starts with a value of its own (`COMP`), and the destination with `BEFORE`, so that
the source of a copied value can be told.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component through a
scalar register and a `mov`, so that the assembler does not know its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant (`0f`) in `abs.f64`. The section has no such operand; the device's result is
recorded, and the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms (D1), or gives
them no meaning at run time (D21, `abs.f64` of a NaN). Such a case is `ok` as long as the
device gives what was recorded, and fails when a later toolkit changes it. The NaN a case of
`abs.f32` gives is printed beside it, and so is the result of every case of `abs.f64` of a
NaN.

  abs-float.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  abs-float.py --record   print what the device gives beside what the section says
  abs-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, random, re, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F32, F64 = af.F32, af.F64
decode, num, const_bits, is_nan = af.decode, af.num, af.const_bits, af.is_nan
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec

BEFORE = {32: 0x0D0C0B0A, 64: 0x0D0C0B0A0D0C0B0A}
# The value each component of a vector register starts with, other than the destination.
COMP = {32: {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444},
        64: {"x": 0x1111111111111111, "y": 0x2222222222222222}}


# --- The reference ------------------------------------------------------------------------------

def abs_bits(f, ftz, a):
    """The bits the section gives for the bits `a` of the operand; None for some NaN."""
    v = decode(f, a)
    if v[0] == "nan":
        return a if f is F64 else None
    if ftz and v[0] == "num" and abs(v[1]) < f.minnorm:
        return 0
    return a & (f.sign - 1)


# --- The cases ----------------------------------------------------------------------------------

def case(t, ftz, a, dst="reg", guard=None, regs=None):
    """One instruction: `abs{.ftz}.t dst, a`. `dst` is a register (`reg`), a component of a
    vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a `.v4`), or the
    register of `a` (`same`). `a` is a register, a component (`cr`) or a constant. `guard` is
    None, True or False. `regs` are the types of the registers of `dst` and `a`."""
    return {"t": t, "ftz": ftz, "a": a, "dst": dst, "guard": guard, "regs": regs or (t, t)}


def width(t):
    return 32 if t == "f32" else 64


def fmt(t):
    return F32 if t == "f32" else F64


def mods(k):
    return ".".join(x for x in ["ftz" if k["ftz"] else None, k["t"]] if x)


def kr(v): return ("kreg", v)


def operand_bits(k, o):
    if o[0] in ("reg", "creg", "kreg"):
        return o[1]
    return const_bits(k["t"], o[1])


def name(k):
    w = width(k["t"])
    o = k["a"]
    if o[0] == "reg":
        op = f"{o[1]:#0{w // 4 + 2}x}"
    elif o[0] == "creg":
        op = f"{o[1]:#0{w // 4 + 2}x} in .{o[2]} of a .{o[3]}"
    elif o[0] == "kreg":
        op = f"{o[1]:#0{w // 4 + 2}x} moved into the register"
    else:
        op = f"const {o[1][1]}"
    where = {"reg": "", "same": " to a"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    t = k["t"]
    types = "" if k["regs"] == (t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"abs.{mods(k)} {op}{where}{g}{types}"


def before(k):
    if k["dst"] == "same":
        return operand_bits(k, k["a"])
    return BEFORE[width(k["t"])]


def spec(k):
    """What the section gives: ('bits', b) for one result, ('nan',) for some NaN."""
    if k["guard"] is False:
        return ("bits", before(k))
    b = abs_bits(fmt(k["t"]), k["ftz"], operand_bits(k, k["a"]))
    return ("nan",) if b is None else ("bits", b)


def agrees(k, want, got):
    if want[0] == "bits":
        return got == want[1]
    return is_nan(fmt(k["t"]), got)


def show(want):
    return f"{want[1]:#x}" if want[0] == "bits" else "a NaN"


def operands(f):
    """The operands every form of a type is run with, as bits."""
    n = lambda x: num(f, x)
    s = f.sign
    out = [0, s,                                   # both zeros
           1, s | 1,                               # the smallest subnormal number
           (1 << f.m) - 1, s | ((1 << f.m) - 1),   # the largest subnormal number
           1 << f.m, s | (1 << f.m),               # the smallest normal number
           n(1), n(-1), n(2), n(-3),
           n(f.maxf), n(-f.maxf),                  # the largest number of either sign
           f.inf, f.inf | s]                       # both infinities
    # NaNs: quiet and signalling, of either sign, with payloads.
    q = f.inf | (1 << (f.m - 1))
    out += [q, q | s, q | 0x12345, q | s | 0x2a5, f.inf | 1, f.inf | s | 1, f.inf | 0x12345,
            f.inf | s | 0x12345, f.inf | (1 << (f.m - 2)), f.inf | s | ((1 << f.m) - 1),
            f.inf | ((1 << f.m) - 1), q | (0x5a5a5 << 4)]
    rng = random.Random(97309 + f.w)
    out += [rng.getrandbits(f.w) for _ in range(24)]
    return list(dict.fromkeys(out))


def forms():
    """The three forms of the section: (type, ftz)."""
    return [("f32", False), ("f32", True), ("f64", False)]


O32, O64 = operands(F32), operands(F64)
CASES = []
for t, ftz in forms():
    for a in (O32 if t == "f32" else O64):
        CASES.append(case(t, ftz, r(a)))

for t, ftz in forms():
    K = dict(t=t, ftz=ftz)
    f = fmt(t)
    x = num(f, -2)
    sub = f.sign | 3                              # a negative subnormal number
    nan = f.inf | f.sign | 1                      # a negative signalling NaN
    q = f.inf | (1 << (f.m - 1))                  # the positive quiet NaN without payload
    # Positive quiet NaNs with payloads: the NaNs `abs.f64` passes through on every path.
    pq = [q, q | 0x12345, f.inf | ((1 << f.m) - 1), q | (0x5a5a5 << 4)]
    bits_reg = f"b{width(t)}"
    # Constants.
    if t == "f32":
        consts = [k0f(0xc0800000), k0f(0x40000000), k0f(0x80000000), k0f(0x00000001),
                  k0f(0x80000001), k0f(0x80000003),
                  k0f(0x807fffff), k0f(0xff800000), k0f(0xff7fffff), k0f(0x7fc12345), k0f(0xffc00001),
                  k0f(0xff800001), k0f(0x7f800001), kdec("2.25"), kdec("-2.75"), kdec("0.1"),
                  k0d(0xbfb999999999999a), k0d(0x8000000000000000), k0d(0xfff8000000000123),
                  k0d(0xfff0000000000001), k0d(0xc010000000000000)]
    else:
        consts = [k0d(0xc010000000000000), k0d(0x4000000000000000), k0d(0x8000000000000000),
                  k0d(0x8000000000000003), k0d(0xfff0000000000000), k0d(0xffefffffffffffff),
                  k0d(0x7ff8000000012345), k0d(0xfff8000000000123), k0d(0xfff0000000000001),
                  k0d(0x7ff0000000000001), k0d(0x0000000000000001), k0d(0x8000000000000001),
                  kdec("2.25"), kdec("-2.75"), kdec("0.1")] + [k0d(v) for v in pq]
    CASES += [case(a=c, **K) for c in consts]
    # A register that a `mov` of a constant wrote just before: its value is one the assembler
    # knows.
    CASES += [case(a=kr(v), **K) for v in [x, sub, 1, f.sign | 1,
                                           f.inf | f.sign | (1 << (f.m - 1)) | 0x123,
                                           f.inf | 1, nan] + pq]
    # Registers of the bit-size type.
    for regs in [(bits_reg, t), (t, bits_reg), (bits_reg, bits_reg)]:
        CASES += [case(a=r(x), regs=regs, **K), case(a=r(nan), regs=regs, **K)]
    # Components as the source.
    CASES += [case(a=cr(x, "x"), **K), case(a=cr(x, "y"), **K), case(a=cr(nan, "y"), **K)]
    if t == "f32":
        CASES += [case(a=cr(x, "z", "v4"), **K), case(a=cr(sub, "w", "v4"), **K)]
    # Components as the source under a guard that holds and one that does not.
    for g in (True, False):
        CASES += [case(a=cr(x, "x"), guard=g, **K), case(a=cr(x, "y"), guard=g, **K),
                  case(a=cr(pq[1], "y"), guard=g, **K)]
        if t == "f32":
            CASES += [case(a=cr(sub, "w", "v4"), guard=g, **K)]
    # Positive quiet NaNs from components and registers of the bit-size type, under a guard.
    CASES += [case(a=cr(v, "x"), **K) for v in pq] + \
             [case(a=r(v), regs=(bits_reg, bits_reg), **K) for v in pq] + \
             [case(a=r(v), guard=True, **K) for v in pq]
    # Guards on a register destination; the destination as the source.
    for a in [x, sub, nan]:
        CASES += [case(a=r(a), guard=True, **K), case(a=r(a), guard=False, **K),
                  case(a=r(a), dst="same", **K), case(a=r(a), dst="same", guard=True, **K),
                  case(a=r(a), dst="same", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with a NaN
    # operand too.
    for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), dst=d, **K), case(a=r(x), dst=d, guard=True, **K),
                  case(a=r(x), dst=d, guard=False, **K), case(a=r(nan), dst=d, **K)]
# The example of the section, `abs.ftz.f32 x,f0;`: in the forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k, opt="-O0"):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`COMP`: each
      component starts with a value of its own). The first component keeps its value, and so
      do the components that are not the destination.
    * D21: `abs.f64` of a NaN, which the section passes through unchanged. Where the assembler
      evaluates the instruction itself, the operand being a constant, or a register a `mov`
      of a constant wrote with `-O3`, the result is the NaN with its sign cleared, a
      signalling one not made quiet. Otherwise the device makes a signalling NaN quiet (bit
      51) and keeps its sign and payload, and passes a quiet NaN through, which is what the
      section says. Observed on 2026-12-08, CUDA 13.2, with `-O0` and `-O3`."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return COMP[width(k["t"])]["x"], "D1"
    a = operand_bits(k, k["a"])
    if k["t"] == "f64" and k["guard"] is not False and is_nan(F64, a):
        if k["a"][0] == "const" or (k["a"][0] == "kreg" and opt != "-O0"):
            return a & (F64.sign - 1), "D21"
        return a | (1 << 51), "D21"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `abs.f64`. The model does not define it (`STRICTER`); the device's reading is recorded:
# its 32 bits extended with zeros, as for `add.f64` and `sqrt.rnd.f64`.
STRICT_CASES = [case("f64", False, k0f(c)) for c in [0xc0800000, 0xff800000, 0x80000000]]


# --- The device ---------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each), and
    where the results begin. A result has 32 bytes: the destination, and for a component the
    other components of its vector register."""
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
        if o[0] == "kreg":
            body.append(f" mov.b{w} {reg}, {o[1]:#x};")
            return reg
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, vec = o
            v = f"%{'va' if vec == 'v2' else 'wa'}_{rt}"
            comps = ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]
            for c in comps:
                if c != comp:
                    body.append(f" mov.b{w} {v}.{c}, {COMP[w][c]};")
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
            for c in comps:
                if c != comp:
                    body.append(f" mov.b{w} {vec}.{c}, {COMP[w][c]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}abs.{mods(k)} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "abs.ptx"), os.path.join(TMP, "abs.o")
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
    """Every case with what the device gives: the destination, and the other components of the
    vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(cases), 1500):
        got += run(cases[i:i + 1500], runner, opt)
    return list(zip(cases, got))


def kept_others(k, others):
    """The other components of the vector register keep the values they started with."""
    if k["dst"].startswith("comp"):
        kind, comp = k["dst"].split(":")
        comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
        rest = [c for c in comps if c != comp]
        return all(o == COMP[width(k["t"])][c] for o, c in zip(others, rest))
    return True


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        note = f"   (the device's NaN: {d:#x})" if want[0] == "nan" else ""
        if k["t"] == "f64" and want[0] == "bits" and k["guard"] is not False and is_nan(F64, d):
            note = f"   (the device's NaN: {d:#x}, the operand's unchanged)"
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k, opt) and not agrees(k, want, deviates(k, opt)[0]):
            rec, entry = deviates(k, opt)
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
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for k, (d, _) in observe(STRICT_CASES, opt):
        n = name(k)
        reading = abs_bits(F64, False, int(k["a"][1][1][2:], 16))
        if record:
            print(f"    {n!r}: {d:#x},   with the 32 bits extended with zeros {reading:#x}")
        elif d == reading:
            print(f"ok    {n}   (STRICTER: not defined; the device reads the constant's 32 bits "
                  f"extended with zeros and gives {d:#x})")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {reading:#x}")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
