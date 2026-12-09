#!/usr/bin/env python3
"""Floating-point `neg` on the device (PTX ISA 9.7.3.10).

```
neg{.ftz}.f32  d, a;
neg.f64        d, a;
```

"Negate the sign of a and store the result in d." This runs each of the three forms of the
section on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the
model is of, and compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model. An
operand is decoded into a `Fraction` (or a zero with its sign, an infinity, a NaN) by the
helpers of `scripts/probes/add-float.py`, and the result encoded back. The rules taken from
the spec:

* `d = -a`: a number, a zero or an infinity with its sign changed; nothing is rounded, so
  the result is a number of the format;
* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": a subnormal operand
  is a zero of its sign, whose negation is the zero of the other sign; a result is never
  subnormal then;
* "NaN inputs yield an unspecified NaN. Future implementations may comply with the IEEE 754
  standard by preserving payload and modifying only the sign bit": a NaN operand gives some
  NaN of the format, for both types (9.7.3: "Single-precision instructions return an
  unspecified NaN"; "NaN payloads are supported for double-precision instructions", which
  says no more than that a payload can be there). What the device gives is printed beside
  it, and whether it is the operand's NaN with the sign bit changed;
* a constant: `0f` and `0d` are the bits they spell; a decimal constant is a double; a
  double constant "is converted to the appropriate floating-point size" (4.5.2), to the
  nearest single for `.f32`.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this does,
in every form:

* both zeros; the smallest and the largest subnormal number of either sign, with `.ftz` and
  without; the smallest normal number; one; the largest number; both infinities;
* quiet and signalling NaNs of either sign, with payloads;
* operands of pseudo-random bits from a fixed seed;

and in each of the three forms:

* constants as the operand: `0f` and `0d` constants of these values (`0d` for `.f32` too,
  among them a NaN and one that is not a single), decimal ones;
* registers of the bit-size type of the size as the source and as the destination;
* components of vector registers as the source (`.v2`, and `.v4` for `.f32`);
* a guard that holds and one that does not, on a register destination, also where the
  destination is the source; the destination as the source;
* a component of a vector register as destination: the first and the second of a `.v2`,
  the third and the fourth of a `.v4` for `.f32`, without a guard, with a guard that holds
  and with one that does not (`docs/deviations.md`, D1), each other component with a
  starting value of its own, so that where a copied value comes from can be told; with a NaN
  result too.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component through a
scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not know
its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant in `neg.f64`. The section has no such operand; the device's result is recorded, and
the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed and
the entry of `docs/deviations.md`; the model does not define those forms. Such a case is `ok`
as long as the device gives what was recorded, and fails when a later toolkit changes it.

**The NaNs** are an observation and not a test: the section allows any NaN. The probe prints,
for each NaN result, the device's bits and whether they are the operand's with the sign bit
changed, and at the end a summary for each form and kind of operand (a register or a
constant). With `--record` it prints every result.

  neg-float.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  neg-float.py --record   print what the device gives beside what the section says
  neg-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import collections, importlib.util, os, random, re, struct, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F32, F64 = af.F32, af.F64
decode, encode, num, flush = af.decode, af.encode, af.num, af.flush
const_bits, is_nan = af.const_bits, af.is_nan
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec
BEFORE, OTHER = af.BEFORE, af.OTHER
# A starting value of its own for each component of a vector register, so that the source of
# a value copied into one can be told: the value of the destination before (`BEFORE`), the
# value of another component, or the result.
COMPS = ["x", "y", "z", "w"]
START = {32: {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444},
         64: {c: v | (v << 32) for c, v in {"x": 0x11111111, "y": 0x22222222,
                                             "z": 0x33333333, "w": 0x44444444}.items()}}


# --- The reference ----------------------------------------------------------------------------

def neg_values(f, ftz, a):
    """What the section gives for a decoded operand: a decoded value, or ('nan',)."""
    if ftz:
        a = flush(f, a)
    if a[0] == "nan":
        return ("nan",)
    if a[0] in ("inf", "zero"):
        return (a[0], not a[1])
    return ("num", -a[1])


def neg_bits(f, ftz, a):
    """The bits the section gives for the bits of the operand, or None for a NaN."""
    v = neg_values(f, ftz, decode(f, a))
    return None if v[0] == "nan" else encode(f, v)


# --- The cases ---------------------------------------------------------------------------------

def case(t, ftz, a, dst="reg", guard=None, regs=None):
    """One instruction: `neg{.ftz}.t dst, a`. `dst` is a register (`reg`), a component of a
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
    return f"neg.{mods(k)} {op}{where}{g}{types}"


def before(k):
    if k["dst"] == "same":
        return operand_bits(k, k["a"])
    if k["dst"].startswith("comp"):
        return START[width(k["t"])][k["dst"].split(":")[1]]
    return BEFORE[width(k["t"])]


def spec(k):
    """What the section gives: ('bits', b) for one result, ('nan',) for some NaN."""
    if k["guard"] is False:
        return ("bits", before(k))
    b = neg_bits(fmt(k["t"]), k["ftz"], operand_bits(k, k["a"]))
    return ("nan",) if b is None else ("bits", b)


def agrees(k, want, got):
    if want[0] == "bits":
        return got == want[1]
    return is_nan(fmt(k["t"]), got)


def show(want):
    return f"{want[1]:#x}" if want[0] == "bits" else "a NaN"


def nans(f):
    """Quiet and signalling NaNs of either sign, with payloads."""
    q = f.inf | (1 << (f.m - 1))
    return [q, q | f.sign, q | 0x12345, q | f.sign | 0x2a5, f.inf | 1, f.inf | f.sign | 1,
            f.inf | 0x12345, f.inf | f.sign | 0x12345, f.inf | (1 << (f.m - 2)),
            f.inf | ((1 << f.m) - 1), f.inf | f.sign | ((1 << f.m) - 1)]


def operands(f):
    """The operands every form of a type is run with, as bits."""
    out = [0, f.sign,                                   # both zeros
           1, f.sign | 1,                               # the smallest subnormal number
           (1 << f.m) - 1, f.sign | ((1 << f.m) - 1),   # the largest subnormal number
           2, 0x2a5,                                    # subnormal numbers
           1 << f.m, f.sign | (1 << f.m),               # the smallest normal number
           num(f, 1), num(f, -1), num(f, 2), num(f, Fraction(3, 4)),
           num(f, f.maxf), num(f, -f.maxf),             # the largest number
           f.inf, f.inf | f.sign]                       # both infinities
    out += nans(f)
    rng = random.Random(97310 + f.w)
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

# Operands and destinations, in each form.
for t, ftz in forms():
    K = dict(t=t, ftz=ftz)
    f = fmt(t)
    x = num(f, Fraction(-3, 2))
    nan = f.inf | (1 << (f.m - 1)) | 0x2a5
    bits_reg = f"b{width(t)}"
    # Constants: the values above, as `0f` (single precision) or `0d`, and decimal ones; for
    # `.f32` also `0d` constants, which are converted to the nearest single: among them 0.1,
    # a NaN, the smallest subnormal single (2^-149), 2^-150, which is the tie between zero and
    # it and is rounded to zero, and the double just above 2^-150, rounded to 2^-149.
    if t == "f32":
        consts = [k0f(b) for b in [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x807fffff,
                                   0x00800000, 0x3f800000, 0xbf800000, 0x7f7fffff, 0x7f800000,
                                   0xff800000] + nans(F32)]
        consts += [k0d(b) for b in [0x3ff0000000000000, 0x8000000000000000,
                                    0x3fb999999999999a, 0x7ff8000000000123, 0xfff0000000012345,
                                    0x36a0000000000000, 0x3690000000000000, 0x3690000000000001,
                                    0x7ff0000000000000]]
    else:
        consts = [k0d(b) for b in [0, 0x8000000000000000, 1, 0x8000000000000001,
                                   0x000fffffffffffff, 0x800fffffffffffff, 0x0010000000000000,
                                   0x3ff0000000000000, 0xbff0000000000000, 0x7fefffffffffffff,
                                   0x7ff0000000000000, 0xfff0000000000000] + nans(F64)]
    consts += [kdec("1.5"), kdec("0.1"), kdec("-2.75")]
    CASES += [case(a=c, **K) for c in consts]
    # Registers of the bit-size type.
    for regs in [(bits_reg, t), (t, bits_reg), (bits_reg, bits_reg)]:
        CASES.append(case(a=r(x), regs=regs, **K))
        CASES.append(case(a=r(nan), regs=regs, **K))
    # Components as the source.
    CASES += [case(a=cr(x, "x"), **K), case(a=cr(x, "y"), **K), case(a=cr(nan, "y"), **K)]
    if t == "f32":
        CASES += [case(a=cr(x, "z", "v4"), **K), case(a=cr(x, "w", "v4"), **K)]
    # Guards on a register destination; the destination as the source.
    for a in [x, nan]:
        CASES += [case(a=r(a), guard=True, **K), case(a=r(a), guard=False, **K),
                  case(a=r(a), dst="same", **K), case(a=r(a), dst="same", guard=True, **K),
                  case(a=r(a), dst="same", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with a NaN
    # result too.
    for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), dst=d, **K), case(a=r(x), dst=d, guard=True, **K),
                  case(a=r(x), dst=d, guard=False, **K), case(a=r(nan), dst=d, **K),
                  case(a=r(nan), dst=d, guard=True, **K), case(a=r(nan), dst=d, guard=False, **K)]
# The example of the section, `neg.ftz.f32 x,f0;`, is among the forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first. The first component
      keeps its value."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return START[width(k["t"])]["x"], "D1"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `neg.f64`. The model does not define it (`STRICTER`); the device's reading is recorded.
STRICT_CASES = [case("f64", False, k0f(c)) for c in [0x3f800000, 0x7f800000, 0x80000001]]


def strict_reading(k):
    """What the device was seen to give for a `0f` constant in `neg.f64`: the negation of the
    constant's 32 bits extended with zeros, read as a double (as for `add.f64`)."""
    return ("bits", neg_bits(F64, False, int(k["a"][1][1][2:], 16)))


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
            comps = COMPS[:2] if vec == "v2" else COMPS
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
            comps = COMPS[:2] if kind == "comp" else COMPS
            others = [c for c in comps if c != comp]
            for c in comps:
                body.append(f" mov.b{w} {vec}.{c}, {START[w][c]};")
            dst = f"{vec}.{comp}"
            others = [f"{vec}.{c}" for c in others]
        body.append(f" {guard}neg.{mods(k)} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "neg-float.ptx"), os.path.join(TMP, "neg-float.o")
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


def other_comps(k):
    """The other components of the vector register of a component destination, in order."""
    if not k["dst"].startswith("comp"):
        return []
    kind, comp = k["dst"].split(":")
    return [c for c in (COMPS[:2] if kind == "comp" else COMPS) if c != comp]


def kept_others(k, others):
    """The other components of the vector register keep their values."""
    w = width(k["t"])
    return all(o == START[w][c] for c, o in zip(other_comps(k), others))


def flipped(k, d):
    """The device's NaN is the operand's with the sign bit changed and nothing else."""
    f = fmt(k["t"])
    return d == operand_bits(k, k["a"]) ^ f.sign


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    nan_seen = collections.defaultdict(collections.Counter)
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        note = ""
        if want[0] == "nan":
            kind = "constant" if k["a"][0] == "const" else "register"
            how = "the operand's with the sign changed" if flipped(k, d) else f"{d:#x}"
            nan_seen[(mods(k), kind)][how] += 1
            note = f"   (the device's NaN: {d:#x}{', the operand with the sign changed' if flipped(k, d) else ''})"
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(k, want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the value of the first component; "
                      f"the section {show(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    for (form, kind), seen_ in sorted(nan_seen.items()):
        print(f"ok    an observation: the NaNs of neg.{form} from a {kind}: " +
              ", ".join(f"{h} ({c})" for h, c in sorted(seen_.items())))
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for k, (d, _) in observe(STRICT_CASES, opt):
        n, reading = name(k), strict_reading(k)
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
