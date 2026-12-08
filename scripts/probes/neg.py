#!/usr/bin/env python3
"""Integer `neg` on the device (PTX ISA 9.7.1.12).

```
neg.type  d, a;      .type = { .s8x4, .s16, .s32, .s64 }
```

"Negate the sign of a and store the result in d": `d = -a`; for `.s8x4` the four quarter
words of `a` "are then negated in parallel", `d[i] = -iA[i]`. "Only for signed integers."
This runs `neg` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the section and not from the model: `-a` cut
to the type, or to the element, as the C of the semantics blocks of integer `add`, `sub` and
`mul` is read (`PTXLean/Instructions/Neg.lean` says why), so that the negation of the
smallest number is that number. What the device gives for the cases in which the
instruction is executed and whose form the model defines is written into
`Tests/Instructions/NegVectors.lean` (`scripts/probes/neg-vectors.py`), where the model's
value is checked against it; so the device is compared with the spec as read here, and for
those cases the model with the device. The cases under a guard that does not hold are
compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each scalar type every value of `edges(n)` from a register: 0, 1, 2, the largest and
  the smallest number of the type and their neighbours, the largest unsigned number,
  patterns of alternating bits, and two of mixed bits;
* for `.s8x4` every element value of `lane_edges()` in every element, with the other
  elements of the word other values, and words whose elements are all the smallest number,
  all zero or all one, so that an element is negated alone and with no borrow between
  elements; `.s8x4` is from PTX 9.2 and "supported on following family-specific
  architectures: sm_107f or higher in the same family, sm_120f or higher in the same
  family": its kernel has `.target sm_120f`, which the RTX 5090 runs;
* constants, for the scalar types: within the type, at its edges (the smallest number
  written as a negative number and as its bits), and ones that are not values of the type
  (`2^n` and more, negative ones below the smallest number), of which an integer constant
  gives its low `n` bits ("converted to the appropriate size", 4.5.1), and `WARP_SZ`.
  `.s8x4` takes no constant: `ptxas` refuses one (`scripts/probes/instructions.sh`,
  `neg-s8x4-constant`);
* registers of every integer and bit-size type of the size as the source and as the
  destination;
* a source in a register of the bit-size type that a floating-point instruction wrote
  (`ld.global.f32`, `add.f32`, `ld.global.f64`, `add.f64`, `add.rn.f16` of `-0.0`, and with
  `.s8x4` `add.rn.f16x2` of two `-0.0`), whose bits the section negates; every result
  depends on those bits, so that a value converted from the floating-point number would
  show (for `shl.b64` the assembler converts such a register, `docs/deviations.md`, D17);
* a guard that holds and one that does not, and a component of a vector register as
  destination, with a guard and without: under a guard that is false the device leaves
  the value of the first component in the second (`docs/deviations.md`, D1); a component
  of a vector register as the source;
* the destination as the source, and the two examples of the section.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

After the device, `ptxas` alone is asked from which version and for which targets it takes
`neg.s32` and `neg.s8x4` (`GATE_FORMS`), which is compared with what the section says of
them. `sm_107f`, the other family the section names, this `ptxas` does not know.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  neg.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  neg.py --record   print what the device gives beside what the section says
  neg.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "neg"

SCALAR = ["s16", "s32", "s64"]
PACKED = ["s8x4"]
TYPES = PACKED + SCALAR
# The elements of a type: how many, and how wide.
LANES = {**{t: (1, int(t[1:])) for t in SCALAR}, "s8x4": (4, 8)}
WIDTH = {t: n * w for t, (n, w) in LANES.items()}


def regtype(t):
    """The type of the registers of an instruction of type `t`: "For instruction type
    .s8x4, operands d and a have type .b32"."""
    return "b32" if t in PACKED else t


def target(t):
    """The target of the kernel: `.s8x4` needs `sm_120f`."""
    return "sm_120f" if t in PACKED else "sm_120"


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"u{w}", f"s{w}", f"b{w}"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
def x(v): return ("hex", v)          # an integer constant, written in hexadecimal
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `neg.t dst, a`. `dst` is a register (`reg`), the second component
    of a `.v2` register (`comp`), its first component (`first`), or the register of `a`
    (`same`). `a` is a register, a constant, or a component of a `.v2` register
    (`("creg", v)`). `guard` is None, True (a guard that holds) or False (one that does
    not). `regs` are the types of the registers of `dst` and `a`. `fl` names the
    floating-point instruction that writes `a` (a register of the bit-size type):
    `ld.f32`, `add.f32`, `ld.f64`, `add.f64`, `add.f16` or `add.f16x2`."""
    q = regtype(t)
    return {"t": t, "a": a, "dst": dst, "guard": guard, "regs": regs or (q, q), "fl": fl}


def bits(t, o):
    """A source as an instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o
    assert kind in ("reg", "creg", "int", "hex", "warp")
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**WIDTH[t] - 1)


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "hex": lambda: f"{v:#x}", "warp": lambda: "WARP_SZ"}[kind]()


def name(k):
    t, o = k["t"], k["a"]
    kind = o[0]
    if kind == "reg":
        a = f"{bits(t, o):#x}"
        if k["fl"]:
            a += f" written by {k['fl']}"
    elif kind == "creg":
        a = f"{bits(t, o):#x} in a component"
    else:
        a = f"const {text(o)}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the source"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    q = regtype(t)
    types = "" if k["regs"] == (q, q) else " with registers " + ", ".join("." + y for y in k["regs"])
    return f"{OP}.{t} {a}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"] == "same":
        return bits(k["t"], k["a"])
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def element(t, v, i):
    """Element `i` of the bits `v`, as a signed number."""
    n, w = LANES[t]
    y = (v >> (w * i)) & (2**w - 1)
    return y - 2**w if y >= 2**(w - 1) else y


def spec(k):
    """The result the section gives, as the bits of the destination: for each element its
    negation, `-iA[i]`, cut to the width of the element."""
    if k["guard"] is False:
        return before(k)
    t = k["t"]
    n, w = LANES[t]
    a = bits(t, k["a"])
    out = 0
    for i in range(n):
        out |= (-element(t, a, i) & (2**w - 1)) << (w * i)
    return out


def edges(w):
    """The values of a scalar type of width `w` the forms are run with."""
    m = 2**w - 1
    return list(dict.fromkeys(v & m for v in [
        0, 1, 2, 2**(w - 1) - 2, 2**(w - 1) - 1, 2**(w - 1), 2**(w - 1) + 1, 2**w - 1,
        2**w - 2, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0xDEADBEEFCAFEF00D,
        0x0123456789ABCDEF]))


def lane_edges():
    """The element values of `.s8x4`."""
    return [0, 1, 2, 0x7E, 0x7F, 0x80, 0x81, 0xFF, 0xFE, 0x55]


def words():
    """Words of `.s8x4`: every element value in every element, the other elements filled
    with other values of the list, shifted, so that elements next to each other differ;
    and words whose four elements are one value, where a borrow from one element into the
    next would change every element above the first."""
    e = lane_edges()
    out = []
    for i in range(4):
        for p, y in enumerate(e):
            a = 0
            for j in range(4):
                a |= (y if j == i else e[(p + 3 * j + 1) % len(e)]) << (8 * j)
            out.append(a)
    out += [0x80808080, 0x00000000, 0x01010101, 0xFFFFFFFF, 0x7F7F7F7F, 0x00800080,
            0x80000080, 0x01800001]
    return list(dict.fromkeys(out))


def consts(w):
    """Constants for a type of width `w`: values of the type, and ones whose low `w` bits
    are taken."""
    out = [c(0), c(1), c(2), c(-1), c(-2), c(7), c(2**(w - 1) - 1), c(-2**(w - 1)),
           x(2**(w - 1)), c(-2**(w - 1) + 1), x(2**w - 1)]
    if w < 64:
        out += [c(2**w), c(2**w + 3), c(2**w + 2**(w - 1)), c(-2**w - 1), c(-2**(w - 1) - 1),
                c(2**63), x(2**64 - 1)]
    else:
        out += [c(-2**63 + 1), c(2**63 + 5)]
    return list(dict.fromkeys(out))


CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    q = regtype(t)
    big, low = 0xDEADBEEFCAFEF00D & m, 2**(w - 1) if t in SCALAR else 0x80808080
    if t in PACKED:
        for v in words():
            CASES.append(case(t, r(v)))
    else:
        for v in edges(w):
            CASES.append(case(t, r(v)))
        # Constants, and `WARP_SZ`.
        CASES += [case(t, k) for k in consts(w)] + [case(t, WARP)]
        if w == 16:
            # The example of the header of `Neg.lean`: 70000, whose low 16 bits are 4464.
            CASES.append(case(t, c(70000)))
        # Registers of the other integer and bit-size types of the size, as the source and
        # as the destination; with the smallest number and with another.
        for v in (low, big):
            for o in same_size(w):
                for d in same_size(w):
                    if (d, o) != (q, q):
                        CASES.append(case(t, r(v), regs=(d, o)))
    # A source that a floating-point instruction wrote, in a register of the bit-size
    # type: its bits are negated, and every result depends on them.
    fls = {16: ["add.f16"], 32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}[w]
    if t in PACKED:
        fls = fls + ["add.f16x2"]
    vals = {16: [0x4200, 0xBC00, 0x3C00, 0x8001],
            32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000, 0x3C00C200, 0xCF000000,
                 0x00000003],
            64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000,
                 0xC3E0000000000000, 0x0000000000000005]}[w]
    if t in PACKED:
        vals = vals + [0x80008000, 0xBC003C00]
    for fl in fls:
        for v in vals:
            CASES.append(case(t, r(v), regs=(q, f"b{w}"), fl=fl))
    # Guards, components of a vector register, the destination as the source.
    for v in (big, low):
        CASES += [case(t, r(v), guard=True), case(t, r(v), guard=False),
                  case(t, r(v), dst="comp"), case(t, r(v), dst="first"),
                  case(t, ("creg", v)),
                  case(t, r(v), dst="same"), case(t, r(v), dst="same", guard=True),
                  case(t, r(v), dst="same", guard=False)]
    CASES += [case(t, r(big), dst="comp", guard=True), case(t, r(big), dst="comp", guard=False),
              case(t, r(big), dst="first", guard=True), case(t, r(big), dst="first", guard=False)]
    if t not in PACKED:
        CASES += [case(t, c(-3), guard=True), case(t, c(-3), guard=False),
                  case(t, c(-2**(w - 1)), guard=True)]
# The examples of the section: `neg.s32 r0,a;`, `neg.s8x4 p, q;`.
CASES += [case("s32", r(0xFFFFFFFF)), case("s8x4", r(0x7F80FF01))]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value.
    'neg.s16 0xf00d to a component under a false guard': (0x1111, "D1"),
    'neg.s32 0xcafef00d to a component under a false guard': (0x11111111, "D1"),
    'neg.s64 0xdeadbeefcafef00d to a component under a false guard': (0x1111111111111111, "D1"),
    'neg.s8x4 0xcafef00d to a component under a false guard': (0x11111111, "D1"),
}

# From which version and for which targets `ptxas` takes a form. The section: "neg.s8x4
# introduced in PTX ISA version 9.2", "neg.s8x4 is supported on following family-specific
# architectures: sm_107f or higher in the same family, sm_120f or higher in the same
# family"; the rest "introduced in PTX ISA version 1.0", "supported on all target
# architectures". An architecture-specific target (`sm_120a`) has the features of its
# family (`TargetRule.family`, `PTXLean/Core/Config/Availability.lean`).
GATE_FORMS = ["neg.s16 %h, %h;", "neg.s32 %s, %s;", "neg.s64 %d, %d;", "neg.s8x4 %x, %x;"]
GATE_AT = [("7.8", "90"), ("8.0", "80"), ("8.0", "89"), ("8.0", "90"), ("8.0", "90a"),
           ("8.8", "120f"), ("9.1", "120f"), ("9.2", "75"), ("9.2", "90"), ("9.2", "100f"),
           ("9.2", "110f"), ("9.2", "120"), ("9.2", "120f"), ("9.2", "120a"), ("9.2", "121"),
           ("9.2", "121f")]


def gate_spec(form, version, tgt):
    """Whether the section has the form under the version and for the target."""
    v = tuple(int(y) for y in version.split("."))
    num = int(re.match(r"\d+", tgt).group())
    if "x4" in form:
        return v >= (9, 2) and num // 10 == 12 and tgt[-1] in "fa"
    return True


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; .reg .s16 %h; .reg .s32 %s; "
                         ".reg .s64 %d; " + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def kernel(cases, tgt):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({y for k in cases for y in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")} |
                  {k["regs"][1] for k in cases if k["a"][0] == "creg"})
    lines = [".version 9.2", f".target {tgt}", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        """Where the value is in memory: each value is there once."""
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def load(w, reg, v):
        # A load of the bit-size type goes into a register of any type of the size.
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(v)}];")

    def source(k, o, rt):
        """The operand text of the source, and the lines that load it."""
        w = WIDTH[k["t"]]
        if o[0] in ("int", "hex", "warp"):
            return text(o)
        reg = f"%a_{rt}"
        if o[0] == "creg":
            load(w, reg, bits(k["t"], o))
            vec = f"%va_{rt}"
            body.append(f" mov.b{w} {vec}.y, {reg}; mov.b{w} {vec}.x, 0x55;")
            return f"{vec}.y"
        if k["fl"]:
            fl = k["fl"]
            if fl == "add.f16":
                # `ld` has no `.f16`: the bits are loaded, and `-0.0` is added to them.
                load(w, reg, o[1])
                body.append(f" mov.b16 %o16, 0x8000; add.rn.f16 {reg}, {reg}, %o16;")
                return reg
            if fl == "add.f16x2":
                load(w, reg, o[1])
                body.append(f" mov.b32 %o32, 0x80008000; add.rn.f16x2 {reg}, {reg}, %o32;")
                return reg
            body.append(f" ld.global.{fl[-3:]} {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                zero = "0f00000000" if fl.endswith("f32") else "0d0000000000000000"
                body.append(f" add.{fl[-3:]} {reg}, {reg}, {zero};")
            return reg
        load(w, reg, bits(k["t"], o))
        return reg

    for i, k in enumerate(cases):
        t = k["t"]
        dw = WIDTH[t]
        rd, ra = k["regs"]
        a = source(k, k["a"], ra)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": a}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %v_{rd}.{other}, {FIRST & (2**dw - 1)};")
        if k["dst"] != "same":
            body.append(f" mov.b{dw} {dst}, {before(k)};")
        body.append(f" {guard}{OP}.{t} {dst}, {a};")
        body.append(f" mov.b{dw} %o{dw}, {dst}; st.global.b{dw} [%buf+OUT+{16 * i}], %o{dw};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %o{dw}, %v_{rd}.{other}; st.global.b{dw} [%buf+OUT+{16 * i + 8}], %o{dw};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, tgt, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, f"{OP}-{tgt}.ptx"), os.path.join(TMP, f"{OP}-{tgt}.o")
    code, mem, out = kernel(cases, tgt)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, f"-arch={tgt}", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(y, 16) for y in res.split())
    got = []
    for i, k in enumerate(cases):
        mask = 2**WIDTH[k["t"]] - 1
        d, other = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((d & mask, other & mask))
    return got


def observe(opt="-O0"):
    """Every case with what the device gives: the destination, and the other component of
    the vector register where the destination is a component."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    out = []
    for tgt in ("sm_120", "sm_120f"):
        cs = [k for k in CASES if target(k["t"]) == tgt]
        out += list(zip(cs, run(cs, tgt, runner, opt)))
    return out


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail, used, seen_names = 0, set(), set()
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        dw = WIDTH[k["t"]]
        kept = k["dst"] not in ("comp", "first") or other == FIRST & (2**dw - 1)
        if "--record" in sys.argv:
            mark = "" if d == want and kept else "   <-- differs"
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") + mark)
        elif n in DEVIATES:
            used.add(n)
            seen, entry = DEVIATES[n]
            # The destination is what was recorded, and the other component keeps its
            # value: a deviation is the one that was seen, and no more.
            if d == seen and d != want and kept:
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {seen:#x}, the section gives {want:#x}" +
                      ("" if kept else f"; the other component is {other:#x}"))
                fail = 1
        elif d == want and kept:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}"))
            fail = 1
    if "--record" not in sys.argv:
        for n in sorted(set(DEVIATES) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
    for form in GATE_FORMS:
        for v, tgt in GATE_AT:
            want, took = gate_spec(form, v, tgt), takes(form, v, tgt)
            says = "takes it" if took else "rejects it"
            spelling = form.split(" ")[0]
            if took == want:
                print(f"ok    ptxas, PTX {v}, sm_{tgt}: {spelling}: {says}")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {spelling}: {says}, and the section says otherwise")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
