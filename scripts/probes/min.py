#!/usr/bin/env python3
"""Integer `min` on the device (PTX ISA 9.7.1.13).

```
min.type1         d, a, b;      .type1 = { .u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64 }
min{.relu}.type2  d, a, b;      .type2 = { .s16x2, .s32, .s8x4 }
```

"Store the minimum of a and b in d": `d = (a < b) ? a : b`, "signed and unsigned differ";
for `.u16x2` and `.s16x2` the two half words, and for `.u8x4` and `.s8x4` the four quarter
words, of `a` and `b` are compared "in parallel", `d[i] = (iA[i] < iB[i]) ? iA[i] : iB[i]`.
"min.relu.{s8x4, s16x2, s32} clamps the result to 0 if negative." This runs `min` on the
local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is of, and
compares every result with what the section says. The reference is computed here, from the
text of the section and not from the model. What the device gives for the cases in which
the instruction is executed and whose form the model defines is written into
`Tests/Instructions/MinIntVectors.lean` (`scripts/probes/min-vectors.py`), where the
model's value is checked against it; so the device is compared with the spec as read here,
and for those cases the model with the device. The cases under a guard that does not hold
are compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each scalar type, and for `.relu.s32`, every pair of the values of `edges(n)` from
  registers: 0, 1, 2, the largest and the smallest number of the type signed and
  unsigned and their neighbours, patterns of alternating bits, and two of mixed bits; so
  the signed and the unsigned comparison meet where they differ, a number with the high
  bit set against one without;
* for each packed type, and with `.relu` for `.s16x2` and `.s8x4`, every pair of the
  element values of `lane_edges(w)` in every element, with the other elements of the
  word other values, so that an element is compared alone and with no carry between
  elements; the packed types of four quarter words are from PTX 9.2 and "supported on
  following family-specific architectures: sm_107f or higher in the same family, sm_120f
  or higher in the same family": their kernel has `.target sm_120f`, which the RTX 5090
  runs;
* constants as either source and as both, for the scalar types: within the type, at its
  edges, and ones that are not values of the type (negative ones for an unsigned type,
  ones of `2^n` or more, the largest unsigned number for a signed type), of which an
  integer constant gives its low `n` bits ("converted to the appropriate size", 4.5.1),
  and `WARP_SZ`. A packed type takes no constant: `ptxas` refuses one
  (`scripts/probes/instructions.sh`, `minint-packed-constant`);
* registers of every integer and bit-size type of the size as the sources and as the
  destination: the type of the instruction, and not of the register, says whether the
  comparison is signed;
* a source in a register of the bit-size type that a floating-point instruction wrote
  (`ld.global.f32`, `add.f32`, `ld.global.f64`, `add.f64`, `add.rn.f16` of `-0.0`, and
  for the packed types of two half words `add.rn.f16x2` of two `-0.0`), whose bits are
  the value; each also against the largest number of the type or of each element, where
  the section gives the bits of that source, so that a converted value would show; for `shl.b64` the assembler converts such a register (`docs/deviations.md`,
  D17);
* a guard that holds and one that does not, and a component of a vector register as
  destination, with a guard and without: under a guard that is false the device leaves
  the value of the first component in the second (`docs/deviations.md`, D1); components
  of a vector register as the sources;
* the destination as a source, and one register as both sources; `.relu` after the type,
  as the example of the section writes it (`min.s16x2.relu u,v,w;`).

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

After the device, `ptxas` alone is asked from which version and for which targets it takes
the forms that are not as old as PTX (`GATE_FORMS`), which is compared with what the
section says of them. `sm_107f`, the other family the section names, this `ptxas` does not
know.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  min.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  min.py --record   print what the device gives beside what the section says
  min.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "min"

SCALAR = ["u16", "u32", "u64", "s16", "s32", "s64"]
PACKED = ["u16x2", "s16x2", "u8x4", "s8x4"]
TYPES = SCALAR + PACKED
# `.type2`, the types `.relu` goes with.
RELU = ["s16x2", "s32", "s8x4"]
# The elements of a type: how many, and how wide.
LANES = {**{t: (1, int(t[1:])) for t in SCALAR}, "u16x2": (2, 16), "s16x2": (2, 16),
         "u8x4": (4, 8), "s8x4": (4, 8)}
WIDTH = {t: n * w for t, (n, w) in LANES.items()}


def signed(t): return t[0] == "s"


def regtype(t):
    """The type of the registers of an instruction of type `t`: "For instruction types
    .u16x2, .s16x2, .u8x4, .s8x4, operands d, a and b have type .b32"."""
    return "b32" if t in PACKED else t


def target(t):
    """The target of the kernel: the packed types of four quarter words need `sm_120f`."""
    return "sm_120f" if t.endswith("x4") else "sm_120"


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"u{w}", f"s{w}", f"b{w}"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, b, relu=False, last=False, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `min{.relu}.t dst, a, b`, with `.relu` after the type if `last`.
    `dst` is a register (`reg`), the second component of a `.v2` register (`comp`), its
    first component (`first`), or the register of `a` (`same`). `a` and `b` are
    registers, constants, components of a `.v2` register (`("creg", v)`), or `b` is `"a"`:
    the register of `a`. `guard` is None, True (a guard that holds) or False (one that does
    not). `regs` are the types of the registers of `dst`, `a` and `b`. `fl` names the
    floating-point instruction that writes `a` (a register of the bit-size type):
    `ld.f32`, `add.f32`, `ld.f64`, `add.f64`, `add.f16` or `add.f16x2`."""
    q = regtype(t)
    return {"t": t, "a": a, "b": b, "relu": relu, "last": last, "dst": dst, "guard": guard,
            "regs": regs or (q, q, q), "fl": fl}


def bits(t, o):
    """A source as an instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o
    assert kind in ("reg", "creg", "int", "warp")
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**WIDTH[t] - 1)


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def mods(k):
    t = k["t"]
    if not k["relu"]:
        return t
    return f"{t}.relu" if k["last"] else f"relu.{t}"


def name(k):
    t = k["t"]

    def op(o, which):
        if o == "a":
            return "itself"
        kind = o[0]
        if kind == "reg":
            s = f"{bits(t, o):#x}"
            if which == "a" and k["fl"]:
                s += f" written by {k['fl']}"
            return s
        if kind == "creg":
            return f"{bits(t, o):#x} in a component"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the source"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    q = regtype(t)
    types = "" if k["regs"] == (q, q, q) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"{OP}.{mods(k)} {op(k['a'], 'a')}, {op(k['b'], 'b')}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"] == "same":
        return bits(k["t"], k["a"])
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def element(t, v, i):
    """Element `i` of the bits `v`, as a number: signed for a signed type."""
    n, w = LANES[t]
    x = (v >> (w * i)) & (2**w - 1)
    return x - 2**w if signed(t) and x >= 2**(w - 1) else x


def pick(x, y):
    """The section's comparison: `(iA < iB) ? iA : iB`."""
    return x if x < y else y


def spec(k):
    """The result the section gives, as the bits of the destination: for each element the
    smaller of the two, as signed numbers for a signed type; with `.relu` zero where that
    is negative."""
    if k["guard"] is False:
        return before(k)
    t = k["t"]
    n, w = LANES[t]
    a = bits(t, k["a"])
    b = a if k["b"] == "a" else bits(t, k["b"])
    out = 0
    for i in range(n):
        d = pick(element(t, a, i), element(t, b, i))
        if k["relu"] and d < 0:
            d = 0
        out |= (d & (2**w - 1)) << (w * i)
    return out


def edges(w):
    """The values of a scalar type of width `w` the forms are run with, in pairs."""
    m = 2**w - 1
    return list(dict.fromkeys(v & m for v in [
        0, 1, 2, 2**(w - 1) - 2, 2**(w - 1) - 1, 2**(w - 1), 2**(w - 1) + 1, 2**w - 1,
        2**w - 2, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0xDEADBEEFCAFEF00D,
        0x0123456789ABCDEF]))


def lane_edges(w):
    """The element values of a packed type with elements of width `w`."""
    return [0, 1, 2**(w - 1) - 1, 2**(w - 1), 2**(w - 1) + 1, 2**w - 1, 2**w - 2,
            0x5555 & (2**w - 1)]


def words(t):
    """Pairs of words of the packed type `t`: every pair of element values in every
    element, the other elements filled with other values of the list, shifted, so that
    elements next to each other differ."""
    n, w = LANES[t]
    e = lane_edges(w)
    out = []
    for i in range(n):
        for p, x in enumerate(e):
            for q, y in enumerate(e):
                a = b = 0
                for j in range(n):
                    ea = x if j == i else e[(p + 3 * j + 1) % len(e)]
                    eb = y if j == i else e[(q + 5 * j + 2) % len(e)]
                    a |= ea << (w * j)
                    b |= eb << (w * j)
                out.append((a, b))
    return list(dict.fromkeys(out))


def consts(w):
    """Constants for a type of width `w`: values of the type, and ones whose low `w` bits
    are taken."""
    out = [0, 1, 2, -1, -2, 7, 2**(w - 1) - 1, 2**(w - 1), -2**(w - 1), 2**w - 1]
    if w < 64:
        out += [2**w, 2**w + 3, 2**w + 2**(w - 1), -2**w - 1, -2**(w - 1) - 1, 2**63, 2**64 - 1]
    else:
        out += [-2**63 + 1, 2**63 + 5]
    return list(dict.fromkeys(out))


def forms():
    """The forms: each type, and `.relu` with each of its types."""
    return [(t, False) for t in TYPES] + [(t, True) for t in RELU]


CASES = []
for t, relu in forms():
    w = WIDTH[t]
    m = 2**w - 1
    q = regtype(t)
    big, odd = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m
    if t in PACKED:
        # Every pair of element values in every element, from registers.
        for x, y in words(t):
            CASES.append(case(t, r(x), r(y), relu))
    else:
        # Every pair of the edges, from registers.
        for x in edges(w):
            for y in edges(w):
                CASES.append(case(t, r(x), r(y), relu))
        # Constants as either source, and as both.
        for k in consts(w):
            CASES += [case(t, r(big), c(k), relu), case(t, c(k), r(odd), relu)]
        for k in (-1, 3, 2**(w - 1), 2**w - 1) + ((2**w + 5,) if w < 64 else ()):
            for k2 in (-1, 5, 2**(w - 1), 2**w - 1):
                CASES.append(case(t, c(k), c(k2), relu))
        CASES += [case(t, WARP, r(big), relu), case(t, r(odd), WARP, relu)]
        if w == 16:
            # The example of the header of `MinInt.lean`: 70000, whose low 16 bits are 4464.
            CASES += [case(t, r(big), c(70000), relu), case(t, c(70000), r(odd), relu)]
        # Registers of the other integer and bit-size types of the size.
        for o in same_size(w):
            for d in same_size(w):
                if (d, o) != (q, q):
                    CASES.append(case(t, r(m), r(odd), relu, regs=(d, o, o)))
            if o != q:
                CASES += [case(t, r(m), r(odd), relu, regs=(q, o, q)),
                          case(t, r(odd), r(m), relu, regs=(q, q, o))]
    # A source that a floating-point instruction wrote, in a register of the bit-size
    # type: its bits are the value.
    fls = {16: ["add.f16"], 32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}[w]
    if t.endswith("16x2"):
        fls = fls + ["add.f16x2"]
    vals = {16: [0x4200, 0xBC00, 0x3C00],
            32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000, 0x3C00C200],
            64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000]}[w]
    # Against `odd`, which is negative for a signed type, the result is `b` whatever the
    # device makes of `a`; against `top`, the largest number of the type or of each element,
    # the section gives the bits of `a` (or 0 with `.relu`), which a conversion of the
    # floating-point value to an integer would not.
    n, ew = LANES[t]
    top = sum(((2**(ew - 1) - 1) if signed(t) else (2**ew - 1)) << (ew * i) for i in range(n))
    for fl in fls:
        for v in vals:
            CASES += [case(t, r(v), r(odd), relu, regs=(q, f"b{w}", q), fl=fl),
                      case(t, r(v), r(top), relu, regs=(q, f"b{w}", q), fl=fl)]
    # Guards, components of a vector register, the destination as a source.
    CASES += [case(t, r(big), r(odd), relu, guard=True),
              case(t, r(big), r(odd), relu, guard=False),
              case(t, r(big), r(odd), relu, dst="comp"),
              case(t, r(big), r(odd), relu, dst="first"),
              case(t, r(big), r(odd), relu, dst="comp", guard=True),
              case(t, r(big), r(odd), relu, dst="comp", guard=False),
              case(t, r(big), r(odd), relu, dst="first", guard=True),
              case(t, r(big), r(odd), relu, dst="first", guard=False),
              case(t, ("creg", big), ("creg", odd), relu),
              case(t, ("creg", m), r(odd), relu),
              case(t, r(big), "a", relu), case(t, r(odd), "a", relu),
              case(t, r(big), r(odd), relu, dst="same"),
              case(t, r(odd), r(big), relu, dst="same"),
              case(t, r(big), r(odd), relu, dst="same", guard=True),
              case(t, r(big), r(odd), relu, dst="same", guard=False)]
    if t not in PACKED:
        CASES += [case(t, c(-3), c(7), relu, guard=True), case(t, c(-3), c(7), relu, guard=False)]
    if relu:
        # `.relu` after the type, as the example of the section has it.
        CASES += [case(t, r(big), r(odd), relu, last=True), case(t, r(odd), r(1), relu, last=True)]
# The examples of the section: `min.s32 r0,a,b;`, `@p min.u16 h,i,j;`,
# `min.s16x2.relu u,v,w;`, `min.u8x4 p, q, r;`.
CASES += [case("s32", r(0xFFFFFFFF), r(5)), case("u16", r(0xFFFF), r(5), guard=True),
          case("s16x2", r(0xFFFF0005), r(0x0003FFF0), True, last=True),
          case("u8x4", r(0xFF7F8001), r(0x017F80FF))]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'min.u16 0xf00d, 0x8003 to a component under a false guard': (0x1111, "D1"),
    'min.u32 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'min.u64 0xdeadbeefcafef00d, 0x8000000000000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'min.s16 0xf00d, 0x8003 to a component under a false guard': (0x1111, "D1"),
    'min.s32 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'min.s64 0xdeadbeefcafef00d, 0x8000000000000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'min.u16x2 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'min.s16x2 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'min.relu.s16x2 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'min.relu.s32 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'min.u8x4 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'min.s8x4 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'min.relu.s8x4 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
}

# From which version and for which targets `ptxas` takes a form. The section:
# "min.u16x2, min{.relu}.s16x2 and min.relu.s32 introduced in PTX ISA version 8.0",
# "require sm_90 or higher"; "min.u8x4, min{.relu}.s8x4 introduced in PTX ISA version
# 9.2", "supported on following family-specific architectures: sm_107f or higher in the
# same family, sm_120f or higher in the same family"; the rest "introduced in PTX ISA
# version 1.0", "supported on all target architectures". An architecture-specific target
# (`sm_120a`) has the features of its family (`TargetRule.family`,
# `PTXLean/Core/Config/Availability.lean`).
GATE_FORMS = ["min.s32 %s, %s, %s;", "min.u16x2 %x, %x, %x;", "min.s16x2 %x, %x, %x;",
              "min.relu.s16x2 %x, %x, %x;", "min.relu.s32 %s, %s, %s;",
              "min.u8x4 %x, %x, %x;", "min.s8x4 %x, %x, %x;", "min.relu.s8x4 %x, %x, %x;"]
GATE_AT = [("7.8", "90"), ("8.0", "80"), ("8.0", "89"), ("8.0", "90"), ("8.0", "90a"),
           ("8.8", "120f"), ("9.1", "120f"), ("9.2", "75"), ("9.2", "90"), ("9.2", "100f"),
           ("9.2", "110f"), ("9.2", "120"), ("9.2", "120f"), ("9.2", "120a"), ("9.2", "121"),
           ("9.2", "121f")]


def gate_spec(form, version, tgt):
    """Whether the section has the form under the version and for the target."""
    v = tuple(int(x) for x in version.split("."))
    num = int(re.match(r"\d+", tgt).group())
    if "x4" in form:
        return v >= (9, 2) and num // 10 == 12 and tgt[-1] in "fa"
    if "x2" in form or "relu" in form:
        return v >= (8, 0) and num >= 90
    return True


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; .reg .s32 %s; " + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def kernel(cases, tgt):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")} |
                  {k["regs"][1] for k in cases if k["a"][0] == "creg"} |
                  {k["regs"][2] for k in cases if k["b"] != "a" and k["b"][0] == "creg"})
    lines = [".version 9.2", f".target {tgt}", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t};")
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

    def source(k, o, which, rt):
        """The operand text of a source, and the lines that load it."""
        w = WIDTH[k["t"]]
        if o[0] in ("int", "warp"):
            return text(o)
        reg = f"%{which}_{rt}"
        if o[0] == "creg":
            load(w, reg, bits(k["t"], o))
            comp = "y" if which == "a" else "x"
            vec = f"%v{which}_{rt}"
            body.append(f" mov.b{w} {vec}.{comp}, {reg}; mov.b{w} {vec}.{'x' if comp == 'y' else 'y'}, 0x55;")
            return f"{vec}.{comp}"
        if which == "a" and k["fl"]:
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
        rd, ra, rb = k["regs"]
        a = source(k, k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k, k["b"], "b", rb)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": a}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %v_{rd}.{other}, {FIRST & (2**dw - 1)};")
        if k["dst"] != "same":
            body.append(f" mov.b{dw} {dst}, {before(k)};")
        body.append(f" {guard}{OP}.{mods(k)} {dst}, {a}, {b};")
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
    data = bytes(int(x, 16) for x in res.split())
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
