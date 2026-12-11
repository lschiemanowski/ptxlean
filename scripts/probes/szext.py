#!/usr/bin/env python3
"""`szext` on the device (PTX ISA 9.7.1.22).

```
szext.mode.type  d, a, b;      .mode = { .clamp, .wrap };  .type = { .u32, .s32 };
```

"Sign-extends or zero-extends an N-bit value from operand a where N is specified in operand
b." "Operand b is an unsigned 32-bit value." The semantics block:

```
b1        = b & 0x1f;
too_large = (b >= 32 && .mode == .clamp) ? true : false;
mask      = too_large ? 0 : (~0) << b1;
sign_pos  = (b1 - 1) & 0x1f;

if (b1 == 0 || too_large || .type != .s32) {
    sign_bit = false;
} else {
    sign_bit = (a >> sign_pos) & 1;
}
d = (a & ~mask) | (sign_bit ? mask : 0);
```

This runs `szext` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with the semantics block, computed
here line by line (`block`), not with the model. `a` and `b` are read as the 32 bits of the
operand, and `b >= 32` compares those bits as an unsigned number ("Operand b is an unsigned
32-bit value"): a `.s32` register that holds -1 is `0xffffffff`, which is 32 or higher. The
probe checks that reading against the other one, the bits of `b` as a signed number
(`signed`), on every case where the two differ, and prints how many there are. What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/SzextVectors.lean`
(`scripts/probes/szext-vectors.py`), where the model's value is checked against it; the
cases under a guard that does not hold are compared with the spec only.

The grid, for each of the four forms (two modes, two types):

* 13 values of `a` (`AS`: 0, 1, `0x7f`, `0x80`, `0xff`, `0x55555555`, `0xaaaaaaaa`,
  `0x7fffffff`, `0x80000000`, `0x80000001`, `0xffffffff`, `0x12345678`, `0xfedcba98`) with
  every `b` from 0 to 70, with `a` and `b` in `.b32` registers, `a` a constant, `b` a
  constant, and both constants: 4 x 13 x 71 = 3,692 cases;
* the same 13 values of `a` with 16 edges of `b` above 70 (`BEDGES`: 255, 256, `0x11f`,
  `0x120`, `0x7fffffff`, `0x80000000`, `0x80000001`, `0x80000008`, `0x8000001f`,
  `0x80000020`, `0xffffff08`, `0xffffffe0`, `0xffffffe1`, `0xfffffffe`, `0xffffffff`,
  `0x12345678`), in the same four combinations;
* walking bits: `a` with one bit set, and with all bits but one, at each of the 32
  places, with every `b` from 1 to 32, in registers;
* negative numbers: `a` and `b` in `.s32` registers holding -1, -2, -31, -32, -33 and
  -2147483648, and as negative constants written so, with the other operand 0, 1, 5, 8, 31,
  32 and `0x1280`;
* constants with bits above the low 32: `0x100000005`, `0x100000020`, `0x10000001f`,
  `0x1000000ff`, `0x7fffffffffffffff`, `-9223372036854775808`, `18446744073709551615`,
  written in hex or decimal, as `a` and as `b`, and `WARP_SZ`, `5U`, `(1<<3)`, `~0` and
  `-0`;
* random operands, from a fixed seed: 300 pairs of 32-bit values and 300 with `b` from
  0..63;
* registers of `.b32`, `.u32` and `.s32` as `d`, `a` and `b`, each combination;
* `a` or `b` in a `.b32` register that `ld.global.f32` wrote, or `add.f32` of zero to that,
  with the bits of 8, 31, 1.0, -1.0, 40.0 and a NaN (not after `add.f32`);
* `a` and `b` in each component of a `.v2` and a `.v4` register of `.u32`, `.s32` and
  `.b32`, with five pairs of values, the other operand a register and a constant, and `a`
  and `b` in two components of one vector register;
* a guard that holds and one that does not, and a component of a vector register as
  destination, the first and the second, with a guard and without (D1 for a guard that does
  not hold); the destination as `a` and as `b`, with a guard and without; `a` and `b` one
  register;
* the example of the section, `szext.wrap.u32 rd, 0xffffffff, 0`, which is in the grid of
  constants.

How many cases there are is printed at the end (`cases`); a case that the lists give twice
is taken once.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed, in the destination and in the other component of its vector
register, and the entry of `docs/deviations.md`; the model does not define those forms (D1).
Such a case is `ok` as long as the device gives what was recorded in both, and
fails when a later toolkit changes it. `DEVIATES_O3` lists what differs with the optimizer
of the assembler on only, which is outside the model; `-O3` compares with both lists.

  szext.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  szext.py --record   print what the device gives beside what the section says
  szext.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

MODES = ["clamp", "wrap"]
TYPES = ["u32", "s32"]
M = 0xFFFFFFFF
# The types of a register that `szext` takes as each operand, for both types: those of 32
# bits that are not floating-point (5.2.1; `ptxas` takes an `.f16x2` register as `d` and
# `a` too, which the spec does not give, and is not run).
REGS = ["b32", "u32", "s32"]
SOURCES = ("a", "b")


def r(v): return ("reg", v & M)
def ck(v, comp, n, vt="u32"): return ("cregk", v & M, comp, n, vt)  # `comp` of a `.vn .vt` register
def c(v): return ("int", v)          # an integer constant, written in decimal
def h(v): return ("hex", v)          # an integer constant, written in hex
def lit(s, v, term): return ("lit", v, s, term)  # a constant written as `s`, of value `v`; `term` in Lean

WARP = lit("WARP_SZ", 32, "w")


def case(mode, ty, a, b, dst="reg", guard=None, regs=("b32", "b32", "b32"), fl=None):
    """One instruction: `szext.mode.ty d, a, b`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), or the register
    of a source (`same_a`, `same_b`). `b` may be `"a"`: the register of `a`. `guard` is None,
    True (a guard that holds) or False (one that does not). `regs` are the types of the
    registers of `d`, `a` and `b`. `fl` is `(which, instruction)`: the floating-point
    instruction, `ld.f32` or `add.f32`, that writes the source `which`."""
    return {"mode": mode, "ty": ty, "a": a, "b": b, "dst": dst, "guard": guard, "regs": regs,
            "fl": fl}


def value_of(k, which):
    """The 32 bits of a source as the instruction reads it. An integer constant is
    "converted to the appropriate size" (4.5.1): its low 32 bits."""
    o = k[which]
    if isinstance(o, str):
        o = k[o]
    return o[1] & M


def text(o):
    kind, v = o[0], o[1]
    if kind == "int":
        return str(v)
    if kind == "hex":
        return f"{v:#x}"
    assert kind == "lit"
    return o[2]


def name(k):
    def op(which):
        o = k[which]
        if isinstance(o, str):
            return "the register of " + o
        kind = o[0]
        if kind == "reg":
            s = f"{o[1]:#x}"
            rt = k["regs"][1 + SOURCES.index(which)]
            if rt != "b32":
                s += f" in a .{rt}"
            if k["fl"] and k["fl"][0] == which:
                s += f" written by {k['fl'][1]}"
            return s
        if kind == "cregk":
            return f"{o[1]:#x} in component .{o[2]} of a .v{o[3]} .{o[4]}"
        return f"const {text(o)}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same_a": " to a", "same_b": " to b"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    d = "" if k["regs"][0] == "b32" else f" into a .{k['regs'][0]}"
    pair = " (one vector register)" if k.get("pair") else ""
    return f"szext.{k['mode']}.{k['ty']} {op('a')}, {op('b')}{pair}{d}{where}{g}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A, 0x11111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"].startswith("same_"):
        return value_of(k, k["dst"][-1])
    return BEFORE


def block(mode, ty, a, b, signed=False):
    """The semantics block, line by line, on 32-bit values. `b >= 32` compares the bits of
    `b` as an unsigned number, or with `signed` as a signed one (the reading the probe checks
    against)."""
    b1 = b & 0x1F
    num = (b - (1 << 32) if b >> 31 else b) if signed else b
    too_large = num >= 32 and mode == "clamp"
    mask = 0 if too_large else (M << b1) & M
    sign_pos = (b1 - 1) & 0x1F
    if b1 == 0 or too_large or ty != "s32":
        sign_bit = 0
    else:
        sign_bit = (a >> sign_pos) & 1
    return (a & ~mask & M) | (mask if sign_bit else 0)


def spec(k, signed=False):
    """The result the section gives, as the bits of the destination."""
    if k["guard"] is False:
        return before(k)
    return block(k["mode"], k["ty"], value_of(k, "a"), value_of(k, "b"), signed)


def defined(k):
    """The model defines the form: not a component as destination under a guard (D1)."""
    return not (k["dst"] in ("comp", "first") and k["guard"] is not None)


AS = [0, 1, 0x7F, 0x80, 0xFF, 0x55555555, 0xAAAAAAAA, 0x7FFFFFFF, 0x80000000, 0x80000001,
      0xFFFFFFFF, 0x12345678, 0xFEDCBA98]
BS = range(71)
BEDGES = [255, 256, 0x11F, 0x120, 0x7FFFFFFF, 0x80000000, 0x80000001, 0x80000008, 0x8000001F,
          0x80000020, 0xFFFFFF08, 0xFFFFFFE0, 0xFFFFFFE1, 0xFFFFFFFE, 0xFFFFFFFF, 0x12345678]
NEG = [-1, -2, -31, -32, -33, -2147483648]
WIDE = [h(0x100000005), h(0x100000020), h(0x10000001F), h(0x1000000FF), h(0x7FFFFFFFFFFFFFFF),
        c(-9223372036854775808), c(18446744073709551615), WARP, lit("5U", 5, ".const (.int 5 true)"),
        lit("(1<<3)", 8, ".const (.bin .shl (.int 1) (.int 3))"),
        lit("~0", 2**64 - 1, ".const (.un .compl (.int 0))"), lit("-0", 0, "m 0")]

CASES = []
rng = random.Random(97122)
for mode in MODES:
    for ty in TYPES:
        def four(x, y):
            global CASES
            CASES += [case(mode, ty, r(x), r(y)), case(mode, ty, c(x), r(y)),
                      case(mode, ty, r(x), c(y)), case(mode, ty, c(x), c(y))]
        # Every `b` in 0..70, and the edges of `b`, for each value of `a`.
        for x in AS:
            for y in BS:
                four(x, y)
            for y in BEDGES:
                four(x, y)
        # Walking bits: the sign bit at each place.
        for k in range(32):
            for y in range(1, 33):
                CASES += [case(mode, ty, r(1 << k), r(y)), case(mode, ty, r(M ^ (1 << k)), r(y))]
        # Negative numbers in `.s32` registers and as constants.
        for v in NEG:
            for o in (0, 1, 5, 8, 31, 32, 0x1280):
                CASES += [case(mode, ty, r(v), r(o), regs=("b32", "s32", "s32")),
                          case(mode, ty, r(o), r(v), regs=("b32", "s32", "s32")),
                          case(mode, ty, c(v), r(o)), case(mode, ty, r(o), c(v)),
                          case(mode, ty, c(v), c(o)), case(mode, ty, c(o), c(v))]
            CASES += [case(mode, ty, r(v), r(v), regs=("s32", "s32", "s32")), case(mode, ty, c(v), c(v))]
        # Constants with bits above the low 32, and constants written otherwise.
        for v in WIDE:
            for o in (0, 3, 8, 31, 32, 0x1280):
                CASES += [case(mode, ty, v, r(o)), case(mode, ty, r(o), v), case(mode, ty, v, c(o)),
                          case(mode, ty, c(o), v)]
        # Random operands.
        for _ in range(300):
            CASES.append(case(mode, ty, r(rng.getrandbits(32)), r(rng.getrandbits(32))))
        for _ in range(300):
            CASES.append(case(mode, ty, r(rng.getrandbits(32)), r(rng.randrange(64))))
        # Registers of the three types.
        for d in REGS:
            for ta in REGS:
                for tb in REGS:
                    for x, y in [(0x1280, 8), (0x80000004, 9), (0xF0F0, 0xFFFFFFF0)]:
                        CASES.append(case(mode, ty, r(x), r(y), regs=(d, ta, tb)))
        # `a` or `b` in a `.b32` register that a floating-point instruction wrote.
        fvals = [8, 31, 0x3F800000, 0xBF800000, 0x42200000, 0x7FC00000]
        for fl in ("ld.f32", "add.f32"):
            for v in fvals:
                if fl == "add.f32" and v == 0x7FC00000:
                    continue
                CASES += [case(mode, ty, r(v), r(9), fl=("a", fl)),
                          case(mode, ty, r(0x1280), r(v), fl=("b", fl))]
        # Components of vector registers as `a` and `b`.
        for vt in REGS:
            for comp, vn in [("x", 2), ("y", 2), ("x", 4), ("y", 4), ("z", 4), ("w", 4)]:
                for x, y in [(0x1280, 8), (0xFF, 32), (0x8765, 0x2C), (0xF0, 5), (0x1234, 0xFFFFFFFF)]:
                    CASES += [case(mode, ty, ck(x, comp, vn, vt), r(y)),
                              case(mode, ty, ck(x, comp, vn, vt), c(y)),
                              case(mode, ty, r(x), ck(y, comp, vn, vt)),
                              case(mode, ty, c(x), ck(y, comp, vn, vt))]
        for comp in "xyz":
            for x, y in [(0x1280, 8), (0xFF, 32), (0x80, 40)]:
                CASES.append(case(mode, ty, ck(x, comp, 4), ("pair", y)))
        # Guards, components of a vector register as destination, the destination as a source.
        for x, y in [(r(0x1280), r(8)), (c(0x1280), c(8)), (r(0xABCD), r(36))]:
            CASES += [case(mode, ty, x, y, guard=True), case(mode, ty, x, y, guard=False),
                      case(mode, ty, x, y, dst="comp"), case(mode, ty, x, y, dst="first"),
                      case(mode, ty, x, y, dst="comp", guard=True),
                      case(mode, ty, x, y, dst="comp", guard=False),
                      case(mode, ty, x, y, dst="first", guard=True),
                      case(mode, ty, x, y, dst="first", guard=False)]
            if x[0] == "reg":
                CASES += [case(mode, ty, x, y, dst=s, guard=g) for s in ("same_a", "same_b")
                          for g in (None, True, False)]
        for v in (3, 16, 31, 32, 40, 0xFFFFFFE8):
            CASES += [case(mode, ty, r(v), "a"), case(mode, ty, r(v), "a", dst="same_a")]
        for d in ("u32", "s32"):
            CASES += [case(mode, ty, r(0x1280), r(8), dst="comp", regs=(d, "b32", "b32")),
                      case(mode, ty, r(0x1280), r(8), dst="comp", guard=False, regs=(d, "b32", "b32"))]


def expand(k):
    """A `pair` as `b`: the component after that of `a`, in the same vector register."""
    if isinstance(k["b"], tuple) and k["b"][0] == "pair":
        o = k["a"]
        nxt = "xyzw"["xyzw".index(o[2]) + 1]
        k = dict(k, b=ck(k["b"][1], nxt, o[3], o[4]), pair=True)
    return k


CASES = [expand(k) for k in CASES]
# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives in the destination, in the other component of its vector
# register, the entry of docs/deviations.md); both are compared
DEVIATES = {
    # D1: under a guard that does not hold, the second component of a `.v2` register as
    # destination gets the value of the first, and the first keeps its value.
    'szext.clamp.u32 0x1280, 0x8 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.u32 const 4736, const 8 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.u32 0xabcd, 0x24 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.u32 0x1280, 0x8 into a .u32 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.u32 0x1280, 0x8 into a .s32 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.s32 0x1280, 0x8 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.s32 const 4736, const 8 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.s32 0xabcd, 0x24 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.s32 0x1280, 0x8 into a .u32 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.clamp.s32 0x1280, 0x8 into a .s32 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.u32 0x1280, 0x8 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.u32 const 4736, const 8 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.u32 0xabcd, 0x24 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.u32 0x1280, 0x8 into a .u32 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.u32 0x1280, 0x8 into a .s32 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.s32 0x1280, 0x8 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.s32 const 4736, const 8 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.s32 0xabcd, 0x24 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.s32 0x1280, 0x8 into a .u32 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
    'szext.wrap.s32 0x1280, 0x8 into a .s32 to a component under a false guard': (0x11111111, 0x11111111, "D1"),
}

# What differs with `ptxas -O3` only, outside the model.
DEVIATES_O3 = {
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (4 bytes each),
    and where the results begin. A result has 8 bytes: the destination, and for a component
    the other component of its vector register, which the instruction does not name."""
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o;"]
    for t in REGS:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
        lines.append(f" .reg .v2 .{t} %vd_{t}, %k2a_{t}, %k2b_{t};")
        lines.append(f" .reg .v4 .{t} %k4a_{t}, %k4b_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        """Where the value is in memory: each value is there once."""
        if v not in mem:
            mem.append(v)
        return 4 * mem.index(v)

    def source(k, which, rt, vec_written):
        """The operand text of a source, and the lines that load it."""
        o = k[which]
        if o[0] in ("int", "hex", "lit"):
            return text(o)
        reg = f"%{which}_{rt}"
        if o[0] == "cregk":
            # The other components are written first, then the one that is read; for `b`
            # in the vector register of `a`, only its own component.
            _, v, comp, n, vt = o
            reg = f"%{which}_{vt}"
            body.append(f" ld.global.b32 {reg}, [%buf+{slot(v)}];")
            vec = f"%k{n}a_{vt}" if k.get("pair") else f"%k{n}{which}_{vt}"
            others = [x for x in "xyzw"[:n] if x != comp] if vec not in vec_written else []
            vec_written.add(vec)
            body.append(" " + " ".join(f"mov.b32 {vec}.{x}, 0x55;" for x in others) +
                        f" mov.b32 {vec}.{comp}, {reg};")
            return f"{vec}.{comp}"
        if k["fl"] and k["fl"][0] == which:
            fl = k["fl"][1]
            body.append(f" ld.global.f32 {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                body.append(f" add.f32 {reg}, {reg}, 0f00000000;")
            return reg
        body.append(f" ld.global.b32 {reg}, [%buf+{slot(o[1])}];")
        return reg

    for i, k in enumerate(cases):
        rd, ra, rb = k["regs"]
        written = set()
        ops = {}
        ops["a"] = source(k, "a", ra, written)
        ops["b"] = ops["a"] if k["b"] == "a" else source(k, "b", rb, written)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        put, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        if k["dst"].startswith("same_"):
            dst = ops[k["dst"][-1]]
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
        else:
            dst = f"%vd_{rd}.{put}"
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %vd_{rd}.{other}, {FIRST};")
        if not k["dst"].startswith("same_"):
            body.append(f" mov.b32 {dst}, {before(k)};")
        body.append(f" {guard}szext.{k['mode']}.{k['ty']} {dst}, {ops['a']}, {ops['b']};")
        body.append(f" mov.b32 %o, {dst}; st.global.b32 [%buf+OUT+{8 * i}], %o;")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %o, %vd_{rd}.{other}; st.global.b32 [%buf+OUT+{8 * i + 4}], %o;")
    out = 4 * len(mem)
    out += out % 8
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "szext.ptx"), os.path.join(TMP, "szext.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 8 * len(cases)
    hexin = b"".join(struct.pack("<I", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return [struct.unpack_from("<II", data, out + 8 * i) for i in range(len(cases))]


def observe(opt="-O0"):
    """Every case with what the device gives: the destination, and the other component of
    the vector register where the destination is a component. The cases are run in a few
    modules, so that none is too large for the assembler to take quickly."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(CASES), 2000):
        got += run(CASES[i:i + 2000], runner, opt)
    return list(zip(CASES, got))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
    fail, used, seen_names, readings = 0, set(), set(), 0
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        if spec(k, signed=True) != want and d == want:
            readings += 1
        kept = k["dst"] not in ("comp", "first") or other == FIRST
        if record:
            if d == want and kept:
                continue
            alt = spec(k, signed=True)
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if alt == want else f" (read as signed {alt:#x})") +
                  ("" if kept else f"; the other component is {other:#x}") + "   <-- differs")
        elif n in deviates:
            used.add(n)
            seen, seen_other, entry = deviates[n]
            # The destination and the other component are what was recorded: a deviation is
            # the one that was seen.
            if d == seen and other == seen_other and (d != want or not kept):
                print(f"ok    {n}   (the device gives {d:#x}, the other component {other:#x}, "
                      f"the section {want:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, the other component {other:#x}; recorded "
                      f"were {seen:#x} and {seen_other:#x}, the section gives {want:#x}")
                fail = 1
        elif d == want and kept:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}"))
            fail = 1
    if not record:
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
        print(f"ok    readings: in {readings} cases b read as a signed number gives another result "
              "than read as an unsigned one, and the device gives the unsigned one")
        forms = [f"{sum(1 for k in CASES if (k['mode'], k['ty']) == (m, t))} of .{m}.{t}"
                 for m in MODES for t in TYPES]
        print(f"ok    cases: {len(CASES)}, " + ", ".join(forms))
    return fail


if __name__ == "__main__":
    sys.exit(main())
