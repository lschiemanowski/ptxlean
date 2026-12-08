#!/usr/bin/env python3
"""`selp` on the device (PTX ISA 9.7.7.3).

"Conditional selection. If c is True, a is stored in d, b otherwise. Operands d, a, and b
must be of the same type. Operand c is a predicate": `d = (c == 1) ? a : b`, for the types
`.b16`, `.b32`, `.b64`, `.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64`, `.f32` and `.f64`.
This runs `selp` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the spec and not from the model. What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/SelpVectors.lean`
(`scripts/probes/selp-vectors.py`), where the model's value is checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each type, every value of its list as `a` with `c` true and as `b` with `c` false,
  from a register and as a constant, and both sources constants: for the integer and
  bit-size types patterns and the edges of 64 bits, cut to the type; for `.f32` and `.f64`
  (and as bits for `.b32` and `.b64`) quiet and signalling NaNs with payloads and either
  sign, signed zeros, the smallest and the largest subnormal number, infinities, the
  smallest normal and the largest number, which the section moves bit for bit;
* constants outside the type as `a` and `b` ("converted to the appropriate size", 4.5.1):
  negative ones, ones with bits above the type, `WARP_SZ`; with `.f32` double constants,
  which are rounded, and a double NaN, which keeps the upper bits of its payload (4.5.2;
  `Const.toBits?`); decimal constants;
* constants as `c`: zero, one, and ones whose low 32 bits are zero and that are not zero
  ("integer constants are interpreted as predicates: zero is False, non-zero is True",
  4.5.3), `WARP_SZ`;
* registers of every type the instruction type takes as `d`, `a` and `b` ("of the same
  type" is the rule of 5.2.1: with a bit-size type every type of its size, with an integer
  type the integer types of its size and the bit-size one, with a floating-point type the
  bit-size one), of one type and mixed; components of a `.v2` register as `a` and `b`;
* a source in a register of a bit-size type that an instruction of another kind wrote: a
  floating-point one (`ld.global.f32`, `ld.global.f64`, `add.f16`, `add.f32`, `add.f64`
  of a negative zero, which keeps the value) before an integer or bit-size `selp`, and an
  integer one (`ld.global.u32`, `add.u32`, `ld.global.u64`, `add.u64`) before `.f32` and
  `.f64` (with `shl.b64` the assembler converts such a register, `docs/deviations.md`,
  D17);
* a guard that holds and one that does not, the guard and `c` one register, and a
  component of a vector register as destination, with a guard and without: under a guard
  that is false the device leaves the value of the first component in the second
  (`docs/deviations.md`, D1);
* the destination as `a` and as `b`, and one register as `a` and `b`.

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  selp.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  selp.py --record   print what the device gives beside what the section says
  selp.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["b16", "b32", "b64", "u16", "u32", "u64", "s16", "s32", "s64", "f32", "f64"]
WIDTH = {t: int(t[1:]) for t in TYPES}
# The types of the registers `d`, `a` and `b` are run with: the first is the default.
# "Operands d, a, and b must be of the same type", by the rule of 5.2.1.
REGS = {"b16": ["b16", "u16", "s16", "f16"], "b32": ["b32", "u32", "s32", "f32", "f16x2"],
        "b64": ["b64", "u64", "s64", "f64"],
        "u16": ["u16", "s16", "b16"], "u32": ["u32", "s32", "b32"], "u64": ["u64", "s64", "b64"],
        "s16": ["s16", "u16", "b16"], "s32": ["s32", "u32", "b32"], "s64": ["s64", "u64", "b64"],
        "f32": ["f32", "b32"], "f64": ["f64", "b64"]}
# What the writers of a register are written as (`writer` of a register source).
WRITERS = {"ld": "", "fld": " written by ld.f", "fadd": " written by add.f",
           "ild": " written by ld.u", "iadd": " written by add.u", "comp": " in a component"}


def r(v, writer="ld"): return ("reg", v, writer)
def c(v): return ("int", v)          # an integer constant, written in decimal
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
def f64(bits): return ("f64", bits)  # `0d` and sixteen hex digits
def dec(text): return ("dec", text)  # a decimal floating-point constant
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`
P, Q = ("p", True), ("p", False)     # a predicate register that is true, and one that is false


def case(t, a, b, cc, dst="reg", guard=None, regs=None):
    """One instruction: `selp.t dst, a, b, cc`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), the register of
    `a` (`a`) or that of `b` (`b`). `b` is a source, or `"a"`: the register of `a`. `cc` is
    `P` or `Q`, or a constant. `guard` is None, True (a guard that holds, the register `P`)
    or False (one that does not, `Q`). `regs` are the types of the registers of `dst`, `a`
    and `b`."""
    return {"t": t, "a": a, "b": b, "c": cc, "dst": dst, "guard": guard,
            "regs": tuple(regs or (REGS[t][0],) * 3)}


def to_single(d):
    """The double with the bits `d` as a single: rounded to nearest, or a NaN with its sign,
    the upper 23 bits of its payload and the quiet bit (`Const.toBits?`, 4.5.2)."""
    if (d >> 52) & 0x7FF == 0x7FF and d & (2**52 - 1):
        return ((d >> 63) << 31) | 0x7FC00000 | ((d >> 29) & 0x7FFFFF)
    return struct.unpack("<I", struct.pack("<f", struct.unpack("<d", struct.pack("<Q", d))[0]))[0]


def double(text):
    return struct.unpack("<Q", struct.pack("<d", float(text)))[0]


def bits(t, o):
    """A source as the instruction of type `t` reads it, by the spec."""
    kind, v = o[0], o[1]
    w = WIDTH[t]
    if kind in ("reg", "int", "warp"):
        # 4.5.1: an integer constant is "converted to the appropriate size".
        return v & (2**w - 1)
    if kind == "f32":
        assert t in ("f32", "b32")
        return v
    if kind == "f64":
        assert t in ("f64", "b64", "f32")
        return to_single(v) if t == "f32" else v
    assert kind == "dec" and t in ("f32", "f64", "b64")
    return to_single(double(v)) if t == "f32" else double(v)


def pred(cc):
    """The value of `c`: "integer constants are interpreted as predicates: zero is False,
    non-zero is True" (4.5.3)."""
    kind, v = cc
    if kind == "p":
        return v
    return v % 2**64 != 0


def text(o):
    kind, v = o[0], o[1]
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}",
            "f64": lambda: f"0d{v:016X}", "dec": lambda: v,
            "p": lambda: "%p" if v else "%q"}[kind]()


def src_name(t, o):
    if o[0] == "reg":
        return f"{bits(t, o):#x}" + (WRITERS[o[2]] + (str(WIDTH[t]) if o[2] not in ("ld", "comp") else "")
                                     if o[2] != "ld" else "")
    return f"const {text(o)}"


def name(k):
    t = k["t"]
    fa = src_name(t, k["a"])
    fb = "itself" if k["b"] == "a" else src_name(t, k["b"])
    fc = {True: "true", False: "false"}[k["c"][1]] if k["c"][0] == "p" else f"const {text(k['c'])}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "a": " to a", "b": " to b"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (REGS[t][0],) * 3 else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"selp.{t} {fa} or {fb} by {fc}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"] == "a":
        return bits(k["t"], k["a"])
    if k["dst"] == "b":
        return bits(k["t"], k["b"])
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def spec(k):
    """The result the section gives, as the bits of the destination: "d = (c == 1) ? a : b"."""
    if k["guard"] is False:
        return before(k)
    b = k["a"] if k["b"] == "a" else k["b"]
    return bits(k["t"], k["a"] if pred(k["c"]) else b)


# 64-bit values; a type takes the low bits.
INTS = [0xDEADBEEFCAFEF00D, 0, 2**64 - 1, 1, 0x8000000000000001, 0x7FFFFFFFFFFFFFFF,
        0x8000800080008000, 0x0123456789ABCDEF]
# Encodings of `.f32` and `.f64`: quiet and signalling NaNs with payloads, each of either
# sign, signed zeros, the smallest and the largest subnormal, infinities, one, the largest
# number and the smallest normal one.
SINGLES = [0x7FC00001, 0x7F800001, 0xFFFFFFFF, 0xFFC00000, 0x7FBFFFFF, 0x80000000, 0x00000000,
           0x00000001, 0x807FFFFF, 0x7F800000, 0xFF800000, 0x3F800000, 0x7F7FFFFF, 0x00800000,
           0xFF800001]
DOUBLES = [0x7FF8000000000001, 0x7FF0000000000001, 0xFFFFFFFFFFFFFFFF, 0xFFF8000000000000,
           0x7FF7FFFFFFFFFFFF, 0x8000000000000000, 0x0000000000000000, 0x0000000000000001,
           0x800FFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x3FF0000000000000,
           0x7FEFFFFFFFFFFFFF, 0x0010000000000000, 0xFFF0000000000001]
# Integer constants outside the type, by the width: negative ones, ones with bits above it.
OUTSIDE = {16: [0x12345, 70000, -40000, -1, -32769, 0x10000, 0x1FFFF, 2**63, 2**64 - 1],
           32: [0x100000005, -1, -2**31 - 1, 2**32, 2**63 + 3, 2**64 - 1],
           64: [-1, -2, -2**63, 2**63, 2**64 - 1]}
# Constants as `c`.
CONSTS_C = [c(0), c(1), c(2), c(0x80000000), c(0xFFFFFFFF), c(0x100000000), c(0x100000001),
            c(0x8000000000000000), c(-1), c(-0x100000000), WARP]


def values(t):
    """The values of a type: the bits of its list."""
    w = WIDTH[t]
    ints = list(dict.fromkeys(v & (2**w - 1) for v in INTS))
    return {"f32": SINGLES, "f64": DOUBLES, "b32": ints + SINGLES, "b64": ints + DOUBLES}.get(t, ints)


def const(t, v):
    """A constant of the type with the bits `v`: `0f`/`0d` for a floating-point type, an
    integer for the others."""
    return {"f32": f32, "f64": f64}.get(t, c)(v)


CASES = []
for t in TYPES:
    w = WIDTH[t]
    vals = values(t)
    A, B = vals[0], vals[1]
    other = lambda i: vals[(i + 1) % len(vals)]
    floating = t in ("f32", "f64")
    # Every value as `a` with `c` true and as `b` with `c` false, from a register and as a
    # constant, and both constants.
    for i, v in enumerate(vals):
        o = other(i)
        CASES += [case(t, r(v), r(o), P), case(t, r(o), r(v), Q),
                  case(t, const(t, v), r(o), P), case(t, r(o), const(t, v), Q),
                  case(t, const(t, v), const(t, o), P), case(t, const(t, o), const(t, v), Q)]
    # The bits of floating-point constants with the bit-size type of their size.
    if t == "b32":
        for v in SINGLES[:6]:
            CASES += [case(t, f32(v), r(A), P), case(t, r(A), f32(v), Q)]
    if t == "b64":
        for v in DOUBLES[:6]:
            CASES += [case(t, f64(v), r(A), P), case(t, r(A), f64(v), Q)]
        CASES += [case(t, dec("1.5"), r(A), P), case(t, r(A), dec("-2.5"), Q)]
    # Constants that are converted: with `.f32` doubles, rounded or a NaN cut; decimal ones.
    if t == "f32":
        for v in (0x3FB999999999999A, 0x7FF8000020000000, 0xFFF0000000000001, 0xC004000000000000,
                  0x3FF0000000000000):
            CASES += [case(t, f64(v), r(A), P), case(t, r(A), f64(v), Q)]
        for x in ("1.5", "0.1", "-2.5"):
            CASES += [case(t, dec(x), r(A), P), case(t, r(A), dec(x), Q)]
    if t == "f64":
        for x in ("1.5", "0.1", "-2.5"):
            CASES += [case(t, dec(x), r(A), P), case(t, r(A), dec(x), Q)]
    # Integer constants outside the type, and `WARP_SZ`.
    if not floating:
        for v in OUTSIDE[w]:
            CASES += [case(t, c(v), r(A), P), case(t, r(A), c(v), Q), case(t, c(v), c(5), P)]
        CASES += [case(t, WARP, r(A), P), case(t, r(A), WARP, Q)]
    # Constants as `c`.
    for k in CONSTS_C:
        CASES += [case(t, r(A), r(B), k)]
    # Registers of the other types the type takes.
    q = REGS[t][0]
    for o in REGS[t][1:]:
        CASES += [case(t, r(A), r(B), P, regs=(o, o, o)), case(t, r(A), r(B), Q, regs=(o, o, o)),
                  case(t, r(A), r(B), P, regs=(o, q, q)), case(t, r(A), r(B), P, regs=(q, o, q)),
                  case(t, r(A), r(B), Q, regs=(q, q, o))]
    # Components of a `.v2` register as sources.
    CASES += [case(t, r(A, "comp"), r(B), P), case(t, r(A), r(B, "comp"), Q),
              case(t, r(A, "comp"), r(B, "comp"), Q)]
    # Guards, components of a vector register, and the destination as a source.
    for cc in (P, Q):
        CASES += [case(t, r(A), r(B), cc, guard=True), case(t, r(A), r(B), cc, guard=False),
                  case(t, const(t, A), const(t, B), cc, guard=True),
                  case(t, const(t, A), const(t, B), cc, guard=False),
                  case(t, r(A), r(B), cc, dst="a"), case(t, r(A), r(B), cc, dst="b"),
                  case(t, r(A), r(B), cc, dst="a", guard=True), case(t, r(A), r(B), cc, dst="b", guard=False),
                  case(t, r(A), "a", cc)]
        for dst in ("comp", "first"):
            for g in (None, True, False):
                CASES += [case(t, r(A), r(B), cc, dst=dst, guard=g)]
        for o in REGS[t][1:]:
            CASES += [case(t, r(A), r(B), cc, dst="comp", regs=(o, o, o)),
                      case(t, r(A), r(B), cc, dst="comp", guard=False, regs=(o, o, o))]
    # The guard and `c` one register.
    CASES += [case(t, r(A), r(B), P, guard=True)]
    # A source in a register of the bit-size type that an instruction of another kind
    # wrote: a floating-point one before an integer or bit-size type, an integer one before
    # a floating-point type.
    bw = f"b{w}"
    if floating:
        kinds = ["ild", "iadd"]
        written = [3, 1, 0x40400000, 0x3F800000, 0x7FC00001, 0x80000000, 0xFFFFFFFF] if w == 32 else \
                  [3, 1, 0x4008000000000000, 0x3FF0000000000000, 0x7FF8000000000001, 0x8000000000000000,
                   2**64 - 1]
    else:
        kinds = ["fadd"] if w == 16 else ["fld", "fadd"]
        # 3.0, 1.0, -1.0, 40.0 and a small integer as the bits; add of -0 keeps each.
        written = {16: [0x4200, 0x3C00, 0xBC00, 0x5100, 5],
                   32: [0x40400000, 0x3F800000, 0xBF800000, 0x42200000, 5],
                   64: [0x4008000000000000, 0x3FF0000000000000, 0xBFF0000000000000, 0x4044000000000000, 5]}[w]
    for kind in kinds:
        for v in written:
            CASES += [case(t, r(v, kind), r(A), P, regs=(q, bw, q)),
                      case(t, r(A), r(v, kind), Q, regs=(q, q, bw)),
                      case(t, r(v, kind), r(A), Q, regs=(q, bw, q))]
# The examples of the section, `selp.s32 r0,r,g,p;` and `@q selp.f32 f0,t,x,xp;`.
CASES += [case("s32", r(0xFFFFFFF6), r(7), P), case("f32", r(0x3F800000), r(0xC0000000), Q, guard=True)]

# A case is there once: the lists above meet where a value of one is a value of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first, for every type and whether `c` is true or false. The first
    # component keeps its value, as the spec says.
    'selp.b16 0xf00d or 0x0 by true to a component under a false guard': (0x1111, "D1"),
    'selp.b16 0xf00d or 0x0 by true to a component under a false guard with registers .u16, .u16, .u16': (0x1111, "D1"),
    'selp.b16 0xf00d or 0x0 by true to a component under a false guard with registers .s16, .s16, .s16': (0x1111, "D1"),
    'selp.b16 0xf00d or 0x0 by true to a component under a false guard with registers .f16, .f16, .f16': (0x1111, "D1"),
    'selp.b16 0xf00d or 0x0 by false to a component under a false guard': (0x1111, "D1"),
    'selp.b16 0xf00d or 0x0 by false to a component under a false guard with registers .u16, .u16, .u16': (0x1111, "D1"),
    'selp.b16 0xf00d or 0x0 by false to a component under a false guard with registers .s16, .s16, .s16': (0x1111, "D1"),
    'selp.b16 0xf00d or 0x0 by false to a component under a false guard with registers .f16, .f16, .f16': (0x1111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by true to a component under a false guard': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by true to a component under a false guard with registers .u32, .u32, .u32': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by true to a component under a false guard with registers .s32, .s32, .s32': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by true to a component under a false guard with registers .f32, .f32, .f32': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by false to a component under a false guard': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by false to a component under a false guard with registers .u32, .u32, .u32': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by false to a component under a false guard with registers .s32, .s32, .s32': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by false to a component under a false guard with registers .f32, .f32, .f32': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by true to a component under a false guard with registers .f16x2, .f16x2, .f16x2': (0x11111111, "D1"),
    'selp.b32 0xcafef00d or 0x0 by false to a component under a false guard with registers .f16x2, .f16x2, .f16x2': (0x11111111, "D1"),
    'selp.b64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard': (0x1111111111111111, "D1"),
    'selp.b64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard with registers .u64, .u64, .u64': (0x1111111111111111, "D1"),
    'selp.b64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard with registers .s64, .s64, .s64': (0x1111111111111111, "D1"),
    'selp.b64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard with registers .f64, .f64, .f64': (0x1111111111111111, "D1"),
    'selp.b64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard': (0x1111111111111111, "D1"),
    'selp.b64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard with registers .u64, .u64, .u64': (0x1111111111111111, "D1"),
    'selp.b64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard with registers .s64, .s64, .s64': (0x1111111111111111, "D1"),
    'selp.b64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard with registers .f64, .f64, .f64': (0x1111111111111111, "D1"),
    'selp.u16 0xf00d or 0x0 by true to a component under a false guard': (0x1111, "D1"),
    'selp.u16 0xf00d or 0x0 by true to a component under a false guard with registers .s16, .s16, .s16': (0x1111, "D1"),
    'selp.u16 0xf00d or 0x0 by true to a component under a false guard with registers .b16, .b16, .b16': (0x1111, "D1"),
    'selp.u16 0xf00d or 0x0 by false to a component under a false guard': (0x1111, "D1"),
    'selp.u16 0xf00d or 0x0 by false to a component under a false guard with registers .s16, .s16, .s16': (0x1111, "D1"),
    'selp.u16 0xf00d or 0x0 by false to a component under a false guard with registers .b16, .b16, .b16': (0x1111, "D1"),
    'selp.u32 0xcafef00d or 0x0 by true to a component under a false guard': (0x11111111, "D1"),
    'selp.u32 0xcafef00d or 0x0 by true to a component under a false guard with registers .s32, .s32, .s32': (0x11111111, "D1"),
    'selp.u32 0xcafef00d or 0x0 by true to a component under a false guard with registers .b32, .b32, .b32': (0x11111111, "D1"),
    'selp.u32 0xcafef00d or 0x0 by false to a component under a false guard': (0x11111111, "D1"),
    'selp.u32 0xcafef00d or 0x0 by false to a component under a false guard with registers .s32, .s32, .s32': (0x11111111, "D1"),
    'selp.u32 0xcafef00d or 0x0 by false to a component under a false guard with registers .b32, .b32, .b32': (0x11111111, "D1"),
    'selp.u64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard': (0x1111111111111111, "D1"),
    'selp.u64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard with registers .s64, .s64, .s64': (0x1111111111111111, "D1"),
    'selp.u64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard with registers .b64, .b64, .b64': (0x1111111111111111, "D1"),
    'selp.u64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard': (0x1111111111111111, "D1"),
    'selp.u64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard with registers .s64, .s64, .s64': (0x1111111111111111, "D1"),
    'selp.u64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard with registers .b64, .b64, .b64': (0x1111111111111111, "D1"),
    'selp.s16 0xf00d or 0x0 by true to a component under a false guard': (0x1111, "D1"),
    'selp.s16 0xf00d or 0x0 by true to a component under a false guard with registers .u16, .u16, .u16': (0x1111, "D1"),
    'selp.s16 0xf00d or 0x0 by true to a component under a false guard with registers .b16, .b16, .b16': (0x1111, "D1"),
    'selp.s16 0xf00d or 0x0 by false to a component under a false guard': (0x1111, "D1"),
    'selp.s16 0xf00d or 0x0 by false to a component under a false guard with registers .u16, .u16, .u16': (0x1111, "D1"),
    'selp.s16 0xf00d or 0x0 by false to a component under a false guard with registers .b16, .b16, .b16': (0x1111, "D1"),
    'selp.s32 0xcafef00d or 0x0 by true to a component under a false guard': (0x11111111, "D1"),
    'selp.s32 0xcafef00d or 0x0 by true to a component under a false guard with registers .u32, .u32, .u32': (0x11111111, "D1"),
    'selp.s32 0xcafef00d or 0x0 by true to a component under a false guard with registers .b32, .b32, .b32': (0x11111111, "D1"),
    'selp.s32 0xcafef00d or 0x0 by false to a component under a false guard': (0x11111111, "D1"),
    'selp.s32 0xcafef00d or 0x0 by false to a component under a false guard with registers .u32, .u32, .u32': (0x11111111, "D1"),
    'selp.s32 0xcafef00d or 0x0 by false to a component under a false guard with registers .b32, .b32, .b32': (0x11111111, "D1"),
    'selp.s64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard': (0x1111111111111111, "D1"),
    'selp.s64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard with registers .u64, .u64, .u64': (0x1111111111111111, "D1"),
    'selp.s64 0xdeadbeefcafef00d or 0x0 by true to a component under a false guard with registers .b64, .b64, .b64': (0x1111111111111111, "D1"),
    'selp.s64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard': (0x1111111111111111, "D1"),
    'selp.s64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard with registers .u64, .u64, .u64': (0x1111111111111111, "D1"),
    'selp.s64 0xdeadbeefcafef00d or 0x0 by false to a component under a false guard with registers .b64, .b64, .b64': (0x1111111111111111, "D1"),
    'selp.f32 0x7fc00001 or 0x7f800001 by true to a component under a false guard': (0x11111111, "D1"),
    'selp.f32 0x7fc00001 or 0x7f800001 by true to a component under a false guard with registers .b32, .b32, .b32': (0x11111111, "D1"),
    'selp.f32 0x7fc00001 or 0x7f800001 by false to a component under a false guard': (0x11111111, "D1"),
    'selp.f32 0x7fc00001 or 0x7f800001 by false to a component under a false guard with registers .b32, .b32, .b32': (0x11111111, "D1"),
    'selp.f64 0x7ff8000000000001 or 0x7ff0000000000001 by true to a component under a false guard': (0x1111111111111111, "D1"),
    'selp.f64 0x7ff8000000000001 or 0x7ff0000000000001 by true to a component under a false guard with registers .b64, .b64, .b64': (0x1111111111111111, "D1"),
    'selp.f64 0x7ff8000000000001 or 0x7ff0000000000001 by false to a component under a false guard': (0x1111111111111111, "D1"),
    'selp.f64 0x7ff8000000000001 or 0x7ff0000000000001 by false to a component under a false guard with registers .b64, .b64, .b64': (0x1111111111111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector, which the instruction does not name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")} |
                  {k["regs"][1] for k in cases if k["a"][0] == "reg" and k["a"][2] == "comp"})
    uvecs = sorted({k["regs"][2] for k in cases if k["b"] != "a" and k["b"][0] == "reg" and k["b"][2] == "comp"})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b16 %z16;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %x_{t}, %y_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t};")
    for t in uvecs:
        lines.append(f" .reg .v2 .{t} %u_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;", " mov.b16 %z16, 0x8000;"]
    body = []

    def load(t, w, rt, reg, vec, o):
        """Load the register source `o` of an instruction of type `t` into `reg` (of type
        `rt`), or into the second component of the vector `vec`; the operand."""
        v, kind = bits(t, o), o[2]
        at = f"[%buf+{8 * len(mem)}]"
        mem.append(v)
        if kind == "ld":
            body.append(f" ld.global.b{w} {reg}, {at};")
        elif kind == "comp":
            body.append(f" ld.global.b{w} %d_{rt}, {at}; mov.b{w} {vec}.y, %d_{rt}; mov.b{w} {vec}.x, 0x55;")
            return f"{vec}.y"
        elif kind == "fld":
            body.append(f" ld.global.f{w} {reg}, {at};")
        elif kind == "ild":
            body.append(f" ld.global.u{w} {reg}, {at};")
        elif kind == "fadd":
            zero = {16: "%z16", 32: "0f80000000", 64: "0d8000000000000000"}[w]
            body.append(f" ld.global.b{w} {reg}, {at}; add.f{w} {reg}, {reg}, {zero};")
        elif kind == "iadd":
            body.append(f" ld.global.b{w} {reg}, {at}; add.u{w} {reg}, {reg}, 0;")
        return reg

    for i, k in enumerate(cases):
        t, w = k["t"], WIDTH[k["t"]]
        rd, ra, rb = k["regs"]
        a = load(t, w, ra, f"%x_{ra}", f"%v_{ra}", k["a"]) if k["a"][0] == "reg" else text(k["a"])
        if k["b"] == "a":
            b = a
        else:
            b = load(t, w, rb, f"%y_{rb}", f"%u_{rb}", k["b"]) if k["b"][0] == "reg" else text(k["b"])
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "a": a, "b": b}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %v_{rd}.{other}, {FIRST & (2**w - 1)};")
        if k["dst"] not in ("a", "b"):
            body.append(f" mov.b{w} {dst}, {before(k)};")
        body.append(f" {guard}selp.{t} {dst}, {a}, {b}, {text(k['c'])};")
        body.append(f" mov.b{w} %d_{rd}, {dst}; st.global.b{w} [%buf+OUT+{16 * i}], %d_{rd};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %d_{rd}, %v_{rd}.{other}; st.global.b{w} [%buf+OUT+{16 * i + 8}], %d_{rd};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "selp.ptx"), os.path.join(TMP, "selp.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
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
    return list(zip(CASES, run(CASES, runner, opt)))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail, used, seen_names = 0, set(), set()
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        w = WIDTH[k["t"]]
        kept = k["dst"] not in ("comp", "first") or other == FIRST & (2**w - 1)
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
    return fail


if __name__ == "__main__":
    sys.exit(main())
