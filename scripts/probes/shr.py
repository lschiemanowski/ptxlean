#!/usr/bin/env python3
"""`shr` on the device (PTX ISA 9.7.9.9).

"Shift a right by the amount specified by unsigned 32-bit value in b. Signed shifts fill
with the sign bit, unsigned and untyped shifts fill with 0": `d = a >> b`, for the types
`.b16`, `.b32`, `.b64`, `.u16`, `.u32`, `.u64`, `.s16`, `.s32` and `.s64`. "Shift amounts
greater than the register width N are clamped to N. The sizes of the destination and first
source operand must match, but not necessarily the type. The b operand must be a 32-bit
value, regardless of the instruction type." This runs `shr` on the local GPU, the module
assembled by `ptxas -O0`, which is the toolchain the model is of, and compares every
result with what the section says. The reference is computed here, from the text of the
spec and not from the model: a signed type shifts the value as a signed integer (Python's
`>>`, which fills with the sign), the others as an unsigned one; an amount of N or more is
N, which leaves 0 for the unsigned and bit-size types, and for the signed ones 0 where the
value is not negative and all ones where it is. What the device gives for the cases in
which the instruction is executed and whose form the model defines is written into
`Tests/Instructions/ShrVectors.lean` (`scripts/probes/shr-vectors.py`), where the model's
value is checked against it; so the device is compared with the spec as read here, and for
those cases the model with the device. The cases under a guard that does not hold are
compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each type, every amount of `amounts(N)`: 0, 1, N-1, N, N+1, 2N-1, 2N, and 31, 32,
  33, 63, 64, 65, 127, 128, 255, 256, the edges of 16 bits (0x7fff, 0x8000, 0xffff,
  0x10000, 0x10001, 0x10000 + N - 1, 0x10000 + N, 0x1ffff) and of 32 bits (0x7fffffff,
  0x80000000, 0x80000001, 0x80000000 + N, 0xffff0000, 0xffff0001, 0xffff0000 + N,
  0xfffffffe, 0xffffffff), for the values of `values(t)`, among them for every type a
  value with the sign bit set (negative for the signed types) and one without, the amount
  from a `.u32` register and as a constant;
* constants as the amount that are not 32-bit values: negative ones (`-1`, `-N`, `-2^31`)
  and ones with bits above 32, whose low 32 bits are the amount (an integer constant "is
  converted to the appropriate size", 4.5.1), and `WARP_SZ`;
* the amount in an `.s32` and a `.b32` register (an `.s32` register with the sign bit set
  is a large unsigned amount), and in a component of a `.v2 .u32` register;
* the amount in a `.b32` register that a floating-point instruction wrote, `ld.global.f32`
  or `add.f32` of zero, which keep the bits (`docs/deviations.md`, D17): with a value with
  the sign bit set and one without, and amounts that are the bits of positive and negative
  floating-point numbers, a NaN and two subnormal ones;
* registers of the types of the size as `d` and `a` that both the decoder and `ptxas`
  take ("not necessarily the type"): with the bit-size types those of the integer types
  and the floating-point ones of the size (`.f16`; `.f32` and `.f16x2`; `.f64`), with the
  integer types those of the other integer types and the bit-size type of the size. Not
  run: an `.f16x2` register with `.u32` and `.s32`, which `ptxas` takes and the decoder
  refuses (`STRICTER`); that is asked of the assembler only
  (`scripts/probes/instructions.sh`, `shr-unsigned-half-pair-register` and
  `shr-signed-half-pair-source`);
* constants as `a`: patterns, negative ones, ones with bits above the type, and
  floating-point constants with the bit-size type of their size (`0f...` with `.b32`;
  `0d...` and a decimal one with `.b64`), whose bits are shifted; and both sources
  constants;
* a guard that holds and one that does not, and a component of a vector register as
  destination, with a guard and without: under a guard that is false the device leaves
  the value of the first component in the second (`docs/deviations.md`, D1);
* the destination as the first source, the destination as the amount (with the 32-bit
  types), and one register as the first source and the amount.

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-07, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  shr.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  shr.py --record   print what the device gives beside what the section says
  shr.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["b16", "b32", "b64", "u16", "u32", "u64", "s16", "s32", "s64"]
WIDTH = {t: int(t[1:]) for t in TYPES}
SIGNED = {"s16", "s32", "s64"}
# The types of the registers `d` and `a` are run with: the first is the default. "The
# sizes of the destination and first source operand must match, but not necessarily the
# type." `ptxas` takes a floating-point register with a bit-size type only, and an
# `.f16x2` one with `.u32` and `.s32` too, which the spec does not (STRICTER, not run).
REGS = {"b16": ["b16", "u16", "s16", "f16"], "b32": ["b32", "u32", "s32", "f32", "f16x2"],
        "b64": ["b64", "u64", "s64", "f64"],
        "u16": ["u16", "b16", "s16"], "u32": ["u32", "b32", "s32"], "u64": ["u64", "b64", "s64"],
        "s16": ["s16", "b16", "u16"], "s32": ["s32", "b32", "u32"], "s64": ["s64", "b64", "u64"]}
# The types of a register that holds the amount: "unsigned 32-bit value".
AMOUNT_REGS = ["u32", "s32", "b32"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
def f64(bits): return ("f64", bits)  # `0d` and sixteen hex digits
def dec(text): return ("dec", text)  # a decimal floating-point constant
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, b, dst="reg", guard=None, regs=None, breg="u32"):
    """One instruction: `shr.t dst, a, b`. `dst` is a register (`reg`), the second component
    of a `.v2` register (`comp`), its first component (`first`), the register of `a`
    (`same`), or the register of the amount (`amt`). `b` is a register (`breg` its type,
    or `comp` for the second component of a `.v2 .u32` register, or `f32` and `f32add` for
    a `.b32` register written by `ld.global.f32` and by an `add.f32` after it), a constant,
    or `"a"`: the register of `a`. `guard` is None, True (a guard that holds) or False (one
    that does not). `regs` are the types of the registers of `dst` and `a`."""
    return {"t": t, "a": a, "b": b, "dst": dst, "guard": guard,
            "regs": regs or (REGS[t][0],) * 2, "breg": breg}


def bits(t, o):
    """The first source as the instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o
    w = WIDTH[t]
    if kind in ("reg", "int", "warp"):
        # 4.5.1: an integer constant is "converted to the appropriate size".
        return v & (2**w - 1)
    if kind == "f32":
        assert t == "b32"
        return v
    if kind == "f64":
        assert t == "b64"
        return v
    assert kind == "dec" and t == "b64"
    return struct.unpack("<Q", struct.pack("<d", float(v)))[0]


def amount(k):
    """The shift amount as the instruction reads it, by the spec: an unsigned 32-bit
    value, the low 32 bits of a constant."""
    b = k["a"] if k["b"] == "a" else k["b"]
    kind, v = b
    assert kind in ("reg", "int", "warp")
    return v & 0xFFFFFFFF


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}",
            "f64": lambda: f"0d{v:016X}", "dec": lambda: v}[kind]()


def name(k):
    t = k["t"]
    fa = f"{bits(t, k['a']):#x}" if k["a"][0] == "reg" else f"const {text(k['a'])}"
    if k["b"] == "a":
        fb = "itself"
    elif k["b"][0] == "reg":
        fb = f"{amount(k):#x}" + {"u32": "", "s32": " in a .s32", "b32": " in a .b32",
                                  "comp": " in a component",
                                  "f32": " in a .b32 written by ld.f32",
                                  "f32add": " in a .b32 written by add.f32"}[k["breg"]]
    else:
        fb = f"const {text(k['b'])}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the source", "amt": " to the amount"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (REGS[t][0],) * 2 else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"shr.{t} {fa} by {fb}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"] == "same":
        return bits(k["t"], k["a"])
    if k["dst"] == "amt":
        return amount(k)
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def spec(k):
    """The result the section gives, as the bits of the destination: "d = a >> b", filled
    with the sign bit for a signed type and with 0 for the others, with an amount greater
    than the width N "clamped to N"."""
    if k["guard"] is False:
        return before(k)
    t = k["t"]
    w = WIDTH[t]
    x = bits(t, k["a"])
    if t in SIGNED and x >> (w - 1):
        x -= 2**w
    return (x >> min(amount(k), w)) & (2**w - 1)


def amounts(w):
    """The edges of the amount for a type of width `w`, and the edges of a 32-bit value."""
    return list(dict.fromkeys([0, 1, w - 1, w, w + 1, 2 * w - 1, 2 * w, 31, 32, 33, 63, 64, 65,
                               127, 128, 255, 256, 0x7FFF, 0x8000, 0xFFFF, 0x10000, 0x10001,
                               0x10000 + w - 1, 0x10000 + w, 0x1FFFF, 0x7FFFFFFF, 0x80000000,
                               0x80000001, 0x80000000 + w, 0xFFFF0000, 0xFFFF0001,
                               0xFFFF0000 + w, 0xFFFFFFFE, 0xFFFFFFFF]))


def values(t):
    """The values each amount is run with: a pattern with the sign bit set, all ones, 1,
    the sign bit alone, the largest value without it, and a pattern without the sign bit.
    For a signed type the first, the second and the fourth are negative."""
    w = WIDTH[t]
    m = 2**w - 1
    return list(dict.fromkeys([0xDEADBEEFCAFEF00D & m, m, 1, 1 << (w - 1), m >> 1,
                               0x123456789ABCDEF5 & (m >> 1)]))


PATTERNS = [0, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0xFF00FF00FF00FF00, 0x8000800080008000,
            0x7FFF7FFF7FFF7FFF, 0x0123456789ABCDEF, 0x0000000100000001, 0x7FFFFFFFFFFFFFFF]

CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    # Every amount at the edges, from a register and as a constant.
    for a in values(t):
        for n in amounts(w):
            CASES += [case(t, r(a), r(n)), case(t, r(a), c(n))]
    # Patterns by a few amounts.
    for a in dict.fromkeys(v & m for v in PATTERNS):
        for n in (1, 4, w // 2 + 3):
            CASES += [case(t, r(a), r(n))]
    a = 0xDEADBEEFCAFEF00D & m
    p = 0x123456789ABCDEF5 & (m >> 1)
    # Constants as the amount that are not 32-bit values: their low 32 bits.
    for v in (a, p):
        CASES += [case(t, r(v), c(-1)), case(t, r(v), c(-w)), case(t, r(v), c(-2**31)),
                  case(t, r(v), c(2**32 + 1)), case(t, r(v), c(2**32 + w)),
                  case(t, r(v), c(2**32 + w - 1)), case(t, r(v), c(2**63)),
                  case(t, r(v), c(2**64 - 1)), case(t, r(v), c(2**64 - 2**32 + 3)),
                  case(t, r(v), WARP)]
    # The amount in other registers.
    for n in (1, w - 1, w, 0x80000000, 0xFFFFFFFF):
        CASES += [case(t, r(a), r(n), breg="s32"), case(t, r(a), r(n), breg="b32"),
                  case(t, r(a), r(n), breg="comp")]
    # The amount in a `.b32` register that a floating-point instruction wrote: a load of
    # `.f32`, and an `add.f32` of zero to that, which keeps the bits (D17). The bits of 3,
    # 5 (subnormal numbers), 1.0, 3.0, 40.0, 100.0, -1.0, -3.0, 1e10 and a NaN.
    for v in (a, p):
        for n in (3, 5, 0x3F800000, 0x40400000, 0x42200000, 0x42C80000, 0xBF800000,
                  0xC0400000, 0x501502F9, 0x7FC00000):
            CASES += [case(t, r(v), r(n), breg="f32")]
            if n != 0x7FC00000:
                CASES += [case(t, r(v), r(n), breg="f32add")]
    CASES += [case(t, c(-3), r(0x40400000), breg="f32add")]
    # Constants as the first source.
    # A constant of more than 64 bits is not one (`2**w + 5` only below 64 bits).
    for v in (a, 1, m, -1, -2, -2**(w - 1), 2**(w - 1) - 1, 2**63 + 3) + ((2**w + 5,) if w < 64 else ()):
        CASES += [case(t, c(v), r(3)), case(t, c(v), c(w - 1)), case(t, c(v), c(w))]
    CASES += [case(t, WARP, r(2)), case(t, c(-8), c(0)), case(t, c(-8), c(1))]
    # Registers of the other types of the size.
    for o in REGS[t][1:]:
        q = REGS[t][0]
        CASES += [case(t, r(a), r(5), regs=(o, o)), case(t, r(a), r(5), regs=(o, q)),
                  case(t, r(a), r(5), regs=(q, o)), case(t, r(a), r(w), regs=(o, o))]
    # Guards, components of a vector register, and the destination as a source.
    CASES += [case(t, r(a), r(7), guard=True), case(t, r(a), r(7), guard=False),
              case(t, r(a), c(w), guard=True), case(t, r(a), c(w), guard=False),
              case(t, r(a), r(7), dst="comp"), case(t, r(a), r(7), dst="first"),
              case(t, c(a), c(3), dst="comp"), case(t, c(a), c(3), dst="first"),
              case(t, r(a), r(7), dst="comp", guard=True), case(t, r(a), r(7), dst="comp", guard=False),
              case(t, r(a), r(7), dst="first", guard=True), case(t, r(a), r(7), dst="first", guard=False),
              case(t, r(a), r(7), dst="same"), case(t, r(a), r(7), dst="same", guard=True),
              case(t, r(a), r(7), dst="same", guard=False)]
    for o in REGS[t][1:]:
        if o not in ("f16", "f16x2"):
            CASES += [case(t, r(a), r(7), dst="comp", regs=(o, o)),
                      case(t, r(a), r(7), dst="comp", guard=False, regs=(o, o))]
# Floating-point constants as the first source, with the bit-size type of their size: their
# bits.
CASES += [case("b32", f32(0x3F800000), r(1)), case("b32", f32(0xFFC00001), c(4)),
          case("b32", f32(0x80000000), c(0)), case("b32", f32(0xBF800000), r(32)),
          case("b64", f64(0x3FF8000000000000), r(1)), case("b64", f64(0xFFF8000000000001), c(12)),
          case("b64", f64(0x8000000000000000), c(0)), case("b64", dec("1.5"), r(3)),
          case("b64", dec("0.1"), c(64)), case("b64", dec("-2.5"), r(2))]
# With the 32-bit types: the destination as the amount, and one register as value and amount
# (a register of a type that both operands can be: `.u32` or `.s32`).
for t, q in (("b32", "u32"), ("u32", "u32"), ("s32", "s32")):
    for n in (0, 3, 31, 32, 0x80000005, 0xFFFFFFF0):
        CASES += [case(t, r(0xCAFEF00D), r(n), dst="amt"),
                  case(t, r(n), "a", regs=(q, q))]
    CASES += [case(t, r(0xCAFEF00D), r(3), dst="amt", guard=False),
              case(t, r(0xCAFEF00D), r(3), dst="amt", guard=True)]
# The examples of the section: `shr.u16 c,a,2;`, `shr.s32 i,i,1;`, `shr.b16 k,i,j;`
CASES += [case("u16", r(0x8005), c(2)), case("s32", r(0x80000003), c(1), dst="same"),
          case("b16", r(0x8005), r(3))]

# A case is there once: the lists above meet where a value of one is a pattern of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D16: with a 16-bit type, the assembler takes a constant amount as 16 bits: the value
    # is shifted by the low 16 bits of the constant, where the section clamps an amount of
    # 2^16 or more to 16 (0, or all ones for a negative value of a signed type).
    'shr.b16 0xf00d by const 65536': (0xf00d, "D16"),
    'shr.b16 0xf00d by const 65537': (0x7806, "D16"),
    'shr.b16 0xf00d by const 65551': (0x1, "D16"),
    'shr.b16 0xf00d by const 2147483648': (0xf00d, "D16"),
    'shr.b16 0xf00d by const 2147483649': (0x7806, "D16"),
    'shr.b16 0xf00d by const 4294901760': (0xf00d, "D16"),
    'shr.b16 0xf00d by const 4294901761': (0x7806, "D16"),
    'shr.b16 0xffff by const 65536': (0xffff, "D16"),
    'shr.b16 0xffff by const 65537': (0x7fff, "D16"),
    'shr.b16 0xffff by const 65551': (0x1, "D16"),
    'shr.b16 0xffff by const 2147483648': (0xffff, "D16"),
    'shr.b16 0xffff by const 2147483649': (0x7fff, "D16"),
    'shr.b16 0xffff by const 4294901760': (0xffff, "D16"),
    'shr.b16 0xffff by const 4294901761': (0x7fff, "D16"),
    'shr.b16 0x1 by const 65536': (0x1, "D16"),
    'shr.b16 0x1 by const 2147483648': (0x1, "D16"),
    'shr.b16 0x1 by const 4294901760': (0x1, "D16"),
    'shr.b16 0x8000 by const 65536': (0x8000, "D16"),
    'shr.b16 0x8000 by const 65537': (0x4000, "D16"),
    'shr.b16 0x8000 by const 65551': (0x1, "D16"),
    'shr.b16 0x8000 by const 2147483648': (0x8000, "D16"),
    'shr.b16 0x8000 by const 2147483649': (0x4000, "D16"),
    'shr.b16 0x8000 by const 4294901760': (0x8000, "D16"),
    'shr.b16 0x8000 by const 4294901761': (0x4000, "D16"),
    'shr.b16 0x7fff by const 65536': (0x7fff, "D16"),
    'shr.b16 0x7fff by const 65537': (0x3fff, "D16"),
    'shr.b16 0x7fff by const 2147483648': (0x7fff, "D16"),
    'shr.b16 0x7fff by const 2147483649': (0x3fff, "D16"),
    'shr.b16 0x7fff by const 4294901760': (0x7fff, "D16"),
    'shr.b16 0x7fff by const 4294901761': (0x3fff, "D16"),
    'shr.b16 0x5ef5 by const 65536': (0x5ef5, "D16"),
    'shr.b16 0x5ef5 by const 65537': (0x2f7a, "D16"),
    'shr.b16 0x5ef5 by const 2147483648': (0x5ef5, "D16"),
    'shr.b16 0x5ef5 by const 2147483649': (0x2f7a, "D16"),
    'shr.b16 0x5ef5 by const 4294901760': (0x5ef5, "D16"),
    'shr.b16 0x5ef5 by const 4294901761': (0x2f7a, "D16"),
    'shr.b16 0xf00d by const -2147483648': (0xf00d, "D16"),
    'shr.b16 0x5ef5 by const -2147483648': (0x5ef5, "D16"),
    'shr.u16 0xf00d by const 65536': (0xf00d, "D16"),
    'shr.u16 0xf00d by const 65537': (0x7806, "D16"),
    'shr.u16 0xf00d by const 65551': (0x1, "D16"),
    'shr.u16 0xf00d by const 2147483648': (0xf00d, "D16"),
    'shr.u16 0xf00d by const 2147483649': (0x7806, "D16"),
    'shr.u16 0xf00d by const 4294901760': (0xf00d, "D16"),
    'shr.u16 0xf00d by const 4294901761': (0x7806, "D16"),
    'shr.u16 0xffff by const 65536': (0xffff, "D16"),
    'shr.u16 0xffff by const 65537': (0x7fff, "D16"),
    'shr.u16 0xffff by const 65551': (0x1, "D16"),
    'shr.u16 0xffff by const 2147483648': (0xffff, "D16"),
    'shr.u16 0xffff by const 2147483649': (0x7fff, "D16"),
    'shr.u16 0xffff by const 4294901760': (0xffff, "D16"),
    'shr.u16 0xffff by const 4294901761': (0x7fff, "D16"),
    'shr.u16 0x1 by const 65536': (0x1, "D16"),
    'shr.u16 0x1 by const 2147483648': (0x1, "D16"),
    'shr.u16 0x1 by const 4294901760': (0x1, "D16"),
    'shr.u16 0x8000 by const 65536': (0x8000, "D16"),
    'shr.u16 0x8000 by const 65537': (0x4000, "D16"),
    'shr.u16 0x8000 by const 65551': (0x1, "D16"),
    'shr.u16 0x8000 by const 2147483648': (0x8000, "D16"),
    'shr.u16 0x8000 by const 2147483649': (0x4000, "D16"),
    'shr.u16 0x8000 by const 4294901760': (0x8000, "D16"),
    'shr.u16 0x8000 by const 4294901761': (0x4000, "D16"),
    'shr.u16 0x7fff by const 65536': (0x7fff, "D16"),
    'shr.u16 0x7fff by const 65537': (0x3fff, "D16"),
    'shr.u16 0x7fff by const 2147483648': (0x7fff, "D16"),
    'shr.u16 0x7fff by const 2147483649': (0x3fff, "D16"),
    'shr.u16 0x7fff by const 4294901760': (0x7fff, "D16"),
    'shr.u16 0x7fff by const 4294901761': (0x3fff, "D16"),
    'shr.u16 0x5ef5 by const 65536': (0x5ef5, "D16"),
    'shr.u16 0x5ef5 by const 65537': (0x2f7a, "D16"),
    'shr.u16 0x5ef5 by const 2147483648': (0x5ef5, "D16"),
    'shr.u16 0x5ef5 by const 2147483649': (0x2f7a, "D16"),
    'shr.u16 0x5ef5 by const 4294901760': (0x5ef5, "D16"),
    'shr.u16 0x5ef5 by const 4294901761': (0x2f7a, "D16"),
    'shr.u16 0xf00d by const -2147483648': (0xf00d, "D16"),
    'shr.u16 0x5ef5 by const -2147483648': (0x5ef5, "D16"),
    'shr.s16 0xf00d by const 65536': (0xf00d, "D16"),
    'shr.s16 0xf00d by const 65537': (0xf806, "D16"),
    'shr.s16 0xf00d by const 2147483648': (0xf00d, "D16"),
    'shr.s16 0xf00d by const 2147483649': (0xf806, "D16"),
    'shr.s16 0xf00d by const 4294901760': (0xf00d, "D16"),
    'shr.s16 0xf00d by const 4294901761': (0xf806, "D16"),
    'shr.s16 0x1 by const 65536': (0x1, "D16"),
    'shr.s16 0x1 by const 2147483648': (0x1, "D16"),
    'shr.s16 0x1 by const 4294901760': (0x1, "D16"),
    'shr.s16 0x8000 by const 65536': (0x8000, "D16"),
    'shr.s16 0x8000 by const 65537': (0xc000, "D16"),
    'shr.s16 0x8000 by const 2147483648': (0x8000, "D16"),
    'shr.s16 0x8000 by const 2147483649': (0xc000, "D16"),
    'shr.s16 0x8000 by const 4294901760': (0x8000, "D16"),
    'shr.s16 0x8000 by const 4294901761': (0xc000, "D16"),
    'shr.s16 0x7fff by const 65536': (0x7fff, "D16"),
    'shr.s16 0x7fff by const 65537': (0x3fff, "D16"),
    'shr.s16 0x7fff by const 2147483648': (0x7fff, "D16"),
    'shr.s16 0x7fff by const 2147483649': (0x3fff, "D16"),
    'shr.s16 0x7fff by const 4294901760': (0x7fff, "D16"),
    'shr.s16 0x7fff by const 4294901761': (0x3fff, "D16"),
    'shr.s16 0x5ef5 by const 65536': (0x5ef5, "D16"),
    'shr.s16 0x5ef5 by const 65537': (0x2f7a, "D16"),
    'shr.s16 0x5ef5 by const 2147483648': (0x5ef5, "D16"),
    'shr.s16 0x5ef5 by const 2147483649': (0x2f7a, "D16"),
    'shr.s16 0x5ef5 by const 4294901760': (0x5ef5, "D16"),
    'shr.s16 0x5ef5 by const 4294901761': (0x2f7a, "D16"),
    'shr.s16 0xf00d by const -2147483648': (0xf00d, "D16"),
    'shr.s16 0x5ef5 by const -2147483648': (0x5ef5, "D16"),
    # D17: with a 64-bit type, an amount in a `.b32` register that a floating-point
    # instruction wrote is converted as a float to an integer, truncated: for `.b64` and
    # `.u64` to an unsigned one (0 where it is negative, a NaN or below 1), for `.s64` to a
    # signed one (a negative amount is then a large one); the section reads its bits.
    'shr.b64 0xdeadbeefcafef00d by 0x3 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x3 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x5 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x5 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x3f800000 in a .b32 written by ld.f32': (0x6f56df77e57f7806, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x3f800000 in a .b32 written by add.f32': (0x6f56df77e57f7806, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x40400000 in a .b32 written by ld.f32': (0x1bd5b7ddf95fde01, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x40400000 in a .b32 written by add.f32': (0x1bd5b7ddf95fde01, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x42200000 in a .b32 written by ld.f32': (0xdeadbe, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x42200000 in a .b32 written by add.f32': (0xdeadbe, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0xbf800000 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0xbf800000 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0xc0400000 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0xc0400000 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0xdeadbeefcafef00d by 0x7fc00000 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x3 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x3 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x5 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x5 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x3f800000 in a .b32 written by ld.f32': (0x91a2b3c4d5e6f7a, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x3f800000 in a .b32 written by add.f32': (0x91a2b3c4d5e6f7a, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x40400000 in a .b32 written by ld.f32': (0x2468acf13579bde, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x40400000 in a .b32 written by add.f32': (0x2468acf13579bde, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x42200000 in a .b32 written by ld.f32': (0x123456, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x42200000 in a .b32 written by add.f32': (0x123456, "D17"),
    'shr.b64 0x123456789abcdef5 by 0xbf800000 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 0x123456789abcdef5 by 0xbf800000 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 0x123456789abcdef5 by 0xc0400000 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 0x123456789abcdef5 by 0xc0400000 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 0x123456789abcdef5 by 0x7fc00000 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.b64 const -3 by 0x40400000 in a .b32 written by add.f32': (0x1fffffffffffffff, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x3 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x3 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x5 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x5 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x3f800000 in a .b32 written by ld.f32': (0x6f56df77e57f7806, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x3f800000 in a .b32 written by add.f32': (0x6f56df77e57f7806, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x40400000 in a .b32 written by ld.f32': (0x1bd5b7ddf95fde01, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x40400000 in a .b32 written by add.f32': (0x1bd5b7ddf95fde01, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x42200000 in a .b32 written by ld.f32': (0xdeadbe, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x42200000 in a .b32 written by add.f32': (0xdeadbe, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0xbf800000 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0xbf800000 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0xc0400000 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0xc0400000 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0xdeadbeefcafef00d by 0x7fc00000 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x3 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x3 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x5 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x5 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x3f800000 in a .b32 written by ld.f32': (0x91a2b3c4d5e6f7a, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x3f800000 in a .b32 written by add.f32': (0x91a2b3c4d5e6f7a, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x40400000 in a .b32 written by ld.f32': (0x2468acf13579bde, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x40400000 in a .b32 written by add.f32': (0x2468acf13579bde, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x42200000 in a .b32 written by ld.f32': (0x123456, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x42200000 in a .b32 written by add.f32': (0x123456, "D17"),
    'shr.u64 0x123456789abcdef5 by 0xbf800000 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 0x123456789abcdef5 by 0xbf800000 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 0x123456789abcdef5 by 0xc0400000 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 0x123456789abcdef5 by 0xc0400000 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 0x123456789abcdef5 by 0x7fc00000 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.u64 const -3 by 0x40400000 in a .b32 written by add.f32': (0x1fffffffffffffff, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x3 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x3 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x5 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x5 in a .b32 written by add.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x3f800000 in a .b32 written by ld.f32': (0xef56df77e57f7806, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x3f800000 in a .b32 written by add.f32': (0xef56df77e57f7806, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x40400000 in a .b32 written by ld.f32': (0xfbd5b7ddf95fde01, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x40400000 in a .b32 written by add.f32': (0xfbd5b7ddf95fde01, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x42200000 in a .b32 written by ld.f32': (0xffffffffffdeadbe, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x42200000 in a .b32 written by add.f32': (0xffffffffffdeadbe, "D17"),
    'shr.s64 0xdeadbeefcafef00d by 0x7fc00000 in a .b32 written by ld.f32': (0xdeadbeefcafef00d, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x3 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x3 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x5 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x5 in a .b32 written by add.f32': (0x123456789abcdef5, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x3f800000 in a .b32 written by ld.f32': (0x91a2b3c4d5e6f7a, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x3f800000 in a .b32 written by add.f32': (0x91a2b3c4d5e6f7a, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x40400000 in a .b32 written by ld.f32': (0x2468acf13579bde, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x40400000 in a .b32 written by add.f32': (0x2468acf13579bde, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x42200000 in a .b32 written by ld.f32': (0x123456, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x42200000 in a .b32 written by add.f32': (0x123456, "D17"),
    'shr.s64 0x123456789abcdef5 by 0x7fc00000 in a .b32 written by ld.f32': (0x123456789abcdef5, "D17"),
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'shr.b16 0xf00d by 0x7 to a component under a false guard': (0x1111, "D1"),
    'shr.b16 0xf00d by 0x7 to a component under a false guard with registers .u16, .u16': (0x1111, "D1"),
    'shr.b16 0xf00d by 0x7 to a component under a false guard with registers .s16, .s16': (0x1111, "D1"),
    'shr.b32 0xcafef00d by 0x7 to a component under a false guard': (0x11111111, "D1"),
    'shr.b32 0xcafef00d by 0x7 to a component under a false guard with registers .u32, .u32': (0x11111111, "D1"),
    'shr.b32 0xcafef00d by 0x7 to a component under a false guard with registers .s32, .s32': (0x11111111, "D1"),
    'shr.b32 0xcafef00d by 0x7 to a component under a false guard with registers .f32, .f32': (0x11111111, "D1"),
    'shr.b64 0xdeadbeefcafef00d by 0x7 to a component under a false guard': (0x1111111111111111, "D1"),
    'shr.b64 0xdeadbeefcafef00d by 0x7 to a component under a false guard with registers .u64, .u64': (0x1111111111111111, "D1"),
    'shr.b64 0xdeadbeefcafef00d by 0x7 to a component under a false guard with registers .s64, .s64': (0x1111111111111111, "D1"),
    'shr.b64 0xdeadbeefcafef00d by 0x7 to a component under a false guard with registers .f64, .f64': (0x1111111111111111, "D1"),
    'shr.u16 0xf00d by 0x7 to a component under a false guard': (0x1111, "D1"),
    'shr.u16 0xf00d by 0x7 to a component under a false guard with registers .b16, .b16': (0x1111, "D1"),
    'shr.u16 0xf00d by 0x7 to a component under a false guard with registers .s16, .s16': (0x1111, "D1"),
    'shr.u32 0xcafef00d by 0x7 to a component under a false guard': (0x11111111, "D1"),
    'shr.u32 0xcafef00d by 0x7 to a component under a false guard with registers .b32, .b32': (0x11111111, "D1"),
    'shr.u32 0xcafef00d by 0x7 to a component under a false guard with registers .s32, .s32': (0x11111111, "D1"),
    'shr.u64 0xdeadbeefcafef00d by 0x7 to a component under a false guard': (0x1111111111111111, "D1"),
    'shr.u64 0xdeadbeefcafef00d by 0x7 to a component under a false guard with registers .b64, .b64': (0x1111111111111111, "D1"),
    'shr.u64 0xdeadbeefcafef00d by 0x7 to a component under a false guard with registers .s64, .s64': (0x1111111111111111, "D1"),
    'shr.s16 0xf00d by 0x7 to a component under a false guard': (0x1111, "D1"),
    'shr.s16 0xf00d by 0x7 to a component under a false guard with registers .b16, .b16': (0x1111, "D1"),
    'shr.s16 0xf00d by 0x7 to a component under a false guard with registers .u16, .u16': (0x1111, "D1"),
    'shr.s32 0xcafef00d by 0x7 to a component under a false guard': (0x11111111, "D1"),
    'shr.s32 0xcafef00d by 0x7 to a component under a false guard with registers .b32, .b32': (0x11111111, "D1"),
    'shr.s32 0xcafef00d by 0x7 to a component under a false guard with registers .u32, .u32': (0x11111111, "D1"),
    'shr.s64 0xdeadbeefcafef00d by 0x7 to a component under a false guard': (0x1111111111111111, "D1"),
    'shr.s64 0xdeadbeefcafef00d by 0x7 to a component under a false guard with registers .b64, .b64': (0x1111111111111111, "D1"),
    'shr.s64 0xdeadbeefcafef00d by 0x7 to a component under a false guard with registers .u64, .u64': (0x1111111111111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector, which the instruction does not name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .v2 .u32 %w;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %x_{t};")
    for t in AMOUNT_REGS:
        lines.append(f" .reg .{t} %n_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def load(t, reg, v):
        # A load of the bit-size type goes into a register of any type of the size.
        body.append(f" ld.global.{t} {reg}, [%buf+{8 * len(mem)}];")
        mem.append(v)

    for i, k in enumerate(cases):
        t, w = k["t"], WIDTH[k["t"]]
        rd, ra = k["regs"]
        reg, o = f"%x_{ra}", k["a"]
        if o[0] != "reg":
            op = text(o)
        else:
            load(f"b{w}", reg, o[1] & (2**w - 1))
            op = reg
        b = k["b"]
        if b == "a":
            amt = reg
        elif b[0] != "reg":
            amt = text(b)
        elif k["breg"] in ("f32", "f32add"):
            amt = "%n_b32"
            body.append(f" ld.global.f32 {amt}, [%buf+{8 * len(mem)}];")
            mem.append(b[1])
            if k["breg"] == "f32add":
                body.append(f" add.f32 {amt}, {amt}, 0f00000000;")
        elif k["breg"] == "comp":
            load("b32", "%n_u32", b[1])
            body.append(" mov.u32 %w.y, %n_u32; mov.u32 %w.x, 0x55;")
            amt = "%w.y"
        else:
            amt = f"%n_{k['breg']}"
            load("b32", amt, b[1])
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": f"%x_{ra}", "amt": amt}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %v_{rd}.{other}, {FIRST & (2**w - 1)};")
        if k["dst"] not in ("same", "amt"):
            body.append(f" mov.b{w} {dst}, {before(k)};")
        body.append(f" {guard}shr.{t} {dst}, {op}, {amt};")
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
    src, image = os.path.join(TMP, "shr.ptx"), os.path.join(TMP, "shr.o")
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
