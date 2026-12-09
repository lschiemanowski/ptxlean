#!/usr/bin/env python3
"""`slct` on the device (PTX ISA 9.7.7.4).

"Conditional selection. If c >= 0, a is stored in d, otherwise b is stored in d. Operands
d, a, and b are treated as a bitsize type of the same width as the first instruction type;
operand c must match the second instruction type (.s32 or .f32). The selected input is
copied to the output without modification": `d = (c >= 0) ? a : b`, for the destination
types `.b16`, `.b32`, `.b64`, `.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64`, `.f32` and
`.f64`, with `c` of the type `.s32`, or `.f32` with `.ftz` and without. For `.f32`
"negative zero equals zero", `.ftz` "flushes subnormal values of operand c to
sign-preserving zero, and operand a is selected", and "If operand c is NaN, the comparison
is ordered and operand b is selected".

This runs `slct` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the spec and not from the model. What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/SlctVectors.lean`
(`scripts/probes/slct-vectors.py`), where the model's value is checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

What it runs (each with the three kinds of the second type, `.s32`, `.f32` and
`.ftz .f32`, unless it says otherwise):

* the grid of `c`: for each destination type every value of the list of `c` from a
  register, `a` and `b` two registers that differ. For `.s32`: 0, 1, 2, -1, -2, `2^30`,
  `-2^30`, `2^31 - 1`, `-2^31` and `-2^31 + 1`. For `.f32`: both zeros, 1 and -1, the
  smallest and the largest subnormal number of either sign, the smallest normal number of
  either sign, the largest finite number of either sign, both infinities, quiet NaNs
  (`0x7fc00000`, `0xffc00000`, `0x7fc00001`, `0xffffffff`) and signalling NaNs
  (`0x7f800001`, `0x7fbfffff`, `0xff800001`, `0xffbfffff`), with payloads and of either
  sign;
* the grid of the sources: for each destination type every value of its list (for `.f32`
  and `.f64`, and as bits for `.b32` and `.b64`, quiet and signalling NaNs with payloads
  and either sign, signed zeros, subnormal numbers, infinities) as `a` with `c` zero and as
  `b` with `c` negative, from a register and as a constant, and both constants;
* constants outside the type as `a` and `b` (negative ones, ones with bits above the type,
  `WARP_SZ`); with `.f32` double and decimal constants, with `.f64` decimal ones, with
  `.b32` and `.b64` the bits of `0f` and `0d` constants;
* constants as `c`: with `.s32` integers, among them `0x7f7fffff`, `0x7f800000`,
  `0x7f800001`, `0x7fc00000`, `2^31 - 2`, `2^31 - 1`, `-2^31`, `-2^31 + 1`, `-2^31 + 2` and
  ones with bits above 32 (`2^32`, `2^32 + 2^31`, `2^63`, `-2^32`,
  `0xffffffff80000000`, `0x17fffffff`), and `WARP_SZ`; with `.f32` `0f` constants of the
  list of `c`, `0d` constants (a negative zero, doubles that round to the smallest
  subnormal single of either sign, one that rounds to a negative zero, a NaN, -1 and 1), and
  decimal ones; and `c` moved into its register from a constant (`mov.b32`), which the
  assembler can follow;
* registers of every type the destination type takes as `d`, `a` and `b`, and of every type
  `.s32` or `.f32` takes as `c` (`.u32` and `.b32` for `.s32`, `.b32` for `.f32`);
  components of a `.v2` register as `a`, `b` and `c`;
* a source in a register of a bit-size type that an instruction of another kind wrote:
  `c` written by `add.f32` before `.s32`, and by `add.u32` before `.f32`; `a` and `b`
  written by `add.f` before an integer or bit-size type and by `add.u` before `.f32` and
  `.f64`;
* the guard: for each destination type, under `@p` and `@!q` (which hold) and `@q` and
  `@!p` (which do not), with `c` not negative and negative (and with `.f32` a NaN and the
  smallest negative subnormal number), over the values before `0x5a5a5a5a`, `0x80000000`,
  `0x8000`, `0x3f800000`, `0x5a5a5a5a5a5a5a5a` and `0x8000000000000000`, cut to the type:
  the values a write would show, among them those whose sign extension or conversion
  differs from them (`docs/deviations.md`, D27, where `set` changes its destination
  under a guard that does not hold);
* the destination: a component of a `.v2` register (the first and the second, without a
  guard, under a guard that holds and one that does not; D1), the register of `a`, of `b`,
  and of `c`;
* the examples of the section, `slct.u32.s32 x, y, z, val;` and
  `slct.ftz.u64.f32 A, B, C, fval;`.

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-09, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long as
the device gives what was recorded, and fails when a later toolkit changes it, so that the
form can then be defined. `DEVIATES_O3` lists what differs with the optimizer of the
assembler on only (D30), which is outside the model; `-O3` compares with both lists.

  slct.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  slct.py -O3        the same, with the module assembled by ptxas -O3
  slct.py --record   print what the device gives beside what the section says
  slct.py --sass     print the machine code of a guarded slct of each form, and with -O3
                     which source slct.s32.s32 and slct.u32.s32 load for constants of c (no GPU)
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["b16", "b32", "b64", "u16", "u32", "u64", "s16", "s32", "s64", "f32", "f64"]
WIDTH = {t: int(t[1:]) for t in TYPES}
# The second type: `.s32`, `.f32`, and `.f32` with `.ftz`.
CTS = ["s32", "f32", "ftz"]
# The types of the registers `d`, `a` and `b` are run with: the first is the default.
REGS = {"b16": ["b16", "u16", "s16", "f16"], "b32": ["b32", "u32", "s32", "f32", "f16x2"],
        "b64": ["b64", "u64", "s64", "f64"],
        "u16": ["u16", "s16", "b16"], "u32": ["u32", "s32", "b32"], "u64": ["u64", "s64", "b64"],
        "s16": ["s16", "u16", "b16"], "s32": ["s32", "u32", "b32"], "s64": ["s64", "u64", "b64"],
        "f32": ["f32", "b32"], "f64": ["f64", "b64"]}
# The types of the register `c` is run with: the first is the default.
CREGS = {"s32": ["s32", "u32", "b32"], "f32": ["f32", "b32"], "ftz": ["f32", "b32"]}
WRITERS = {"ld": "", "fadd": " written by add.f", "iadd": " written by add.u", "comp": " in a component",
           "mov": " moved from a constant"}


def r(v, writer="ld"): return ("reg", v, writer)
def c(v): return ("int", v)          # an integer constant, written in decimal
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
def f64(bits): return ("f64", bits)  # `0d` and sixteen hex digits
def dec(text): return ("dec", text)  # a decimal floating-point constant
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`

# Guards: `@%p` holds, `@%q` does not, `@!%p` does not, `@!%q` holds.
HOLDS = {None: True, "p": True, "q": False, "!p": False, "!q": True}


def case(t, ct, a, b, cc, dst="reg", guard=None, regs=None, before=None):
    """One instruction: `slct.t.ct d, a, b, cc` (`slct.ftz.t.f32` for `ct` = `ftz`). `dst`
    is a register (`reg`), the second component of a `.v2` register (`comp`), its first
    component (`first`), or the register of `a`, `b` or `c` (`a`, `b`, `c`). `guard` is a
    key of `HOLDS`. `regs` are the types of the registers of `d`, `a`, `b` and `c`.
    `before` is what the destination holds before, where it is not a source."""
    return {"t": t, "ct": ct, "a": a, "b": b, "c": cc, "dst": dst, "guard": guard,
            "regs": tuple(regs or (REGS[t][0], REGS[t][0], REGS[t][0], CREGS[ct][0])),
            "before": before}


def to_single(d):
    """The double with the bits `d` as a single: rounded to nearest, or a NaN with its sign,
    the upper 23 bits of its payload and the quiet bit (`Const.toBits?`, 4.5.2)."""
    if (d >> 52) & 0x7FF == 0x7FF and d & (2**52 - 1):
        return ((d >> 63) << 31) | 0x7FC00000 | ((d >> 29) & 0x7FFFFF)
    return struct.unpack("<I", struct.pack("<f", struct.unpack("<d", struct.pack("<Q", d))[0]))[0]


def double(text):
    return struct.unpack("<Q", struct.pack("<d", float(text)))[0]


def bits(t, o):
    """A source as a register or constant of type `t` is read, by the spec."""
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


def nonneg(ct, v):
    """`c >= 0` for the bits `v` of `c`: as a signed 32-bit integer for `.s32`; for `.f32`
    false for a NaN ("the comparison is ordered and operand b is selected"), true for
    either zero ("negative zero equals zero"), and with `.ftz` true for a subnormal number
    of either sign ("flushes subnormal values of operand c to sign-preserving zero, and
    operand a is selected")."""
    if ct == "s32":
        return v < 2**31
    exp, frac, sign = (v >> 23) & 0xFF, v & 0x7FFFFF, v >> 31
    if exp == 0xFF and frac:
        return False
    if exp == 0 and frac and ct == "ftz":
        return True
    return sign == 0 or (exp == 0 and frac == 0)


def cbits(ct, o):
    return bits("s32" if ct == "s32" else "f32", o)


def text(o):
    kind, v = o[0], o[1]
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}",
            "f64": lambda: f"0d{v:016X}", "dec": lambda: v}[kind]()


def src_name(t, o):
    if o[0] == "reg":
        return f"{bits(t, o):#x}" + (WRITERS[o[2]] + (str(WIDTH[t]) if o[2] in ("fadd", "iadd") else "")
                                     if o[2] != "ld" else "")
    return f"const {text(o)}"


def opcode(k):
    return f"slct.ftz.{k['t']}.f32" if k["ct"] == "ftz" else f"slct.{k['t']}.{k['ct']}"


def name(k):
    t, ct = k["t"], k["ct"]
    ctt = "s32" if ct == "s32" else "f32"
    fa = src_name(t, k["a"])
    fb = src_name(t, k["b"])
    fc = src_name(ctt, k["c"])
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "a": " to a", "b": " to b", "c": " to c"}[k["dst"]]
    g = "" if k["guard"] is None else f" under @{k['guard']}"
    default = (REGS[t][0], REGS[t][0], REGS[t][0], CREGS[ct][0])
    types = "" if k["regs"] == default else " with registers " + ", ".join("." + x for x in k["regs"])
    bf = "" if k["before"] is None else f" over {k['before']:#x}"
    return f"{opcode(k)} {fa} or {fb} by {fc}{where}{g}{types}{bf}"


# What a destination holds before, by default, and the other component of the vector
# register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    t = k["t"]
    if k["dst"] in ("a", "b"):
        return bits(t, k[k["dst"]])
    if k["dst"] == "c":
        return cbits(k["ct"], k["c"])
    return (BEFORE if k["before"] is None else k["before"]) & (2**WIDTH[t] - 1)


def spec(k):
    """The result the section gives, as the bits of the destination."""
    if not HOLDS[k["guard"]]:
        return before(k)
    return bits(k["t"], k["a"] if nonneg(k["ct"], cbits(k["ct"], k["c"])) else k["b"])


# 64-bit values; a type takes the low bits.
INTS = [0xDEADBEEFCAFEF00D, 0, 2**64 - 1, 1, 0x8000000000000001, 0x7FFFFFFFFFFFFFFF,
        0x8000800080008000, 0x0123456789ABCDEF]
# Encodings of `.f32` and `.f64` as `a` and `b`: quiet and signalling NaNs with payloads,
# each of either sign, signed zeros, the smallest and the largest subnormal, infinities,
# one, the largest number and the smallest normal one.
SINGLES = [0x7FC00001, 0x7F800001, 0xFFFFFFFF, 0xFFC00000, 0x7FBFFFFF, 0x80000000, 0x00000000,
           0x00000001, 0x807FFFFF, 0x7F800000, 0xFF800000, 0x3F800000, 0x7F7FFFFF, 0x00800000,
           0xFF800001]
DOUBLES = [0x7FF8000000000001, 0x7FF0000000000001, 0xFFFFFFFFFFFFFFFF, 0xFFF8000000000000,
           0x7FF7FFFFFFFFFFFF, 0x8000000000000000, 0x0000000000000000, 0x0000000000000001,
           0x800FFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x3FF0000000000000,
           0x7FEFFFFFFFFFFFFF, 0x0010000000000000, 0xFFF0000000000001]
# The values of `c`.
CS32 = [0, 1, 2, 0xFFFFFFFF, 0xFFFFFFFE, 0x40000000, 0xC0000000, 0x7FFFFFFF, 0x80000000, 0x80000001]
CF32 = [0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x00000001, 0x80000001, 0x007FFFFF,
        0x807FFFFF, 0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
        0x7FC00000, 0xFFC00000, 0x7FC00001, 0xFFFFFFFF, 0x7F800001, 0x7FBFFFFF, 0xFF800001,
        0xFFBFFFFF]
# A `c` that is not negative and one that is.
POS = {"s32": 0, "f32": 0x00000000, "ftz": 0x00000000}
NEG = {"s32": 0xFFFFFFFF, "f32": 0xBF800000, "ftz": 0xBF800000}
# Integer constants outside the type, by the width: negative ones, ones with bits above it.
OUTSIDE = {16: [0x12345, 70000, -40000, -1, -32769, 0x10000, 0x1FFFF, 2**63, 2**64 - 1],
           32: [0x100000005, -1, -2**31 - 1, 2**32, 2**63 + 3, 2**64 - 1],
           64: [-1, -2, -2**63, 2**63, 2**64 - 1]}
# Constants as `c`.
CONSTS_S32 = [c(0), c(1), c(-1), c(0x7FFFFFFF), c(0x80000000), c(-0x80000000), c(0xFFFFFFFF),
              c(2**32), c(2**32 + 2**31), c(2**63), c(-2**32), c(0xFFFFFFFF80000000),
              c(0x17FFFFFFF), c(0x7FFFFFFE), c(0x80000001), c(-0x7FFFFFFF),
              c(0x7F7FFFFF), c(0x7F800000), c(0x7F800001), c(0x7FC00000), c(0x80000002), WARP]
CONSTS_F32 = [f32(v) for v in CF32] + \
             [f64(0x8000000000000000), f64(0xB6A0000000000000), f64(0x8000000000000001),
              f64(0xFFF8000000000000), f64(0xBFF0000000000000), f64(0x3FF0000000000000),
              f64(0x36A0000000000000)] + \
             [dec("1.5"), dec("-2.5"), dec("0.0")]
# What the destination holds before a guarded instruction: values a write would show, and
# their sign-extended and converted forms.
BEFORES = [0x5A5A5A5A, 0x80000000, 0x8000, 0x3F800000, 0x5A5A5A5A5A5A5A5A, 0x8000000000000000]
# The values of `a` and `b` under a guard: none of them is a value before.
GA, GB = 0xDEADBEEFCAFEF00D, 0x0123456789ABCDEF


def values(t):
    """The values of a type: the bits of its list."""
    w = WIDTH[t]
    ints = list(dict.fromkeys(v & (2**w - 1) for v in INTS))
    return {"f32": SINGLES, "f64": DOUBLES, "b32": ints + SINGLES, "b64": ints + DOUBLES}.get(t, ints)


def const(t, v):
    """A constant of the type with the bits `v`: `0f`/`0d` for a floating-point type, an
    integer for the others."""
    return {"f32": f32, "f64": f64}.get(t, c)(v)


def cconst(ct, v):
    return c(v) if ct == "s32" else f32(v)


CASES = []
for t in TYPES:
    w = WIDTH[t]
    vals = values(t)
    A, B = vals[0], vals[1]
    other = lambda i: vals[(i + 1) % len(vals)]
    floating = t in ("f32", "f64")
    q = REGS[t][0]
    for ct in CTS:
        P, N = r(POS[ct]), r(NEG[ct])
        # The grid of `c`.
        for v in (CS32 if ct == "s32" else CF32):
            CASES += [case(t, ct, r(A), r(B), r(v))]
        # The grid of the sources.
        for i, v in enumerate(vals):
            o = other(i)
            CASES += [case(t, ct, r(v), r(o), P), case(t, ct, r(o), r(v), N),
                      case(t, ct, const(t, v), r(o), P), case(t, ct, r(o), const(t, v), N),
                      case(t, ct, const(t, v), const(t, o), P), case(t, ct, const(t, o), const(t, v), N)]
        # Constants as `c`.
        for k in (CONSTS_S32 if ct == "s32" else CONSTS_F32):
            CASES += [case(t, ct, r(A), r(B), k)]
        # Registers of the other types the types take.
        cq = CREGS[ct][0]
        for o in REGS[t][1:]:
            CASES += [case(t, ct, r(A), r(B), P, regs=(o, o, o, cq)), case(t, ct, r(A), r(B), N, regs=(o, o, o, cq)),
                      case(t, ct, r(A), r(B), P, regs=(o, q, q, cq)), case(t, ct, r(A), r(B), P, regs=(q, o, q, cq)),
                      case(t, ct, r(A), r(B), N, regs=(q, q, o, cq))]
        for o in CREGS[ct][1:]:
            CASES += [case(t, ct, r(A), r(B), P, regs=(q, q, q, o)), case(t, ct, r(A), r(B), N, regs=(q, q, q, o))]
        # Components of a `.v2` register as sources.
        CASES += [case(t, ct, r(A, "comp"), r(B), P), case(t, ct, r(A), r(B, "comp"), N),
                  case(t, ct, r(A, "comp"), r(B, "comp"), N), case(t, ct, r(A), r(B), r(POS[ct], "comp")),
                  case(t, ct, r(A), r(B), r(NEG[ct], "comp"))]
        # The guard, over the values before.
        cs = [P, N] if ct == "s32" else [P, N, r(0x7FC00000), r(0x80000001)]
        for g in ("p", "q", "!p", "!q"):
            for cc in cs:
                for bf in dict.fromkeys(x & (2**w - 1) for x in BEFORES):
                    CASES += [case(t, ct, r(GA), r(GB), cc, guard=g, before=bf)]
            # With constants as sources.
            CASES += [case(t, ct, const(t, A), const(t, B), P, guard=g),
                      case(t, ct, const(t, A), const(t, B), N, guard=g)]
        # The destination: components of a vector register, and the register of a source.
        for cc in (P, N):
            for dst in ("comp", "first"):
                for g in (None, "p", "q"):
                    CASES += [case(t, ct, r(A), r(B), cc, dst=dst, guard=g)]
            CASES += [case(t, ct, r(A), r(B), cc, dst="a"), case(t, ct, r(A), r(B), cc, dst="b"),
                      case(t, ct, r(A), r(B), cc, dst="a", guard="p"), case(t, ct, r(A), r(B), cc, dst="b", guard="q")]
            for o in REGS[t][1:]:
                CASES += [case(t, ct, r(A), r(B), cc, dst="comp", regs=(o, o, o, cq)),
                          case(t, ct, r(A), r(B), cc, dst="comp", guard="q", regs=(o, o, o, cq))]
        # The destination the register of `c`: a `.b32` register, which every 32-bit type
        # and both second types take.
        if w == 32:
            for cc in (P, N, r(0x80000001), r(0x7FC00000)) if ct != "s32" else (P, N):
                CASES += [case(t, ct, r(A), r(B), cc, dst="c", regs=("b32", "b32", "b32", "b32")),
                          case(t, ct, r(A), r(B), cc, dst="c", guard="p", regs=("b32", "b32", "b32", "b32")),
                          case(t, ct, r(A), r(B), cc, dst="c", guard="q", regs=("b32", "b32", "b32", "b32"))]
        # `c` moved into its register from a constant, which the assembler can follow.
        for v in ([0, 0xFFFFFFFF, 0x7FFFFFFF, 0x80000000, 0x7FFFFFFE, 0x80000001, 0x7F800000,
                   0x7F800001] if ct == "s32" else
                  [0x80000000, 0x80000001, 0x807FFFFF, 0x7FC00000, 0xFF800001, 0x3F800000]):
            CASES += [case(t, ct, r(A), r(B), r(v, "mov"))]
        # `c` in a `.b32` register that an instruction of another kind wrote.
        if ct == "s32":
            for v in (0x40400000, 0xBF800000, 5, 0x80000005, 0x80000000):
                CASES += [case(t, ct, r(A), r(B), r(v, "fadd"), regs=(q, q, q, "b32"))]
        else:
            for v in (3, 0xFFFFFFFF, 0x80000000, 0x80000001, 0x7FC00000):
                CASES += [case(t, ct, r(A), r(B), r(v, "iadd"), regs=(q, q, q, "b32"))]
    # Integer constants outside the type, `WARP_SZ`, and constants that are converted.
    for ct in CTS:
        P, N = r(POS[ct]), r(NEG[ct])
        if not floating:
            for v in OUTSIDE[w]:
                CASES += [case(t, ct, c(v), r(A), P), case(t, ct, r(A), c(v), N), case(t, ct, c(v), c(5), P)]
            CASES += [case(t, ct, WARP, r(A), P), case(t, ct, r(A), WARP, N)]
        if t == "b32":
            for v in SINGLES[:6]:
                CASES += [case(t, ct, f32(v), r(A), P), case(t, ct, r(A), f32(v), N)]
        if t == "b64":
            for v in DOUBLES[:6]:
                CASES += [case(t, ct, f64(v), r(A), P), case(t, ct, r(A), f64(v), N)]
            CASES += [case(t, ct, dec("1.5"), r(A), P), case(t, ct, r(A), dec("-2.5"), N)]
        if t == "f32":
            for v in (0x3FB999999999999A, 0x7FF8000020000000, 0xFFF0000000000001, 0xC004000000000000):
                CASES += [case(t, ct, f64(v), r(A), P), case(t, ct, r(A), f64(v), N)]
            for x in ("1.5", "0.1", "-2.5"):
                CASES += [case(t, ct, dec(x), r(A), P), case(t, ct, r(A), dec(x), N)]
        if t == "f64":
            for x in ("1.5", "0.1", "-2.5"):
                CASES += [case(t, ct, dec(x), r(A), P), case(t, ct, r(A), dec(x), N)]
    # `a` and `b` in a register of the bit-size type that an instruction of another kind
    # wrote: a floating-point one before an integer or bit-size type, an integer one before
    # a floating-point type.
    bw = f"b{w}"
    if floating:
        kind = "iadd"
        written = [3, 0x7FC00001, 0x80000000] if w == 32 else [3, 0x7FF8000000000001, 0x8000000000000000]
    else:
        kind = "fadd"
        written = {16: [0x4200, 0xBC00, 5], 32: [0x40400000, 0xBF800000, 5],
                   64: [0x4008000000000000, 0xBFF0000000000000, 5]}[w]
    for ct in ("s32", "f32"):
        P, N = r(POS[ct]), r(NEG[ct])
        cq = CREGS[ct][0]
        for v in written:
            CASES += [case(t, ct, r(v, kind), r(A), P, regs=(q, bw, q, cq)),
                      case(t, ct, r(A), r(v, kind), N, regs=(q, q, bw, cq))]
# The examples of the section: `slct.u32.s32 x, y, z, val;` and
# `slct.ftz.u64.f32 A, B, C, fval;`.
CASES += [case("u32", "s32", r(7), r(9), r(0xFFFFFFF6)), case("u64", "ftz", r(7), r(9), r(0x80000001))]

# A case is there once: the lists above meet where a value of one is a value of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first, for every `.dtype` with each kind of second type, and whether `c`
    # selects `a` or `b`. The first component keeps its value, as the spec says.
    'slct.b16.s32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.b16.s32 0xf00d or 0x0 by 0x0 to a component under @q with registers .u16, .u16, .u16, .s32': (0x1111, "D1"),
    'slct.b16.s32 0xf00d or 0x0 by 0x0 to a component under @q with registers .s16, .s16, .s16, .s32': (0x1111, "D1"),
    'slct.b16.s32 0xf00d or 0x0 by 0x0 to a component under @q with registers .f16, .f16, .f16, .s32': (0x1111, "D1"),
    'slct.b16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q': (0x1111, "D1"),
    'slct.b16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q with registers .u16, .u16, .u16, .s32': (0x1111, "D1"),
    'slct.b16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q with registers .s16, .s16, .s16, .s32': (0x1111, "D1"),
    'slct.b16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q with registers .f16, .f16, .f16, .s32': (0x1111, "D1"),
    'slct.b16.f32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.b16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .u16, .u16, .u16, .f32': (0x1111, "D1"),
    'slct.b16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .s16, .s16, .s16, .f32': (0x1111, "D1"),
    'slct.b16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .f16, .f16, .f16, .f32': (0x1111, "D1"),
    'slct.b16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q': (0x1111, "D1"),
    'slct.b16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .u16, .u16, .u16, .f32': (0x1111, "D1"),
    'slct.b16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .s16, .s16, .s16, .f32': (0x1111, "D1"),
    'slct.b16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .f16, .f16, .f16, .f32': (0x1111, "D1"),
    'slct.ftz.b16.f32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.ftz.b16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .u16, .u16, .u16, .f32': (0x1111, "D1"),
    'slct.ftz.b16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .s16, .s16, .s16, .f32': (0x1111, "D1"),
    'slct.ftz.b16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .f16, .f16, .f16, .f32': (0x1111, "D1"),
    'slct.ftz.b16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q': (0x1111, "D1"),
    'slct.ftz.b16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .u16, .u16, .u16, .f32': (0x1111, "D1"),
    'slct.ftz.b16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .s16, .s16, .s16, .f32': (0x1111, "D1"),
    'slct.ftz.b16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .f16, .f16, .f16, .f32': (0x1111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .u32, .u32, .u32, .s32': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .s32, .s32, .s32, .s32': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .f32, .f32, .f32, .s32': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .f16x2, .f16x2, .f16x2, .s32': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q with registers .u32, .u32, .u32, .s32': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q with registers .s32, .s32, .s32, .s32': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q with registers .f32, .f32, .f32, .s32': (0x11111111, "D1"),
    'slct.b32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q with registers .f16x2, .f16x2, .f16x2, .s32': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .u32, .u32, .u32, .f32': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .s32, .s32, .s32, .f32': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .f32, .f32, .f32, .f32': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .f16x2, .f16x2, .f16x2, .f32': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .u32, .u32, .u32, .f32': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .s32, .s32, .s32, .f32': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .f32, .f32, .f32, .f32': (0x11111111, "D1"),
    'slct.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .f16x2, .f16x2, .f16x2, .f32': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .u32, .u32, .u32, .f32': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .s32, .s32, .s32, .f32': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .f32, .f32, .f32, .f32': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .f16x2, .f16x2, .f16x2, .f32': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .u32, .u32, .u32, .f32': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .s32, .s32, .s32, .f32': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .f32, .f32, .f32, .f32': (0x11111111, "D1"),
    'slct.ftz.b32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .f16x2, .f16x2, .f16x2, .f32': (0x11111111, "D1"),
    'slct.b64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.b64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .u64, .u64, .u64, .s32': (0x1111111111111111, "D1"),
    'slct.b64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .s64, .s64, .s64, .s32': (0x1111111111111111, "D1"),
    'slct.b64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .f64, .f64, .f64, .s32': (0x1111111111111111, "D1"),
    'slct.b64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q': (0x1111111111111111, "D1"),
    'slct.b64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q with registers .u64, .u64, .u64, .s32': (0x1111111111111111, "D1"),
    'slct.b64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q with registers .s64, .s64, .s64, .s32': (0x1111111111111111, "D1"),
    'slct.b64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q with registers .f64, .f64, .f64, .s32': (0x1111111111111111, "D1"),
    'slct.b64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.b64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .u64, .u64, .u64, .f32': (0x1111111111111111, "D1"),
    'slct.b64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .s64, .s64, .s64, .f32': (0x1111111111111111, "D1"),
    'slct.b64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .f64, .f64, .f64, .f32': (0x1111111111111111, "D1"),
    'slct.b64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x1111111111111111, "D1"),
    'slct.b64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .u64, .u64, .u64, .f32': (0x1111111111111111, "D1"),
    'slct.b64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .s64, .s64, .s64, .f32': (0x1111111111111111, "D1"),
    'slct.b64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .f64, .f64, .f64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.b64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.ftz.b64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .u64, .u64, .u64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.b64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .s64, .s64, .s64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.b64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .f64, .f64, .f64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.b64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x1111111111111111, "D1"),
    'slct.ftz.b64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .u64, .u64, .u64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.b64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .s64, .s64, .s64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.b64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .f64, .f64, .f64, .f32': (0x1111111111111111, "D1"),
    'slct.u16.s32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.u16.s32 0xf00d or 0x0 by 0x0 to a component under @q with registers .s16, .s16, .s16, .s32': (0x1111, "D1"),
    'slct.u16.s32 0xf00d or 0x0 by 0x0 to a component under @q with registers .b16, .b16, .b16, .s32': (0x1111, "D1"),
    'slct.u16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q': (0x1111, "D1"),
    'slct.u16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q with registers .s16, .s16, .s16, .s32': (0x1111, "D1"),
    'slct.u16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q with registers .b16, .b16, .b16, .s32': (0x1111, "D1"),
    'slct.u16.f32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.u16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .s16, .s16, .s16, .f32': (0x1111, "D1"),
    'slct.u16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .b16, .b16, .b16, .f32': (0x1111, "D1"),
    'slct.u16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q': (0x1111, "D1"),
    'slct.u16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .s16, .s16, .s16, .f32': (0x1111, "D1"),
    'slct.u16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .b16, .b16, .b16, .f32': (0x1111, "D1"),
    'slct.ftz.u16.f32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.ftz.u16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .s16, .s16, .s16, .f32': (0x1111, "D1"),
    'slct.ftz.u16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .b16, .b16, .b16, .f32': (0x1111, "D1"),
    'slct.ftz.u16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q': (0x1111, "D1"),
    'slct.ftz.u16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .s16, .s16, .s16, .f32': (0x1111, "D1"),
    'slct.ftz.u16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .b16, .b16, .b16, .f32': (0x1111, "D1"),
    'slct.u32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.u32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .s32, .s32, .s32, .s32': (0x11111111, "D1"),
    'slct.u32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .b32, .b32, .b32, .s32': (0x11111111, "D1"),
    'slct.u32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q': (0x11111111, "D1"),
    'slct.u32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q with registers .s32, .s32, .s32, .s32': (0x11111111, "D1"),
    'slct.u32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q with registers .b32, .b32, .b32, .s32': (0x11111111, "D1"),
    'slct.u32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.u32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .s32, .s32, .s32, .f32': (0x11111111, "D1"),
    'slct.u32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.u32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x11111111, "D1"),
    'slct.u32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .s32, .s32, .s32, .f32': (0x11111111, "D1"),
    'slct.u32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.ftz.u32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.ftz.u32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .s32, .s32, .s32, .f32': (0x11111111, "D1"),
    'slct.ftz.u32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.ftz.u32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x11111111, "D1"),
    'slct.ftz.u32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .s32, .s32, .s32, .f32': (0x11111111, "D1"),
    'slct.ftz.u32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.u64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.u64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .s64, .s64, .s64, .s32': (0x1111111111111111, "D1"),
    'slct.u64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .b64, .b64, .b64, .s32': (0x1111111111111111, "D1"),
    'slct.u64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q': (0x1111111111111111, "D1"),
    'slct.u64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q with registers .s64, .s64, .s64, .s32': (0x1111111111111111, "D1"),
    'slct.u64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q with registers .b64, .b64, .b64, .s32': (0x1111111111111111, "D1"),
    'slct.u64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.u64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .s64, .s64, .s64, .f32': (0x1111111111111111, "D1"),
    'slct.u64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.u64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x1111111111111111, "D1"),
    'slct.u64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .s64, .s64, .s64, .f32': (0x1111111111111111, "D1"),
    'slct.u64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.u64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.ftz.u64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .s64, .s64, .s64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.u64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.u64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x1111111111111111, "D1"),
    'slct.ftz.u64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .s64, .s64, .s64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.u64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.s16.s32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.s16.s32 0xf00d or 0x0 by 0x0 to a component under @q with registers .u16, .u16, .u16, .s32': (0x1111, "D1"),
    'slct.s16.s32 0xf00d or 0x0 by 0x0 to a component under @q with registers .b16, .b16, .b16, .s32': (0x1111, "D1"),
    'slct.s16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q': (0x1111, "D1"),
    'slct.s16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q with registers .u16, .u16, .u16, .s32': (0x1111, "D1"),
    'slct.s16.s32 0xf00d or 0x0 by 0xffffffff to a component under @q with registers .b16, .b16, .b16, .s32': (0x1111, "D1"),
    'slct.s16.f32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.s16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .u16, .u16, .u16, .f32': (0x1111, "D1"),
    'slct.s16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .b16, .b16, .b16, .f32': (0x1111, "D1"),
    'slct.s16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q': (0x1111, "D1"),
    'slct.s16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .u16, .u16, .u16, .f32': (0x1111, "D1"),
    'slct.s16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .b16, .b16, .b16, .f32': (0x1111, "D1"),
    'slct.ftz.s16.f32 0xf00d or 0x0 by 0x0 to a component under @q': (0x1111, "D1"),
    'slct.ftz.s16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .u16, .u16, .u16, .f32': (0x1111, "D1"),
    'slct.ftz.s16.f32 0xf00d or 0x0 by 0x0 to a component under @q with registers .b16, .b16, .b16, .f32': (0x1111, "D1"),
    'slct.ftz.s16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q': (0x1111, "D1"),
    'slct.ftz.s16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .u16, .u16, .u16, .f32': (0x1111, "D1"),
    'slct.ftz.s16.f32 0xf00d or 0x0 by 0xbf800000 to a component under @q with registers .b16, .b16, .b16, .f32': (0x1111, "D1"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .u32, .u32, .u32, .s32': (0x11111111, "D1"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .b32, .b32, .b32, .s32': (0x11111111, "D1"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q': (0x11111111, "D1"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q with registers .u32, .u32, .u32, .s32': (0x11111111, "D1"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0xffffffff to a component under @q with registers .b32, .b32, .b32, .s32': (0x11111111, "D1"),
    'slct.s32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.s32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .u32, .u32, .u32, .f32': (0x11111111, "D1"),
    'slct.s32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.s32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x11111111, "D1"),
    'slct.s32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .u32, .u32, .u32, .f32': (0x11111111, "D1"),
    'slct.s32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.ftz.s32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.ftz.s32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .u32, .u32, .u32, .f32': (0x11111111, "D1"),
    'slct.ftz.s32.f32 0xcafef00d or 0x0 by 0x0 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.ftz.s32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x11111111, "D1"),
    'slct.ftz.s32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .u32, .u32, .u32, .f32': (0x11111111, "D1"),
    'slct.ftz.s32.f32 0xcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.s64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.s64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .u64, .u64, .u64, .s32': (0x1111111111111111, "D1"),
    'slct.s64.s32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .b64, .b64, .b64, .s32': (0x1111111111111111, "D1"),
    'slct.s64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q': (0x1111111111111111, "D1"),
    'slct.s64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q with registers .u64, .u64, .u64, .s32': (0x1111111111111111, "D1"),
    'slct.s64.s32 0xdeadbeefcafef00d or 0x0 by 0xffffffff to a component under @q with registers .b64, .b64, .b64, .s32': (0x1111111111111111, "D1"),
    'slct.s64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.s64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .u64, .u64, .u64, .f32': (0x1111111111111111, "D1"),
    'slct.s64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.s64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x1111111111111111, "D1"),
    'slct.s64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .u64, .u64, .u64, .f32': (0x1111111111111111, "D1"),
    'slct.s64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.s64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.ftz.s64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .u64, .u64, .u64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.s64.f32 0xdeadbeefcafef00d or 0x0 by 0x0 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.s64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q': (0x1111111111111111, "D1"),
    'slct.ftz.s64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .u64, .u64, .u64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.s64.f32 0xdeadbeefcafef00d or 0x0 by 0xbf800000 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.f32.s32 0x7fc00001 or 0x7f800001 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.f32.s32 0x7fc00001 or 0x7f800001 by 0x0 to a component under @q with registers .b32, .b32, .b32, .s32': (0x11111111, "D1"),
    'slct.f32.s32 0x7fc00001 or 0x7f800001 by 0xffffffff to a component under @q': (0x11111111, "D1"),
    'slct.f32.s32 0x7fc00001 or 0x7f800001 by 0xffffffff to a component under @q with registers .b32, .b32, .b32, .s32': (0x11111111, "D1"),
    'slct.f32.f32 0x7fc00001 or 0x7f800001 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.f32.f32 0x7fc00001 or 0x7f800001 by 0x0 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.f32.f32 0x7fc00001 or 0x7f800001 by 0xbf800000 to a component under @q': (0x11111111, "D1"),
    'slct.f32.f32 0x7fc00001 or 0x7f800001 by 0xbf800000 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.ftz.f32.f32 0x7fc00001 or 0x7f800001 by 0x0 to a component under @q': (0x11111111, "D1"),
    'slct.ftz.f32.f32 0x7fc00001 or 0x7f800001 by 0x0 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.ftz.f32.f32 0x7fc00001 or 0x7f800001 by 0xbf800000 to a component under @q': (0x11111111, "D1"),
    'slct.ftz.f32.f32 0x7fc00001 or 0x7f800001 by 0xbf800000 to a component under @q with registers .b32, .b32, .b32, .f32': (0x11111111, "D1"),
    'slct.f64.s32 0x7ff8000000000001 or 0x7ff0000000000001 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.f64.s32 0x7ff8000000000001 or 0x7ff0000000000001 by 0x0 to a component under @q with registers .b64, .b64, .b64, .s32': (0x1111111111111111, "D1"),
    'slct.f64.s32 0x7ff8000000000001 or 0x7ff0000000000001 by 0xffffffff to a component under @q': (0x1111111111111111, "D1"),
    'slct.f64.s32 0x7ff8000000000001 or 0x7ff0000000000001 by 0xffffffff to a component under @q with registers .b64, .b64, .b64, .s32': (0x1111111111111111, "D1"),
    'slct.f64.f32 0x7ff8000000000001 or 0x7ff0000000000001 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.f64.f32 0x7ff8000000000001 or 0x7ff0000000000001 by 0x0 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.f64.f32 0x7ff8000000000001 or 0x7ff0000000000001 by 0xbf800000 to a component under @q': (0x1111111111111111, "D1"),
    'slct.f64.f32 0x7ff8000000000001 or 0x7ff0000000000001 by 0xbf800000 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.f64.f32 0x7ff8000000000001 or 0x7ff0000000000001 by 0x0 to a component under @q': (0x1111111111111111, "D1"),
    'slct.ftz.f64.f32 0x7ff8000000000001 or 0x7ff0000000000001 by 0x0 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
    'slct.ftz.f64.f32 0x7ff8000000000001 or 0x7ff0000000000001 by 0xbf800000 to a component under @q': (0x1111111111111111, "D1"),
    'slct.ftz.f64.f32 0x7ff8000000000001 or 0x7ff0000000000001 by 0xbf800000 to a component under @q with registers .b64, .b64, .b64, .f32': (0x1111111111111111, "D1"),
}

# What differs with the optimizer of the assembler on only (D30), which is outside the
# model; `-O3` compares with both lists. `slct.s32.s32` with a constant `c`, or one moved
# into a register from a constant, whose low 32 bits are `0x7f800001`, `0x7fc00000`,
# `0x7ffffffe` or `0x7fffffff` (which select `b`) or `0x80000000` (which selects `a`): the
# assembler selects as if `c` were a single, a NaN or a negative zero. On both sides of the
# two changes the probe has `0x7f7fffff`, `0x7f800000` (`a`, as the section says) and
# `0x80000001`, `0x80000002` (`b`), which are not listed.
DEVIATES_O3 = {
    'slct.s32.s32 0xcafef00d or 0x0 by const 2147483647': (0x0, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by const 2147483648': (0xcafef00d, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by const -2147483648': (0xcafef00d, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by const 6442450944': (0xcafef00d, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by const 18446744071562067968': (0xcafef00d, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by const 6442450943': (0x0, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by const 2147483646': (0x0, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by const 2139095041': (0x0, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by const 2143289344': (0x0, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0x7fffffff moved from a constant': (0x0, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0x80000000 moved from a constant': (0xcafef00d, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0x7ffffffe moved from a constant': (0x0, "D30"),
    'slct.s32.s32 0xcafef00d or 0x0 by 0x7f800001 moved from a constant': (0x0, "D30"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector, which the instruction does not name."""
    regs = sorted({x for k in cases for x in k["regs"][:3]})
    cregs = sorted({k["regs"][3] for k in cases})
    vd = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")})
    va = sorted({k["regs"][1] for k in cases if k["a"][0] == "reg" and k["a"][2] == "comp"})
    vb = sorted({k["regs"][2] for k in cases if k["b"][0] == "reg" and k["b"][2] == "comp"})
    vc = sorted({k["regs"][3] for k in cases if k["c"][0] == "reg" and k["c"][2] == "comp"})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b16 %z16;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %x_{t}, %y_{t};")
    for t in cregs:
        lines.append(f" .reg .{t} %c_{t};")
    for pre, ts in (("vd", vd), ("va", va), ("vb", vb), ("vc", vc)):
        for t in ts:
            lines.append(f" .reg .v2 .{t} %{pre}_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;", " mov.b16 %z16, 0x8000;"]
    body = []

    def load(v, w, rt, reg, vec, kind):
        """Load the bits `v` into `reg` (of type `rt`), or into the second component of the
        vector `vec`; the operand."""
        at = f"[%buf+{8 * len(mem)}]"
        mem.append(v)
        if kind == "ld":
            body.append(f" ld.global.b{w} {reg}, {at};")
        elif kind == "comp":
            body.append(f" ld.global.b{w} {reg}, {at}; mov.b{w} {vec}.y, {reg}; mov.b{w} {vec}.x, 0x55;")
            return f"{vec}.y"
        elif kind == "fadd":
            zero = {16: "%z16", 32: "0f80000000", 64: "0d8000000000000000"}[w]
            body.append(f" ld.global.b{w} {reg}, {at}; add.f{w} {reg}, {reg}, {zero};")
        elif kind == "iadd":
            body.append(f" ld.global.b{w} {reg}, {at}; add.u{w} {reg}, {reg}, 0;")
        elif kind == "mov":
            body.append(f" mov.b{w} {reg}, {v:#x};")
        return reg

    for i, k in enumerate(cases):
        t, w, ct = k["t"], WIDTH[k["t"]], k["ct"]
        ctt = "s32" if ct == "s32" else "f32"
        rd, ra, rb, rc = k["regs"]
        a = load(bits(t, k["a"]), w, ra, f"%x_{ra}", f"%va_{ra}", k["a"][2]) if k["a"][0] == "reg" else text(k["a"])
        b = load(bits(t, k["b"]), w, rb, f"%y_{rb}", f"%vb_{rb}", k["b"][2]) if k["b"][0] == "reg" else text(k["b"])
        cc = load(cbits(ct, k["c"]), 32, rc, f"%c_{rc}", f"%vc_{rc}", k["c"][2]) if k["c"][0] == "reg" else text(k["c"])
        guard = "" if k["guard"] is None else f"@%{k['guard']} ".replace("%!", "!%")
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "a": a, "b": b, "c": cc}.get(k["dst"], f"%vd_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %vd_{rd}.{other}, {FIRST & (2**w - 1)};")
        if k["dst"] not in ("a", "b", "c"):
            body.append(f" mov.b{w} {dst}, {before(k)};")
        body.append(f" {guard}{opcode(k)} {dst}, {a}, {b}, {cc};")
        body.append(f" mov.b{w} %d_{rd}, {dst}; st.global.b{w} [%buf+OUT+{16 * i}], %d_{rd};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %d_{rd}, %vd_{rd}.{other}; st.global.b{w} [%buf+OUT+{16 * i + 8}], %d_{rd};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "slct.ptx"), os.path.join(TMP, "slct.o")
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
    the vector register where the destination is a component. The cases are run in a few
    modules, so that none is too large for the assembler or the command line."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(CASES), 1000):
        got += run(CASES[i:i + 1000], runner, opt)
    return list(zip(CASES, got))


# The constants of `c` of the disassembly with the constant in the instruction.
SASS_CONSTS = [0, 0x7F7FFFFF, 0x7F800000, 0x7F800001, 0x7FC00000, 0x7FFFFFFE, 0x7FFFFFFF,
               0x80000000, 0x80000001, 0x80000002, 0xFF800000, 0xFFFFFFFF]


def sass():
    """The machine code from the first load to the store of the result, of `@q slct d, a, b,
    c` with registers loaded from memory, for each form, with -O0 and -O3: an instruction
    that writes the destination without the guard would show here. With -O0 the guard is
    the last select (`SEL d, new, old, P0`); with -O3 the loads of `a` and `b` into the
    destination are predicated on the comparison and on the guard."""
    for opt in ("-O0", "-O3"):
        for ct in CTS:
            for t in TYPES:
                k = case(t, ct, r(1), r(2), r(3), guard="q")
                w, ctt = WIDTH[t], "s32" if ct == "s32" else "f32"
                src = "\n".join([
                    ".version 9.2", ".target sm_120", ".address_size 64",
                    ".visible .entry k(.param .u64 pbuf) {",
                    f" .reg .u64 %buf; .reg .pred %q; .reg .b{w} %d, %a, %b; .reg .{ctt} %c; .reg .u32 %one;",
                    " ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
                    " setp.eq.u32 %q, %one, 0;", f" ld.global.b{w} %d, [%buf+8];",
                    f" ld.global.b{w} %a, [%buf+16];", f" ld.global.b{w} %b, [%buf+24];",
                    f" ld.global.{ctt} %c, [%buf+32];", f" @%q {opcode(k)} %d, %a, %b, %c;",
                    f" st.global.b{w} [%buf+40], %d;", " ret;", "}", ""])
                path, image = os.path.join(TMP, "g.ptx"), os.path.join(TMP, "g.o")
                open(path, "w").write(src)
                subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, path], check=True)
                dis = subprocess.run([f"{CUDA}/bin/cuobjdump", "-sass", image],
                                     capture_output=True, text=True, check=True).stdout
                ins = [re.sub(r"\s+", " ", re.sub(r"/\*.*?\*/", "", l)).strip().rstrip(" ;")
                       for l in dis.splitlines() if re.match(r"\s+/\*[0-9a-f]{4}\*/", l)]
                ins = [x for x in ins if x and not x.startswith("NOP")]
                first = next(i for i, x in enumerate(ins) if x.startswith("LDG"))
                st = next(i for i, x in enumerate(ins) if x.startswith("STG"))
                print(f"{opt} {opcode(k):20} " + "; ".join(ins[first:st]))
    # With the constant `c` in the instruction (D30): which source the code loads into the
    # destination, with -O3, for the constants on both sides of each change.
    for t in ("s32", "u32"):
        for kc in SASS_CONSTS:
            w = WIDTH[t]
            src = "\n".join([
                ".version 9.2", ".target sm_120", ".address_size 64",
                ".visible .entry k(.param .u64 pbuf) {",
                f" .reg .u64 %buf; .reg .b{w} %d, %a, %b;",
                " ld.param.u64 %buf, [pbuf];", f" ld.global.b{w} %a, [%buf+16];",
                f" ld.global.b{w} %b, [%buf+24];", f" slct.{t}.s32 %d, %a, %b, {kc:#x};",
                f" st.global.b{w} [%buf+40], %d;", " ret;", "}", ""])
            path, image = os.path.join(TMP, "g.ptx"), os.path.join(TMP, "g.o")
            open(path, "w").write(src)
            subprocess.run([f"{CUDA}/bin/ptxas", "-O3", "-arch=sm_120", "-o", image, path], check=True)
            dis = subprocess.run([f"{CUDA}/bin/cuobjdump", "-sass", image],
                                 capture_output=True, text=True, check=True).stdout
            ins = [re.sub(r"\s+", " ", re.sub(r"/\*.*?\*/", "", l)).strip().rstrip(" ;")
                   for l in dis.splitlines() if re.match(r"\s+/\*[0-9a-f]{4}\*/", l)]
            body = [x for x in ins if x.startswith(("LDG", "SEL", "ISETP", "FSETP", "MOV ", "STG"))]
            loads = "a" if any("+0x10]" in x for x in body) else ""
            loads += "b" if any("+0x18]" in x for x in body) else ""
            want = "a" if kc < 2**31 else "b"
            print(f"-O3 slct.{t}.s32 d, a, b, {kc:#010x}: loads {loads or '?'}, the section {want}   "
                  + "; ".join(body))


def main():
    if "--sass" in sys.argv:
        sass()
        return 0
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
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
        elif n in deviates:
            used.add(n)
            seen, entry = deviates[n]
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
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
