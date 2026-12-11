#!/usr/bin/env python3
"""Half-precision `set` on the device (PTX ISA 9.7.8.1).

    set.CmpOp{.ftz}.f16.stype            d, a, b;      (and .BoolOp with {!}c)
    set.CmpOp.bf16.stype                 d, a, b;
    set.CmpOp{.ftz}.dtype.f16            d, a, b;      .dtype = { .u16, .s16, .u32, .s32 }
    set.CmpOp.dtype.bf16                 d, a, b;      .dtype = { .u16, .s16, .u32, .s32 }
    set.CmpOp{.ftz}.dtype.f16x2          d, a, b;      .dtype = { .f16x2, .u32, .s32 }
    set.CmpOp.dtype.bf16x2               d, a, b;      .dtype = { .bf16x2, .u32, .s32 }

The Description of the section: where the result is true, `0xffffffff` is written for `.u32`
and `.s32`, `0xffff` for `.u16` and `.s16`, 1.0 in the target format for `.f16` and `.bf16`;
where it is false, 0; for a packed source type the two results "are packed in the 32-bit
destination operand", element 0 in bits 0 to 15, with `0xffff` or 1.0 (`.f16x2`, `.bf16x2`)
in each half. The Semantics of the section has `stype == .bf16x2` and `stype == .bf16` where
the Description and the rest of the block read `dtype`; this compares with the Description
(`set.lt.u32.bf16x2` writes `0xffff` and not 1.0 in a half where it holds, and the device
agrees).

This runs the instruction on the local GPU, the module assembled by `ptxas -O0`, and compares
every word with what the section says, computed here from the text of the spec and not from
the model: the Floating Point Notes for the comparisons, "subnormal inputs ... are flushed to
sign preserving zero" for `.ftz`, signed or unsigned comparisons for the integer source
types, the bit-size types with `eq` and `ne`. A case runs the instruction once for each
destination type its source type has (`DTYPES`), each into a register of its own that holds
`0x5a5a5a5a` (cut to its width) before, so that a write shows. What the device gives for the
cases in which the instruction is executed and whose form the model defines is written into
`Tests/Instructions/SetHalfVectors.lean` (`scripts/probes/set-half-vectors.py`), where the
model is checked against it. The other cases are compared with the spec here only.

The cases:

* each comparison the source type takes with each source type and `.ftz` where it goes, every
  destination type of the source type, and every pair of the edges of the source type as `a`
  and `b`: nineteen for `.f16` and `.bf16` (both zeros, one and minus one, two, the smallest
  and the largest subnormal number of either sign, the smallest normal number of either
  sign, the largest finite number of either sign, both infinities, quiet and signalling NaNs
  of either sign), for a packed type in element 0 with another pair in element 1, so that
  each element has each pair once; nine for `.f32` and `.f64` (both zeros, one, minus one,
  the smallest subnormal number, the largest finite number, an infinity, a quiet and a
  signalling NaN), eight for an integer type of `n` bits (0, 1, 2, `2^(n-1) - 1`,
  `2^(n-1)`, `2^(n-1) + 1`, `2^n - 2`, `2^n - 1`);
* each Boolean operator with comparisons that hold and that do not, `c` a predicate register
  that is true or false and its complement, and twelve constants (the `.f16` types; `ptxas`
  takes none with a `.bf16` type);
* each Boolean operator with `.ftz` and without, for `.f16`, `.f16x2` and `.f32` sources, with
  a subnormal operand that `.ftz` makes zero;
* each destination type with each source type under a guard that holds and one that does
  not, also negated, with and without `.xor`, over seven values before;
* registers of each type the destination type and the source type take (5.2.1: for a source
  type that is not half precision every type of its size for a bit-size type, `.f16x2` among
  those of 32 bits, the integer and bit-size types for an integer type, the type itself and
  the bit-size type for `.f32` and `.f64`), components of `.v2` registers as destination and
  as sources, one register as both sources, the
  register of a source as destination; constants as sources of the types that are not
  half precision;
* the eight examples of the section.

**Where the device does not do what the section says**: under a guard that does not hold
with the destination type `.f16` or `.bf16`, or `.u32` and `.s32` with a 16-bit source type,
the destination changes (`docs/deviations.md`, D27): an integer destination by the rule in
`kept`, an `.f16` or `.bf16` one to a value that depends on bits outside the register, of
which the probe asks only that some case shows the change; and a constant third source whose
low 32 bits are zero is read as false (D4). Such a case is `ok` as long as the device gives
what the rule or the record says, and fails when a later toolkit changes it.

  set-half.py            compare with the spec and the recorded results; exit status 1 on a difference
  set-half.py --record   print what the device gives beside what the section says
  set-half.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import math, os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

HALF = ["f16", "bf16", "f16x2", "bf16x2"]
OTHER = ["b16", "b32", "b64", "u16", "u32", "u64", "s16", "s32", "s64", "f32", "f64"]
CMPS = ["eq", "ne", "lt", "le", "gt", "ge", "equ", "neu", "ltu", "leu", "gtu", "geu", "num", "nan"]
SLOTS = 8


def packed(t): return t.endswith("x2")
def brain(t): return t.startswith("bf")


def width(t):
    if packed(t):
        return 32
    if t in ("f16", "bf16"):
        return 16
    return int(t[1:])


def cmps(st):
    """The comparisons of the section that go with the source type: all fourteen with a
    floating-point type, `eq` to `ge` with an integer type, `eq` and `ne` with a bit-size
    type (as `ptxas` takes them)."""
    if st[0] == "f" or st in HALF:
        return CMPS
    return CMPS[:6] if st[0] in "us" else CMPS[:2]


def ftz_fits(dt, st): return st in ("f16", "f16x2", "f32") and not brain(dt)


def dtypes(st, ftz=False):
    """The destination types the syntax gives the source type."""
    ds = {"f16": ["f16", "bf16", "u16", "s16", "u32", "s32"], "bf16": ["bf16", "u16", "s16", "u32", "s32"],
          "f16x2": ["f16x2", "u32", "s32"], "bf16x2": ["bf16x2", "u32", "s32"]}.get(st, ["f16", "bf16"])
    return [d for d in ds if not ftz or ftz_fits(d, st)]


def reg(v): return ("reg", v)


def case(cmp, st, a, b, ftz=False, op=None, cc=None, dst="all", dt=None, guard=None,
         regs=None, before=None):
    """One case: `set.cmp{.op}{.ftz}.dt.st d, a, b{, cc}` for each destination type of the
    case. `a` and `b` are `("reg", bits)` or `("const", text, bits)`. `dst` is `all` (every
    destination type, each into a scalar register of its own), `reg` (the type `dt` into a
    register of type `regs[2]`), `x` or `y` (a component of a `.v2` register of `regs[2]`),
    or `a` / `b` (the register of that source). `cc` is `("preg", v)`, `("not", v)` or
    `("int", v)`. `regs` are the declared types of the registers of `a` and `b` (`v2:T` a
    component of a `.v2` register of `T`). `guard` is None, True, False, `"!true"` or
    `"!false"`."""
    return {"cmp": cmp, "st": st, "a": a, "b": b, "ftz": ftz, "op": op, "c": cc, "dst": dst,
            "dt": dt, "guard": guard, "regs": regs or (srcreg(st), srcreg(st)),
            "before": BEFORE if before is None else before}


def srcreg(st): return {"bf16": "b16", "f16x2": "b32", "bf16x2": "b32"}.get(st, st)


def dstreg(dt): return {"bf16": "b16", "f16x2": "b32", "bf16x2": "b32"}.get(dt, dt)


def dts(k):
    """The destination types of the case. `ptxas` takes no constant third source with a
    `.bf16` type, so a case with one leaves out `.bf16`."""
    if k["dst"] != "all":
        return [k["dt"]]
    const = k["op"] and k["c"][0] == "int"
    return [d for d in dtypes(k["st"], k["ftz"]) if not (const and brain(d))]


BEFORE = 0x5A5A5A5A


# What the instruction reads.

def subnormal(t, e):
    if brain(t):
        return (e >> 7) & 0xFF == 0 and e & 0x7F != 0
    return (e >> 10) & 0x1F == 0 and e & 0x3FF != 0


def half_value(t, e, ftz):
    if ftz and subnormal(t, e):
        return -0.0 if e >> 15 else 0.0
    if brain(t):
        return struct.unpack("<f", struct.pack("<I", e << 16))[0]
    return struct.unpack("<e", struct.pack("<H", e))[0]


def f32_value(v, ftz):
    if ftz and (v >> 23) & 0xFF == 0 and v & 0x7FFFFF:
        return -0.0 if v >> 31 else 0.0
    return struct.unpack("<f", struct.pack("<I", v))[0]


def operands(st, v, ftz):
    """The elements of a source as numbers: two for a packed type, element 0 in the low bits."""
    if st in HALF:
        es = [v & 0xFFFF, v >> 16] if packed(st) else [v]
        return [half_value(st, e, ftz) for e in es]
    if st == "f32":
        return [f32_value(v, ftz)]
    if st == "f64":
        return [struct.unpack("<d", struct.pack("<Q", v))[0]]
    if st[0] == "s":
        w = width(st)
        return [v - 2**w if v >> (w - 1) else v]
    return [v]


def compare(cmp, x, y):
    """The Floating Point Notes: an ordered comparison is false with a NaN, an unordered one
    true, `num` false and `nan` true; for integers the comparison of the numbers."""
    nan = isinstance(x, float) and (math.isnan(x) or math.isnan(y))
    base = {"eq": lambda: x == y, "ne": lambda: x != y, "lt": lambda: x < y, "le": lambda: x <= y,
            "gt": lambda: x > y, "ge": lambda: x >= y}
    if cmp in base:
        return False if nan else base[cmp]()
    if cmp in ("equ", "neu", "ltu", "leu", "gtu", "geu"):
        return True if nan else base[cmp[:2]]()
    return (not nan) if cmp == "num" else nan


def results(k):
    """`BoolOp(t[i], c)`, or `t[i]`, for each element."""
    ts = [compare(k["cmp"], x, y) for x, y in
          zip(operands(k["st"], k["a"][-1], k["ftz"]), operands(k["st"], k["b"][-1], k["ftz"]))]
    if k["op"]:
        kind, v = k["c"]
        cv = bool(v) if kind == "preg" else (not v) if kind == "not" else v != 0
        f = {"and": lambda x, y: x and y, "or": lambda x, y: x or y, "xor": lambda x, y: x != y}[k["op"]]
        ts = [f(t, cv) for t in ts]
    return ts


def true_bits(dt, packed_src):
    if dt in ("f16", "f16x2"):
        return 0x3C00
    if dt in ("bf16", "bf16x2"):
        return 0x3F80
    return 0xFFFF if packed_src or width(dt) == 16 else 0xFFFFFFFF


def word(k, dt):
    """What the section writes for destination type `dt`."""
    rs = results(k)
    tb = true_bits(dt, packed(k["st"]))
    return sum((tb if r else 0) << (16 * i) for i, r in enumerate(rs))


def holds_guard(k): return k["guard"] in (None, True, "!false")


def cut(dt, v): return v & (2**width(dt) - 1)


def spec(k):
    """The words after the case: one for each destination type (`all`), or the destination
    and, for a component, the other component."""
    if k["dst"] in ("a", "b"):
        before = k[k["dst"]][-1]
    else:
        before = k["before"]
    words = [word(k, dt) if holds_guard(k) else cut(dt, before) for dt in dts(k)]
    if k["dst"] in ("x", "y"):
        words.append(cut(k["dt"], OTHER_BEFORE))
    return tuple(words)


OTHER_BEFORE = 0xA5A5A5A5


def guard_agrees(dt, st):
    return dt not in ("f16", "bf16") and not (dt in ("u32", "s32") and width(st) == 16)


def kept(k, dt, v):
    """D27: what the destination holds after a case under a guard that does not hold
    (observed 2026-12-11, RTX 5090, CUDA 13.2), or None where it is not a function of what
    the register held. As with `set` of 9.7.7.1 (D27) the assembler writes the result under
    the guard and converts the destination after it without the guard: with `.u32` and
    `.s32` and a 16-bit source type to the sign extension of its low 16 bits; with `.f16`
    and `.bf16` to a floating-point number made from the 32-bit machine register the 16-bit
    register is kept in, whose upper half the program does not set (`0x5a5a` becomes
    `0x75a6`, 23130 in `.f16`, but `0x0000` with other bits above it becomes `0x7c00` or
    `0x4eb2`). The other forms keep `v`."""
    v = cut(dt, v)
    if guard_agrees(dt, k["st"]):
        return v
    if dt in ("u32", "s32"):
        return (v & 0xFFFF) | (0xFFFF0000 if v & 0x8000 else 0)
    return None


def deviation(k):
    """The words the device gives by the rule of D27 (None for a word the rule does not
    fix), where the rule differs from the spec."""
    if holds_guard(k) or k["dst"] not in ("all", "reg"):
        return None
    words = tuple(kept(k, dt, k["before"]) for dt in dts(k))
    return (words, "D27") if words != spec(k) else None


def agrees(got, words):
    return len(got) == len(words) and all(w is None or g == w for g, w in zip(got, words))


def refused(k, dt):
    """Whether the decoder refuses the case with the destination type `dt`: a guard with a
    form of D27 (whether it holds or not), a component under a guard (D1), a double-precision
    constant as a source of `.bf16.f32` (D40), a constant third source of D4."""
    if k["guard"] is not None and (not guard_agrees(dt, k["st"]) or k["dst"] in ("x", "y")):
        return True
    double = any(o[0] == "const" and not o[1].lower().startswith("0f") for o in (k["a"], k["b"]))
    if dt == "bf16" and k["st"] == "f32" and double:
        return True
    if k["op"] and k["c"][0] == "int":
        v = k["c"][1] % 2**64
        if v != 0 and v % 2**32 == 0:
            return True
    return False


def text_c(v): return f"{v:#x}" if v >= 0 else f"-{-v:#x}"


def mods(k, dt):
    return k["cmp"] + (f".{k['op']}" if k["op"] else "") + (".ftz" if k["ftz"] else "") + f".{dt}.{k['st']}"


def name(k):
    def src(o): return f"{o[-1]:#x}" if o[0] == "reg" else o[1]
    s = f"set.{mods(k, k['dt'] or '*')} {src(k['a'])} {src(k['b'])}"
    if k["op"]:
        kind, v = k["c"]
        s += " c " + {"preg": f"reg {v}", "not": f"!reg {v}"}.get(kind, f"const {text_c(v)}")
    if k["dst"] != "all":
        s += (f" to {k['dst']}" if k["dst"] in ("a", "b") else
              {"reg": " to .", "x": " to v.x of .", "y": " to v.y of ."}[k["dst"]] + k["regs"][2])
    if k["before"] != BEFORE:
        s += f" before {k['before']:#x}"
    s += {None: "", True: " under a true guard", False: " under a false guard",
          "!true": " under a negated true guard", "!false": " under a negated false guard"}[k["guard"]]
    base = (srcreg(k["st"]), srcreg(k["st"]))
    if tuple(k["regs"][:2]) != base:
        s += " with sources " + ", ".join("." + x for x in k["regs"][:2])
    return s


# The cases.

F16 = [0x0000, 0x8000, 0x3C00, 0xBC00, 0x4000, 0x0001, 0x03FF, 0x8001, 0x83FF, 0x0400, 0x8400,
       0x7BFF, 0xFBFF, 0x7C00, 0xFC00, 0x7E00, 0x7C01, 0xFE00, 0xFC01]
BF16 = [0x0000, 0x8000, 0x3F80, 0xBF80, 0x4000, 0x0001, 0x007F, 0x8001, 0x807F, 0x0080, 0x8080,
        0x7F7F, 0xFF7F, 0x7F80, 0xFF80, 0x7FC0, 0x7F81, 0xFFC0, 0xFF81]
F32 = [0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x00000001, 0x7F7FFFFF, 0xFF800000,
       0x7FC00000, 0x7F800001]
F64 = [0x0, 0x8000000000000000, 0x3FF0000000000000, 0xBFF0000000000000, 0x1, 0x7FEFFFFFFFFFFFFF,
       0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001]


def edges(st):
    if st in HALF:
        return BF16 if brain(st) else F16
    if st == "f32":
        return F32
    if st == "f64":
        return F64
    n = width(st)
    return [0, 1, 2, 2**(n - 1) - 1, 2**(n - 1), 2**(n - 1) + 1, 2**n - 2, 2**n - 1]


def pairs(st): return [(x, y) for x in edges(st) for y in edges(st)]


def pack(x0, x1): return x0 | (x1 << 16)


def ftzs(st): return [False, True] if st in ("f16", "f16x2", "f32") else [False]


CASES = []
for st in HALF + OTHER:
    for cmp in cmps(st):
        for ftz in ftzs(st):
            ps = pairs(st)
            for i, (x, y) in enumerate(ps):
                if packed(st):
                    x1, y1 = ps[(7 * i + 3) % len(ps)]
                    CASES.append(case(cmp, st, reg(pack(x, x1)), reg(pack(y, y1)), ftz=ftz))
                else:
                    CASES.append(case(cmp, st, reg(x), reg(y), ftz=ftz))

ONE = {"f16": 0x3C00, "bf16": 0x3F80, "f32": 0x3F800000, "f64": 0x3FF0000000000000}
TWO = {"f16": 0x4000, "bf16": 0x4000, "f32": 0x40000000, "f64": 0x4000000000000000}


def scalar(t): return t[:-2] if packed(t) else t


def bool_sources(st):
    """Comparisons that hold and that do not, with each source type."""
    if packed(st):
        one, two = ONE[scalar(st)], TWO[scalar(st)]
        return [("lt", pack(one, two), pack(two, one)), ("gt", pack(1, 0x8000), pack(0, 1))]
    if st in ONE:
        return [("lt", ONE[st], TWO[st]), ("lt", TWO[st], ONE[st])]
    return [("lt", 1, 2), ("lt", 2, 1)] if st[0] != "b" else [("eq", 1, 1), ("eq", 1, 2)]


# The Boolean operators with `.ftz`: a subnormal operand that `.ftz` makes zero, so that the
# comparison is false with it and true without (in element 0 of `.f16x2`; element 1 compares
# normal numbers).
FTZ_SOURCES = {"f16": ("gt", 0x0001, 0x0000), "f16x2": ("gt", pack(0x0001, 0x0400), 0),
               "f32": ("gt", 0x00000001, 0x00000000)}
for op in ("and", "or", "xor"):
    for st, (cmp, a, b) in FTZ_SOURCES.items():
        for ftz in (False, True):
            for cc in (("preg", 0), ("preg", 1), ("not", 0), ("not", 1)):
                CASES.append(case(cmp, st, reg(a), reg(b), ftz=ftz, op=op, cc=cc))

PRED = [0, 1, 2, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x100000001, 0x200000000,
        0x8000000000000000, -1, -0x100000000, 0xFFFFFFFF00000000]
for op in ("and", "or", "xor"):
    for st in HALF + OTHER:
        for (cmp, a, b) in bool_sources(st):
            for cc in (("preg", 0), ("preg", 1), ("not", 0), ("not", 1)):
                CASES.append(case(cmp, st, reg(a), reg(b), op=op, cc=cc))
    # Constants as `c`, where they decide the result: with `.and` where the comparison
    # holds, with `.or` where it does not. Not with a `.bf16` type, where `ptxas` takes none.
    for st in ("f16", "f16x2", "f32", "u32"):
        cmp, a, b = bool_sources(st)[0 if op != "or" else 1]
        for v in PRED:
            CASES.append(case(cmp, st, reg(a), reg(b), op=op, cc=("int", v)))

# Every destination type with every source type under guards, over values before.
BEFORES = [0x5A5A5A5A, 0x00008000, 0x80000000, 0x3F800000, 0x0000FFFF, 0xFFFFFFFF, 0x00007BFF]
for st in HALF + OTHER:
    cmp, a, b = bool_sources(st)[0]
    for g in (True, False, "!true", "!false"):
        for v in BEFORES:
            CASES.append(case(cmp, st, reg(a), reg(b), guard=g, before=v))
            CASES.append(case(cmp, st, reg(a), reg(b), op="xor", cc=("preg", 1), guard=g, before=v))

# Registers of each type the destination type takes, components as destination.
DREGS = {"f16": ["f16", "b16"], "bf16": ["b16"], "u16": ["u16", "s16", "b16"], "s16": ["s16", "u16", "b16"],
         "u32": ["u32", "s32", "b32"], "s32": ["s32", "u32", "b32"], "f16x2": ["b32", "f16x2"],
         "bf16x2": ["b32"]}
for st in HALF + ["f32", "u16", "s64"]:
    cmp, a, b = bool_sources(st)[0]
    for dt in dtypes(st):
        for rt in DREGS[dt]:
            CASES.append(case(cmp, st, reg(a), reg(b), dst="reg", dt=dt, regs=(srcreg(st), srcreg(st), rt)))
            CASES.append(case("ge", st, reg(a), reg(b), dst="reg", dt=dt, regs=(srcreg(st), srcreg(st), rt)))
        for comp in ("x", "y"):
            CASES.append(case(cmp, st, reg(a), reg(b), dst=comp, dt=dt, regs=(srcreg(st), srcreg(st), DREGS[dt][0])))
# Registers of each type the source type takes, components as sources.
SREGS = {"f16": [("b16", "b16"), ("f16", "b16"), ("v2:f16", "v2:f16"), ("v2:b16", "f16")],
         "bf16": [("v2:b16", "v2:b16")], "f16x2": [("f16x2", "f16x2"), ("v2:b32", "v2:f16x2")],
         "bf16x2": [("v2:b32", "v2:b32")], "u32": [("s32", "b32")], "f32": [("b32", "v2:f32")]}
for st, rss in SREGS.items():
    for rs in rss:
        for (cmp, a, b) in bool_sources(st):
            CASES.append(case(cmp, st, reg(a), reg(b), regs=rs))
# Every register type a source type that is not half precision takes (5.2.1): the bit-size
# type of its size takes every type of the size, an integer type the integer and bit-size
# ones, a floating-point type itself and the bit-size one.
OREGS = {"b16": ["b16", "u16", "s16", "f16"], "b32": ["b32", "u32", "s32", "f32", "f16x2"],
         "b64": ["b64", "u64", "s64", "f64"], "u16": ["u16", "s16", "b16"], "s16": ["s16", "u16", "b16"],
         "u32": ["u32", "s32", "b32"], "s32": ["s32", "u32", "b32"], "u64": ["u64", "s64", "b64"],
         "s64": ["s64", "u64", "b64"], "f32": ["f32", "b32"], "f64": ["f64", "b64"]}
for st, rts in OREGS.items():
    for rt in rts[1:]:      # the first, the type itself, is that of the grid
        for (cmp, a, b) in bool_sources(st):
            CASES.append(case(cmp, st, reg(a), reg(b), regs=(rt, rt)))
# One register as both sources; the register of a source as destination.
for st in HALF:
    for cmp in ("eq", "ne", "num", "nan"):
        for x in edges(st)[::3]:
            v = pack(x, edges(st)[-1 - edges(st).index(x)]) if packed(st) else x
            CASES.append(case(cmp, st, reg(v), reg(v), regs=("same", "same")))
for (st, dt) in (("f16", "f16"), ("bf16", "bf16"), ("f16x2", "f16x2"), ("bf16x2", "u32"), ("f16x2", "s32")):
    cmp, a, b = bool_sources(st)[0]
    for which in ("a", "b"):
        CASES.append(case(cmp, st, reg(a), reg(b), dst=which, dt=dt))
# Constants as sources of the types that are not half precision.
for (st, a, b) in (("f32", ("const", "0f3F800000", 0x3F800000), reg(0x40000000)),
                   ("f32", reg(0x40000000), ("const", "0d3FF0000000000000", 0x3F800000)),
                   ("f32", ("const", "1.5", 0x3FC00000), ("const", "0f40000000", 0x40000000)),
                   ("f64", ("const", "0d3FF0000000000000", ONE["f64"]), reg(TWO["f64"])),
                   ("u32", ("const", "5", 5), reg(7)), ("s16", reg(0xFFFF), ("const", "-1", 0xFFFF)),
                   ("b64", ("const", "0x100000000", 0x100000000), ("const", "0x100000000", 0x100000000)),
                   # Double-precision constants whose low 32 bits are not the single they stand
                   # for: with `.bf16` the device compares those bits (D40).
                   ("f32", ("const", "0d3FF8000000000000", 0x3FC00000), reg(0x3FC00000)),
                   ("f32", reg(0x3FC00000), ("const", "1.5", 0x3FC00000)),
                   ("f32", ("const", "0dE512CFE5163CA2F4", 0xFF800000), reg(0xBF800000)),
                   ("f32", ("const", "0d3FF8000000000000", 0x3FC00000), ("const", "0f3FC00000", 0x3FC00000)),
                   ("f32", ("const", "1.5", 0x3FC00000), ("const", "2.5", 0x40200000)),
                   ("f32", ("const", "0f3FC00000", 0x3FC00000), ("const", "1.5", 0x3FC00000)),
                   ("f64", ("const", "0d3FF8000000000000", 0x3FF8000000000000), reg(0x3FF8000000000000))):
    for cmp in ("eq", "lt") if st[0] != "b" else ("eq", "ne"):
        CASES.append(case(cmp, st, a, b))
# The same with a Boolean operator (D40).
for op in ("and", "xor"):
    CASES.append(case("eq", "f32", ("const", "0d3FF8000000000000", 0x3FC00000), reg(0x3FC00000), op=op, cc=("preg", 1)))
    CASES.append(case("eq", "f32", reg(0x3FC00000), ("const", "1.5", 0x3FC00000), op=op, cc=("preg", 1)))

# The examples of the section.
CASES += [case("lt", "f16", reg(0x3C00), reg(0x4000), op="and", cc=("preg", 1), dst="reg", dt="f16",
               regs=("f16", "f16", "f16")),
          case("eq", "f16x2", reg(0x3C004000), reg(0x3C003C00), dst="reg", dt="f16x2", regs=("b32", "b32", "b32")),
          case("eq", "f16x2", reg(0x3C004000), reg(0x3C003C00), dst="reg", dt="u32", regs=("b32", "b32", "u32")),
          case("lt", "f16", reg(0x3C00), reg(0x4000), op="and", cc=("preg", 1), dst="reg", dt="u16",
               regs=("f16", "f16", "u16")),
          case("ltu", "f16", reg(0x7E00), reg(0x4000), op="or", cc=("preg", 0), dst="reg", dt="bf16",
               regs=("f16", "f16", "b16")),
          case("equ", "bf16x2", reg(0x3F807FC0), reg(0x3F804000), dst="reg", dt="bf16x2", regs=("b32", "b32", "b32")),
          case("geu", "bf16x2", reg(0x40003F80), reg(0x3F804000), dst="reg", dt="s32", regs=("b32", "b32", "s32")),
          case("num", "bf16", reg(0x3F80), reg(0x4000), op="xor", cc=("preg", 1), dst="reg", dt="s32",
               regs=("b16", "b16", "s32"))]

# name -> (words the device gives, the entry of docs/deviations.md): D4, a constant third
# source that is not zero and whose low 32 bits are zero, read as false. Filled from
# `--record`. The integer and floating-point source types are those of `set` (9.7.7.1),
# whose third source D4 holds for too.
DEVIATES = {
    'set.lt.and.*.f16 0x3c00 0x4000 c const 0x100000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16 0x3c00 0x4000 c const 0x200000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16 0x3c00 0x4000 c const 0x8000000000000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16 0x3c00 0x4000 c const -0x100000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16 0x3c00 0x4000 c const 0xffffffff00000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16x2 0x40003c00 0x3c004000 c const 0x100000000': ((0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16x2 0x40003c00 0x3c004000 c const 0x200000000': ((0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16x2 0x40003c00 0x3c004000 c const 0x8000000000000000': ((0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16x2 0x40003c00 0x3c004000 c const -0x100000000': ((0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f16x2 0x40003c00 0x3c004000 c const 0xffffffff00000000': ((0x0, 0x0, 0x0,), "D4"),
    'set.lt.and.*.f32 0x3f800000 0x40000000 c const 0x100000000': ((0x0,), "D4"),
    'set.lt.and.*.f32 0x3f800000 0x40000000 c const 0x200000000': ((0x0,), "D4"),
    'set.lt.and.*.f32 0x3f800000 0x40000000 c const 0x8000000000000000': ((0x0,), "D4"),
    'set.lt.and.*.f32 0x3f800000 0x40000000 c const -0x100000000': ((0x0,), "D4"),
    'set.lt.and.*.f32 0x3f800000 0x40000000 c const 0xffffffff00000000': ((0x0,), "D4"),
    'set.lt.and.*.u32 0x1 0x2 c const 0x100000000': ((0x0,), "D4"),
    'set.lt.and.*.u32 0x1 0x2 c const 0x200000000': ((0x0,), "D4"),
    'set.lt.and.*.u32 0x1 0x2 c const 0x8000000000000000': ((0x0,), "D4"),
    'set.lt.and.*.u32 0x1 0x2 c const -0x100000000': ((0x0,), "D4"),
    'set.lt.and.*.u32 0x1 0x2 c const 0xffffffff00000000': ((0x0,), "D4"),
    'set.lt.or.*.f16 0x4000 0x3c00 c const 0x100000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.or.*.f16 0x4000 0x3c00 c const 0x200000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.or.*.f16 0x4000 0x3c00 c const 0x8000000000000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.or.*.f16 0x4000 0x3c00 c const -0x100000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.lt.or.*.f16 0x4000 0x3c00 c const 0xffffffff00000000': ((0x0, 0x0, 0x0, 0x0, 0x0,), "D4"),
    'set.gt.or.*.f16x2 0x80000001 0x10000 c const 0x100000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.gt.or.*.f16x2 0x80000001 0x10000 c const 0x200000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.gt.or.*.f16x2 0x80000001 0x10000 c const 0x8000000000000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.gt.or.*.f16x2 0x80000001 0x10000 c const -0x100000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.gt.or.*.f16x2 0x80000001 0x10000 c const 0xffffffff00000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.lt.or.*.f32 0x40000000 0x3f800000 c const 0x100000000': ((0x0,), "D4"),
    'set.lt.or.*.f32 0x40000000 0x3f800000 c const 0x200000000': ((0x0,), "D4"),
    'set.lt.or.*.f32 0x40000000 0x3f800000 c const 0x8000000000000000': ((0x0,), "D4"),
    'set.lt.or.*.f32 0x40000000 0x3f800000 c const -0x100000000': ((0x0,), "D4"),
    'set.lt.or.*.f32 0x40000000 0x3f800000 c const 0xffffffff00000000': ((0x0,), "D4"),
    'set.lt.or.*.u32 0x2 0x1 c const 0x100000000': ((0x0,), "D4"),
    'set.lt.or.*.u32 0x2 0x1 c const 0x200000000': ((0x0,), "D4"),
    'set.lt.or.*.u32 0x2 0x1 c const 0x8000000000000000': ((0x0,), "D4"),
    'set.lt.or.*.u32 0x2 0x1 c const -0x100000000': ((0x0,), "D4"),
    'set.lt.or.*.u32 0x2 0x1 c const 0xffffffff00000000': ((0x0,), "D4"),
    'set.lt.xor.*.f16 0x3c00 0x4000 c const 0x100000000': ((0x3c00, 0xffff, 0xffff, 0xffffffff, 0xffffffff,), "D4"),
    'set.lt.xor.*.f16 0x3c00 0x4000 c const 0x200000000': ((0x3c00, 0xffff, 0xffff, 0xffffffff, 0xffffffff,), "D4"),
    'set.lt.xor.*.f16 0x3c00 0x4000 c const 0x8000000000000000': ((0x3c00, 0xffff, 0xffff, 0xffffffff, 0xffffffff,), "D4"),
    'set.lt.xor.*.f16 0x3c00 0x4000 c const -0x100000000': ((0x3c00, 0xffff, 0xffff, 0xffffffff, 0xffffffff,), "D4"),
    'set.lt.xor.*.f16 0x3c00 0x4000 c const 0xffffffff00000000': ((0x3c00, 0xffff, 0xffff, 0xffffffff, 0xffffffff,), "D4"),
    'set.lt.xor.*.f16x2 0x40003c00 0x3c004000 c const 0x100000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.lt.xor.*.f16x2 0x40003c00 0x3c004000 c const 0x200000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.lt.xor.*.f16x2 0x40003c00 0x3c004000 c const 0x8000000000000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.lt.xor.*.f16x2 0x40003c00 0x3c004000 c const -0x100000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.lt.xor.*.f16x2 0x40003c00 0x3c004000 c const 0xffffffff00000000': ((0x3c00, 0xffff, 0xffff,), "D4"),
    'set.lt.xor.*.f32 0x3f800000 0x40000000 c const 0x100000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.f32 0x3f800000 0x40000000 c const 0x200000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.f32 0x3f800000 0x40000000 c const 0x8000000000000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.f32 0x3f800000 0x40000000 c const -0x100000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.f32 0x3f800000 0x40000000 c const 0xffffffff00000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.u32 0x1 0x2 c const 0x100000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.u32 0x1 0x2 c const 0x200000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.u32 0x1 0x2 c const 0x8000000000000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.u32 0x1 0x2 c const -0x100000000': ((0x3c00,), "D4"),
    'set.lt.xor.*.u32 0x1 0x2 c const 0xffffffff00000000': ((0x3c00,), "D4"),
    # D40: `.bf16` with `.f32` sources and a double-precision constant (`0d` or decimal) as a
    # source compares the low 32 bits of the double (the second word; the first, `.f16`, is
    # right), as `a` and as `b`, beside a register or another constant, with and without a
    # Boolean operator. `0f` constants and `.f64` sources are right (the cases beside these).
    'set.eq.*.f32 0d3FF8000000000000 0x3fc00000': ((0x3c00, 0x0,), "D40"),
    'set.lt.*.f32 0d3FF8000000000000 0x3fc00000': ((0x0, 0x3f80,), "D40"),
    'set.eq.*.f32 0x3fc00000 1.5': ((0x3c00, 0x0,), "D40"),
    'set.lt.*.f32 0dE512CFE5163CA2F4 0xbf800000': ((0x3c00, 0x0,), "D40"),
    'set.eq.*.f32 0d3FF8000000000000 0f3FC00000': ((0x3c00, 0x0,), "D40"),
    'set.lt.*.f32 0d3FF8000000000000 0f3FC00000': ((0x0, 0x3f80,), "D40"),
    'set.eq.*.f32 1.5 2.5': ((0x0, 0x3f80,), "D40"),
    'set.lt.*.f32 1.5 2.5': ((0x3c00, 0x0,), "D40"),
    'set.eq.*.f32 0f3FC00000 1.5': ((0x3c00, 0x0,), "D40"),
    'set.eq.and.*.f32 0d3FF8000000000000 0x3fc00000 c reg 1': ((0x3c00, 0x0,), "D40"),
    'set.eq.and.*.f32 0x3fc00000 1.5 c reg 1': ((0x3c00, 0x0,), "D40"),
    'set.eq.xor.*.f32 0d3FF8000000000000 0x3fc00000 c reg 1': ((0x0, 0x3f80,), "D40"),
    'set.eq.xor.*.f32 0x3fc00000 1.5 c reg 1': ((0x0, 0x3f80,), "D40"),
}


def regdecl(x):
    if ":" in x:
        v, t = x.split(":")
        return t, v
    return x, None


def kernel(cases):
    """The module for the cases, the values loaded (8 bytes each), and where the results
    begin. A result has `SLOTS` words of 8 bytes."""
    scal, vecs = set(), set()
    for k in cases:
        for x in list(k["regs"][:2]) + ([k["regs"][2]] if len(k["regs"]) > 2 else []):
            if x == "same":
                x = srcreg(k["st"])
            t, v = regdecl(x)
            (vecs.add((t, "v2")) if v else scal.add(t))
            if k["dst"] in ("x", "y"):
                vecs.add((k["regs"][2], "v2"))
        for dt in dts(k):
            scal.add(dstreg(dt))
    scal.discard("same")
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %w; .reg .pred %c, %gt, %gf;",
             " .reg .b16 %t16; .reg .b32 %t32; .reg .b64 %t64;"]
    for t in sorted(scal):
        lines.append(f" .reg .{t} %a_{t}, %b_{t}, %d_{t};")
    for t, v in sorted(vecs):
        lines.append(f" .reg .{v} .{t} %{v}a_{t}, %{v}b_{t}, %{v}d_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %gt, %one, 1;", " setp.eq.u32 %gf, %one, 0;"]
    body = []

    def store(reg, w, i, slot):
        body.append(f" st.global.b{w} [%buf+OUT+{8 * SLOTS * i + 8 * slot}], {reg};")

    for i, k in enumerate(cases):
        st = k["st"]
        w = width(st)
        ops = []
        for which, o, rt in (("a", k["a"], k["regs"][0]), ("b", k["b"], k["regs"][1])):
            if o[0] == "const":
                ops.append(o[1])
                continue
            if rt == "same" and which == "b":
                ops.append(ops[0])
                continue
            t, v = regdecl(srcreg(st) if rt == "same" else rt)
            body.append(f" ld.global.b{w} %t{w}, [%buf+{8 * len(mem)}];")
            mem.append(o[1])
            r = f"%{which}_{t}" if v is None else f"%{v}{which}_{t}.{'x' if which == 'a' else 'y'}"
            body.append(f" mov.b{w} {r}, %t{w};")
            ops.append(r)
        if k["op"]:
            kind, v = k["c"]
            if kind in ("preg", "not"):
                body.append(f" ld.global.u32 %w, [%buf+{8 * len(mem)}]; setp.ne.u32 %c, %w, 0;")
                mem.append(v)
                ops.append("%c" if kind == "preg" else "!%c")
            else:
                ops.append(text_c(v))
        guard = {None: "", True: "@%gt ", False: "@%gf ", "!true": "@!%gt ", "!false": "@!%gf "}[k["guard"]]
        src = ", ".join(ops)
        if k["dst"] == "all":
            for slot, dt in enumerate(dts(k)):
                r, dw = f"%d_{dstreg(dt)}", width(dt)
                body.append(f" mov.b{dw} {r}, {cut(dt, k['before']):#x};")
                body.append(f" {guard}set.{mods(k, dt)} {r}, {src};")
                store(r, dw, i, slot)
        elif k["dst"] == "reg":
            dt, rt = k["dt"], k["regs"][2]
            r, dw = f"%d_{rt}", width(dt)
            body.append(f" mov.b{dw} {r}, {cut(dt, k['before']):#x};")
            body.append(f" {guard}set.{mods(k, dt)} {r}, {src};")
            store(r, dw, i, 0)
        elif k["dst"] in ("x", "y"):
            dt, rt = k["dt"], k["regs"][2]
            dw = width(dt)
            other = "y" if k["dst"] == "x" else "x"
            body.append(f" mov.b{dw} %v2d_{rt}.{k['dst']}, {cut(dt, k['before']):#x}; "
                        f"mov.b{dw} %v2d_{rt}.{other}, {cut(dt, OTHER_BEFORE):#x};")
            body.append(f" {guard}set.{mods(k, k['dt'])} %v2d_{rt}.{k['dst']}, {src};")
            store(f"%v2d_{rt}.{k['dst']}", dw, i, 0)
            store(f"%v2d_{rt}.{other}", dw, i, 1)
        else:
            r = ops[0 if k["dst"] == "a" else 1]
            body.append(f" {guard}set.{mods(k, k['dt'])} {r}, {src};")
            store(r, width(k["dt"]), i, 0)
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    src, image = os.path.join(TMP, "set-half.ptx"), os.path.join(TMP, "set-half.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 8 * SLOTS * len(cases)
    hexin = b"".join(struct.pack("<Q", v & (2**64 - 1)) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, k in enumerate(cases):
        ws = struct.unpack_from("<" + "Q" * SLOTS, data, out + 8 * SLOTS * i)
        n = len(spec(k))
        wid = [width(dt) for dt in dts(k)] + ([width(k["dt"])] if k["dst"] in ("x", "y") else [])
        got.append(tuple(ws[j] & (2**wid[j] - 1) for j in range(n)))
    return got


def observe(opt="-O0"):
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(CASES), 1000):
        got += run(CASES[i:i + 1000], runner, opt)
    return list(zip(CASES, got))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail, used, seen, changed = 0, set(), set(), set()
    fmt = lambda ws: "(" + ", ".join("any" if w is None else f"{w:#x}" for w in ws) + ")"
    for k, got in observe(opt):
        n = name(k)
        want = spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        if "--record" in sys.argv:
            mark = "" if got == want else "   <-- differs"
            print(f"    {n!r}: {fmt(got)};   the section gives {fmt(want)}{mark}")
            continue
        rule = deviation(k)
        if rule is not None:
            words, entry = rule
            if agrees(got, words):
                if any(w is None and g != x for g, w, x in zip(got, words, want)):
                    changed.add(n)
                print(f"ok    {n}   (the device gives {fmt(got)}, the section {fmt(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {fmt(got)}; {entry} says {fmt(words)}; the section gives {fmt(want)}")
                fail = 1
        elif n in DEVIATES:
            used.add(n)
            words, entry = DEVIATES[n]
            if got == words and got != want:
                print(f"ok    {n}   (the device gives {fmt(got)}, the section {fmt(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {fmt(got)}; recorded was {fmt(words)}; the section gives {fmt(want)}")
                fail = 1
        elif got == want:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {fmt(got)}; the section gives {fmt(want)}")
            fail = 1
    if "--record" not in sys.argv:
        for n in sorted(set(DEVIATES) - used):
            print(f"FAIL  {n}: listed as recorded, and not a case")
            fail = 1
        # The values of D27 that no rule fixes: the deviation must still show.
        if not changed:
            print("FAIL  no case with an .f16 or .bf16 destination under a false guard changed it (D27)")
            fail = 1
        else:
            print(f"ok    {len(changed)} cases with an .f16 or .bf16 destination under a false guard changed it (D27)")
    if not fail:
        print(f"ok    {len(CASES)} cases")
    return fail


if __name__ == "__main__":
    sys.exit(main())
