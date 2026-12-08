#!/usr/bin/env python3
"""`setp` on the device (PTX ISA 9.7.7.2).

    setp.CmpOp{.ftz}.type         p[|q], a, b;
    setp.CmpOp.BoolOp{.ftz}.type  p[|q], a, b, {!}c;

"Compares two values and combines the result with another predicate value by applying a
Boolean operator. This result is written to the first destination operand. A related value
computed using the complement of the compare result is written to the second destination
operand": `t = (a CmpOp b) ? 1 : 0; p = BoolOp(t, c); q = BoolOp(!t, c)`. This runs `setp`
on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is
of, and compares every result with what the section says. The reference is computed here,
from the text of the spec and not from the model: the Integer Notes and the Floating Point
Notes for the comparisons, "flushes subnormal inputs to sign-preserving zero" for `.ftz`.
What the device gives for the cases in which the instruction is executed and whose form the
model defines is written into `Tests/Instructions/SetpVectors.lean`
(`scripts/probes/setp-vectors.py`), where the model's results are checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

A predicate cannot be stored: each case gives its two predicate registers `%p` and `%q` a
value before the instruction (by `setp.ne.u32` from a word of memory) and reads both back
after it with `selp.u32` into memory. The value before is the complement of what the
section gives, so that a write shows, and so does a missing one; a register the instruction
does not write (`%q` with one destination, the bit bucket) must keep its value.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* every comparison with every type it goes with (`.ftz` and without for `.f32`), with every
  pair of the edge values of the type as `a` and `b` from registers: equal, less and
  greater, the smallest and largest of the type signed and unsigned, so that a signed and
  an unsigned comparison of the same bits differ; for `.f32` and `.f64` both zeros, one and
  minus one, the smallest and the largest subnormal number of either sign, the smallest
  normal number of either sign, the largest finite number of either sign, both
  infinities, and quiet and signalling NaNs of either sign;
* each Boolean operator with a comparison that holds and one that does not, and `c` a
  predicate register that is true or false, its complement (`!c`), a constant, and either
  destination itself; with one destination and with the pair;
* one destination, the pair, the bit bucket for the first and for the second, and the bit
  bucket alone; the register a destination does not name keeps its value;
* constants as `a` and `b` (integers within the type and beyond it, negative ones,
  `WARP_SZ`; `0f`, `0d` and decimal floating-point constants, among them NaNs, a double
  below the smallest single and one that is the smallest subnormal single) and as `c` (those of
  `scripts/probes/pred-const.ptx`);
* registers of the other types of the size as sources (a bit-size register for a typed
  comparison and the other way round, an unsigned register for a signed comparison), and
  components of a `.v2` register;
* a guard that holds and one that does not, also negated;
* the same register as both destinations (`p|p`), which the model does not define: the
  section does not say which of the two results the register holds. What the device does
  is recorded in `SAME` and must not change.

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it.

Not run here: a guard with the bit bucket as first destination, which crashes `ptxas`
(`docs/deviations.md`, A11; `scripts/probes/instructions.sh`).

  setp.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  setp.py --record   print what the device gives beside what the section says
  setp.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import math, os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

INTS = ["b16", "b32", "b64", "u16", "u32", "u64", "s16", "s32", "s64"]
FLOATS = ["f32", "f64"]
CMPS = {
    # The Integer Notes: "The signed and unsigned comparison operators are eq, ne, lt, le,
    # gt, ge. For unsigned values, the comparison operators lo, ls, hi, and hs ... may be
    # used instead of lt, le, gt, ge, respectively. The untyped, bit-size comparisons are
    # eq and ne." The Floating Point Notes: the ordered and the unordered comparisons, num
    # and nan.
    "b": ["eq", "ne"],
    "u": ["eq", "ne", "lt", "le", "gt", "ge", "lo", "ls", "hi", "hs"],
    "s": ["eq", "ne", "lt", "le", "gt", "ge"],
    "f": ["eq", "ne", "lt", "le", "gt", "ge", "equ", "neu", "ltu", "leu", "gtu", "geu", "num", "nan"],
}


def width(t): return int(t[1:])


def r(v): return ("reg", v)           # a register loaded with these bits
def c(v): return ("int", v)           # an integer constant, written in hexadecimal
def f32(bits): return ("f32", bits)   # `0f` and eight hex digits
def f64(bits): return ("f64", bits)   # `0d` and sixteen hex digits
def dec(text): return ("dec", text)   # a decimal floating-point constant
WARP = ("warp", 32)                   # the predefined constant `WARP_SZ`


def case(cmp, t, a, b, ftz=False, op=None, cc=None, dst="pq", guard=None, regs=None, wider=False):
    """One instruction: `setp.cmp{.op}{.ftz}.t dst, a, b{, cc}`.

    `dst` is `p` (one destination), `pq` (the pair `%p|%q`), `p_` (`%p|_`), `_q` (`_|%q`),
    `_` (the bit bucket alone) or `same` (`%p|%p`). `cc` is `("preg", v)`, a register that
    holds `v`; `("not", v)`, the complement of such a register; `("p", None)` or
    `("q", None)`, the destination `%p` or `%q` itself; or a constant. `guard` is None, True
    (a guard that holds), False (one that does not), `"!true"` (`@!` of a predicate that is
    false) or `"!false"` (`@!` of one that is true). `regs` are the types of the registers
    of `a` and `b`, `v2` for a component of a `.v2` register of the type. `wider` marks a
    form that `ptxas` takes and the spec does not have (`STRICTER`): there the reference is
    a reading of what `ptxas` does, stated where the case is made, and not the spec."""
    return {"cmp": cmp, "t": t, "a": a, "b": b, "ftz": ftz, "op": op, "c": cc, "dst": dst,
            "guard": guard, "regs": regs or (t, t), "wider": wider}


# What the instruction reads.

def to_single(x):
    """A double as a single, rounded to nearest (4.5.2: "converted to the appropriate
    floating-point size"); the bits. A NaN stays a NaN."""
    if math.isnan(x):
        return 0x7FC00000
    try:
        return struct.unpack("<I", struct.pack("<f", x))[0]
    except OverflowError:
        return 0x7F800000 if x > 0 else 0xFF800000


def bits(t, o):
    """A source as the instruction of type `t` reads it, by the spec: its bits."""
    kind, v = o
    n = width(t)
    if kind in ("reg", "int", "warp"):
        return v & (2**n - 1)       # 4.5.1: "converted to the appropriate size"
    if kind == "f32":
        # With `.f64` only in the cases marked `wider`: the 32 bits zero-extended.
        assert t == "f32" or t == "f64"
        return v
    x = struct.unpack("<d", struct.pack("<Q", v))[0] if kind == "f64" else float(v)
    if t == "f64":
        return struct.unpack("<Q", struct.pack("<d", x))[0]
    assert t == "f32"
    return to_single(x)


def subnormal(t, v):
    m = 23 if t == "f32" else 52
    e = (v >> m) & (0xFF if t == "f32" else 0x7FF)
    return e == 0 and v & (2**m - 1) != 0


def value(t, v, ftz):
    """The value the bits stand for; with `.ftz` a subnormal number is a zero of its sign."""
    if t[0] in "bu":
        return v
    if t[0] == "s":
        n = width(t)
        return v - 2**n if v >> (n - 1) else v
    if ftz and subnormal(t, v):
        return -0.0 if v >> (width(t) - 1) else 0.0
    if t == "f32":
        return struct.unpack("<f", struct.pack("<I", v))[0]
    return struct.unpack("<d", struct.pack("<Q", v))[0]


def compare(cmp, x, y):
    """The comparison, as the Notes say. With a NaN among the operands an ordered
    comparison is false ("If either operand is NaN, the result is False"), an unordered one
    true, `num` false and `nan` true. Python's comparisons of floats are IEEE 754's:
    `-0.0 == 0.0`, and every comparison with a NaN but `!=` is false."""
    nan = isinstance(x, float) and (math.isnan(x) or math.isnan(y))
    base = {"eq": lambda: x == y, "ne": lambda: x != y, "lt": lambda: x < y, "le": lambda: x <= y,
            "gt": lambda: x > y, "ge": lambda: x >= y}
    if cmp in ("lo", "ls", "hi", "hs"):
        return base[{"lo": "lt", "ls": "le", "hi": "gt", "hs": "ge"}[cmp]]()
    if cmp in base:
        return False if nan else base[cmp]()
    if cmp in ("equ", "neu", "ltu", "leu", "gtu", "geu"):
        return True if nan else base[cmp[:2]]()
    return (not nan) if cmp == "num" else nan


def c_value(k):
    """`c` as a predicate, by the spec: a register's value, its complement, or a constant,
    which is true if it is not zero (4.5.3). The destinations as `c` are read before the
    instruction writes them."""
    kind, v = k["c"]
    if kind == "preg":
        return bool(v)
    if kind == "not":
        return not v
    if kind in ("p", "q"):
        return bool(before(k)[0 if kind == "p" else 1])
    return v != 0


def result(k):
    """What the section gives for the first and the second destination."""
    t = k["t"]
    hold = compare(k["cmp"], value(t, bits(t, k["a"]), k["ftz"]), value(t, bits(t, k["b"]), k["ftz"]))
    if not k["op"]:
        return int(hold), int(not hold)
    f = {"and": lambda x, y: x and y, "or": lambda x, y: x or y, "xor": lambda x, y: x != y}[k["op"]]
    cv = c_value(k)
    return int(f(hold, cv)), int(f(not hold, cv))


def before(k):
    """What `%p` and `%q` hold before the instruction: the complement of what the section
    gives for each, so that a write shows. (Computed without `c` where `c` is one of them:
    then the value before is the one the comparison alone does not give.)"""
    t = k["t"]
    hold = compare(k["cmp"], value(t, bits(t, k["a"]), k["ftz"]), value(t, bits(t, k["b"]), k["ftz"]))
    if k["c"] and k["c"][0] in ("p", "q"):
        return int(not hold), int(hold)
    p, q = result(k)
    return 1 - p, 1 - q


def holds_guard(k):
    return k["guard"] in (None, True, "!false")


def spec(k):
    """What the section gives for `%p` and `%q` after the instruction (None where it does
    not say: both destinations the same register)."""
    if k["dst"] == "same":
        return None, None
    p0, q0 = before(k)
    if not holds_guard(k):
        return p0, q0
    p, q = result(k)
    writes = {"p": (True, False), "pq": (True, True), "p_": (True, False), "_q": (False, True),
              "_": (False, False)}[k["dst"]]
    return (p if writes[0] else p0), (q if writes[1] else q0)


def text(t, o):
    kind, v = o
    if kind == "int":
        return f"{v:#x}" if v >= 0 else f"-{-v:#x}"
    return {"warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}", "f64": lambda: f"0d{v:016X}",
            "dec": lambda: v}[kind]()


def name(k):
    t = k["t"]
    fmt = lambda o: f"{o[1]:#x}" if o[0] == "reg" else f"const {text(t, o)}"
    mods = k["cmp"] + (f".{k['op']}" if k["op"] else "") + (".ftz" if k["ftz"] else "") + f".{t}"
    s = f"setp.{mods} {fmt(k['a'])} {fmt(k['b'])}"
    if k["op"]:
        kind, v = k["c"]
        s += " c " + {"preg": lambda: f"reg {v}", "not": lambda: f"!reg {v}", "p": lambda: "p itself",
                      "q": lambda: "q itself"}.get(kind, lambda: f"const {text('u64', k['c'])}")()
    s += {"p": " to p", "pq": " to p|q", "p_": " to p|_", "_q": " to _|q", "_": " to _",
          "same": " to p|p"}[k["dst"]]
    s += {None: "", True: " under a true guard", False: " under a false guard",
          "!true": " under a negated true guard", "!false": " under a negated false guard"}[k["guard"]]
    if k["regs"] != (t, t):
        s += " with registers " + ", ".join("." + x for x in k["regs"])
    if k["wider"]:
        s += " (not PTX for the spec; ptxas takes it)"
    return s


# The cases.

def int_edges(t):
    n = width(t)
    return [0, 1, 2, 2**(n - 1) - 1, 2**(n - 1), 2**(n - 1) + 1, 2**n - 2, 2**n - 1]


F32 = [0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x40000000, 0x00000001, 0x007FFFFF,
       0x80000001, 0x807FFFFF, 0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000,
       0xFF800000, 0x7FC00000, 0x7F800001, 0xFFC00000, 0xFF800001]
F64 = [0x0000000000000000, 0x8000000000000000, 0x3FF0000000000000, 0xBFF0000000000000,
       0x4000000000000000, 0x0000000000000001, 0x000FFFFFFFFFFFFF, 0x8000000000000001,
       0x800FFFFFFFFFFFFF, 0x0010000000000000, 0x8010000000000000, 0x7FEFFFFFFFFFFFFF,
       0xFFEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000,
       0x7FF0000000000001, 0xFFF8000000000000, 0xFFF0000000000001]


def edges(t):
    return F32 if t == "f32" else F64 if t == "f64" else int_edges(t)


CASES = []
# Every comparison with every type, every pair of edges.
for t in INTS + FLOATS:
    for cmp in CMPS[t[0]]:
        for ftz in ([False, True] if t == "f32" else [False]):
            for x in edges(t):
                for y in edges(t):
                    CASES.append(case(cmp, t, r(x), r(y), ftz=ftz))

# The Boolean operators: comparisons that hold and that do not, with each kind of `c`.
BOOL = [("lt", "u32", r(1), r(2), False), ("lt", "u32", r(2), r(1), False),
        ("equ", "f32", r(0x7FC00000), r(0x3F800000), False),
        ("gt", "f32", r(0x00000001), r(0x00000000), True),
        ("ge", "s64", r(2**64 - 1), r(0), False), ("hi", "u16", r(0x8000), r(0x7FFF), False),
        ("nan", "f64", r(0x3FF0000000000000), r(0x7FF0000000000001), False),
        ("ne", "b32", r(5), r(5), False)]
for op in ("and", "or", "xor"):
    for (cmp, t, a, b, ftz) in BOOL:
        for cc in (("preg", 0), ("preg", 1), ("not", 0), ("not", 1)):
            for dst in ("p", "pq"):
                CASES.append(case(cmp, t, a, b, ftz=ftz, op=op, cc=cc, dst=dst))
        for cc in (("p", None), ("q", None)):
            CASES.append(case(cmp, t, a, b, ftz=ftz, op=op, cc=cc, dst="pq"))
        for dst in ("p_", "_q", "_"):
            CASES.append(case(cmp, t, a, b, ftz=ftz, op=op, cc=("preg", 1), dst=dst))
    # Constants as `c`: those of `scripts/probes/pred-const.ptx`, where they decide `p`:
    # with `.and` where the comparison holds, with `.or` where it does not.
    PRED = [0, 1, 2, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x100000001, 0x200000000,
            0x8000000000000000, -1, -0x100000000, 0xFFFFFFFF00000000]
    for v in PRED:
        a, b = (r(1), r(2)) if op != "or" else (r(2), r(1))
        CASES.append(case("lt", "u32", a, b, op=op, cc=c(v), dst="pq"))

# The destinations, under guards.
for (cmp, t, a, b) in [("lt", "u32", r(1), r(2)), ("lt", "u32", r(2), r(1)),
                       ("ltu", "f32", r(0x7F800001), r(0x3F800000))]:
    for dst in ("p", "p_", "_q", "_"):     # the pair is among the edges above
        CASES.append(case(cmp, t, a, b, dst=dst))
    for g in (True, False, "!true", "!false"):
        for dst in ("p", "pq", "p_"):
            CASES.append(case(cmp, t, a, b, dst=dst, guard=g))
        CASES.append(case(cmp, t, a, b, op="xor", cc=("preg", 1), dst="pq", guard=g))

# Constants as `a` and `b`.
INT_CONSTS = {"u16": [0, 1, 0xFFFF, 70000, -1, WARP], "s16": [0, -1, 0x7FFF, -0x8000, 70000],
              "b16": [0xFFFF, 0x1FFFF], "u32": [0, 5, 0xFFFFFFFF, 0x100000005, -1, WARP],
              "s32": [-5, 0x7FFFFFFF, -0x80000000, 0x80000000], "b32": [0xDEADBEEF, -1],
              "u64": [0, 0xFFFFFFFFFFFFFFFF, -1, 0x100000000], "s64": [-1, 0x8000000000000000, 5],
              "b64": [0x123456789ABCDEF0]}
for t, vs in INT_CONSTS.items():
    cmps = CMPS[t[0]]
    for i, v in enumerate(vs):
        o = WARP if v is WARP else c(v)
        mid = r(2**(width(t) - 1))
        cmp = cmps[i % len(cmps)]
        CASES += [case(cmp, t, o, mid), case(cmps[(i + 1) % len(cmps)], t, mid, o),
                  case("eq", t, o, o), case(cmps[(i + 2) % len(cmps)], t, o, c(1))]
FLOAT_CONSTS = {"f32": [f32(0x3F800000), f32(0x7FC00000), f32(0x7F800001), f32(0x00000001),
                        f32(0x80000000), f64(0x3FF8000000000000), f64(0x7FF8000000000000),
                        f64(0x7FF4000000000000), f64(0x0000000000000001), f64(0x36A0000000000000),
                        f64(0x7FF0000000000000),
                        dec("1.5"), dec("-0.0"), dec("3.4e38")],
                "f64": [f64(0x3FF8000000000000), f64(0x7FF8000000000000), f64(0x7FF0000000000001),
                        f64(0x0000000000000001), f64(0x8000000000000000), f64(0xFFF0000000000000),
                        dec("1.5")]}
for t, vs in FLOAT_CONSTS.items():
    cmps = CMPS["f"]
    for i, o in enumerate(vs):
        for ftz in ([False, True] if t == "f32" else [False]):
            CASES += [case(cmps[i % 14], t, o, r(bits(t, f64(0x3FF8000000000000))), ftz=ftz),
                      case(cmps[(i + 5) % 14], t, r(0), o, ftz=ftz),
                      case("equ", t, o, o, ftz=ftz), case("num", t, o, o, ftz=ftz)]

# Registers of the other types of the size, and components of a `.v2` register.
OTHER = [("u32", ("b32", "b32")), ("u32", ("s32", "u32")), ("s32", ("u32", "u32")),
         ("s32", ("b32", "s32")), ("f32", ("b32", "b32")), ("b32", ("f32", "u32")),
         ("b32", ("s32", "f32")), ("f64", ("b64", "f64")), ("b64", ("f64", "s64")),
         ("u64", ("s64", "b64")), ("s16", ("u16", "b16")), ("b16", ("s16", "u16")),
         ("u32", ("v2", "v2")), ("s64", ("v2", "v2")), ("f32", ("v2", "v2")), ("f64", ("v2", "v2")),
         ("u16", ("v2", "b16"))]
for t, regs in OTHER:
    es = edges(t)
    for cmp in CMPS[t[0]]:
        for (x, y) in [(es[3], es[4]), (es[4], es[3]), (es[1], es[1])]:
            CASES.append(case(cmp, t, r(x), r(y), regs=regs))

# The same register as both destinations: not defined, recorded.
for (cmp, t, a, b) in [("lt", "u32", r(1), r(2)), ("lt", "u32", r(2), r(1)),
                       ("nan", "f32", r(0x7FC00000), r(0))]:
    CASES.append(case(cmp, t, a, b, dst="same"))
    CASES.append(case(cmp, t, a, b, op="and", cc=("preg", 1), dst="same"))
    CASES.append(case(cmp, t, a, b, op="or", cc=("preg", 0), dst="same"))
# Where the first result differs from the bare comparison, and from the second: with `.xor`
# and `c` true, `p = !t` and `q = t`. And where the two results are equal (`.or` with `c`
# true): the form is refused also then.
CASES += [case("lt", "u32", r(1), r(2), op="xor", cc=("preg", 1), dst="same"),
          case("lt", "u32", r(2), r(1), op="xor", cc=("preg", 1), dst="same"),
          case("lt", "u32", r(1), r(2), op="xor", cc=c(1), dst="same"),
          case("eq", "u32", r(5), r(5), op="or", cc=c(1), dst="same")]

# `ptxas` takes a single-precision constant where `.f64` is expected (`STRICTER`; the
# decoder refuses it). What the device compares it as: its 32 bits zero-extended (a
# subnormal double), which is the reference here, or the single converted to a double
# (1.0 for `0f3F800000`). Each constant against both readings tells them apart.
for o in (f32(0x3F800000), f32(0x3F000000)):
    single = struct.unpack("<f", struct.pack("<I", o[1]))[0]
    as_double = struct.unpack("<Q", struct.pack("<d", single))[0]
    CASES += [case("eq", "f64", r(o[1]), o, wider=True), case("eq", "f64", r(as_double), o, wider=True)]

# The examples of the section: `setp.lt.and.s32 p|q,a,b,r;` and `@q setp.eq.u32 p,i,n;`.
CASES += [case("lt", "s32", r(0xFFFFFFFF), r(3), op="and", cc=("preg", 1), dst="pq"),
          case("eq", "u32", r(7), r(7), dst="p", guard=True),
          case("eq", "u32", r(7), r(7), dst="p", guard=False)]

# name -> ((p, q) the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D4: the third source is cut to 32 bits before it is read as a predicate: a constant
    # that is not zero and whose low 32 bits are zero is read as false.
    'setp.lt.and.u32 0x1 0x2 c const 0x100000000 to p|q': ((0, 0), "D4"),
    'setp.lt.and.u32 0x1 0x2 c const 0x200000000 to p|q': ((0, 0), "D4"),
    'setp.lt.and.u32 0x1 0x2 c const 0x8000000000000000 to p|q': ((0, 0), "D4"),
    'setp.lt.and.u32 0x1 0x2 c const -0x100000000 to p|q': ((0, 0), "D4"),
    'setp.lt.and.u32 0x1 0x2 c const 0xffffffff00000000 to p|q': ((0, 0), "D4"),
    'setp.lt.or.u32 0x2 0x1 c const 0x100000000 to p|q': ((0, 1), "D4"),
    'setp.lt.or.u32 0x2 0x1 c const 0x200000000 to p|q': ((0, 1), "D4"),
    'setp.lt.or.u32 0x2 0x1 c const 0x8000000000000000 to p|q': ((0, 1), "D4"),
    'setp.lt.or.u32 0x2 0x1 c const -0x100000000 to p|q': ((0, 1), "D4"),
    'setp.lt.or.u32 0x2 0x1 c const 0xffffffff00000000 to p|q': ((0, 1), "D4"),
    'setp.lt.xor.u32 0x1 0x2 c const 0x100000000 to p|q': ((1, 0), "D4"),
    'setp.lt.xor.u32 0x1 0x2 c const 0x200000000 to p|q': ((1, 0), "D4"),
    'setp.lt.xor.u32 0x1 0x2 c const 0x8000000000000000 to p|q': ((1, 0), "D4"),
    'setp.lt.xor.u32 0x1 0x2 c const -0x100000000 to p|q': ((1, 0), "D4"),
    'setp.lt.xor.u32 0x1 0x2 c const 0xffffffff00000000 to p|q': ((1, 0), "D4"),
}

# name -> (p, q) the device gives where the section does not say: `p|p`. The model does
# not define this form, whatever the operands, also where the two results are equal. The
# device gives `%p` the first result, `BoolOp(t, c)` or `t`, as if the second were written
# first or not at all: with `.xor` and `c` true the first result is `!t`, and the device
# gives `!t`. `%q`, which the instruction does not name, keeps its value (1).
SAME = {
    'setp.lt.u32 0x1 0x2 to p|p': (1, 1),
    'setp.lt.and.u32 0x1 0x2 c reg 1 to p|p': (1, 1),
    'setp.lt.or.u32 0x1 0x2 c reg 0 to p|p': (1, 1),
    'setp.lt.u32 0x2 0x1 to p|p': (0, 1),
    'setp.lt.and.u32 0x2 0x1 c reg 1 to p|p': (0, 1),
    'setp.lt.or.u32 0x2 0x1 c reg 0 to p|p': (0, 1),
    'setp.nan.f32 0x7fc00000 0x0 to p|p': (1, 1),
    'setp.nan.and.f32 0x7fc00000 0x0 c reg 1 to p|p': (1, 1),
    'setp.nan.or.f32 0x7fc00000 0x0 c reg 0 to p|p': (1, 1),
    'setp.lt.xor.u32 0x1 0x2 c reg 1 to p|p': (0, 1),
    'setp.lt.xor.u32 0x2 0x1 c reg 1 to p|p': (1, 1),
    'setp.lt.xor.u32 0x1 0x2 c const 0x1 to p|p': (0, 1),
    'setp.eq.or.u32 0x5 0x5 c const 0x1 to p|p': (1, 1),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: `%p` and `%q` after the case."""
    types = sorted({x for k in cases for x in k["regs"] if x != "v2"} |
                   {k["t"] for k in cases if "v2" in k["regs"]})
    vecs = sorted({k["t"] for k in cases if "v2" in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %w; .reg .pred %p, %q, %c, %gt, %gf;"]
    for t in types:
        lines.append(f" .reg .{t} %a_{t}, %b_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %gt, %one, 1;", " setp.eq.u32 %gf, %one, 0;"]
    body = []

    def load_pred(reg, v):
        body.append(f" ld.global.u32 %w, [%buf+{8 * len(mem)}]; setp.ne.u32 {reg}, %w, 0;")
        mem.append(v)

    def load(reg, t, v):
        body.append(f" ld.global.b{width(t)} {reg}, [%buf+{8 * len(mem)}];")
        mem.append(v)

    for i, k in enumerate(cases):
        t = k["t"]
        p0, q0 = before(k) if k["dst"] != "same" else (0, 1)
        load_pred("%p", p0)
        load_pred("%q", q0)
        ops = []
        for which, o, rt in (("a", k["a"], k["regs"][0]), ("b", k["b"], k["regs"][1])):
            if o[0] != "reg":
                ops.append(text(t, o))
            elif rt == "v2":
                comp = "x" if which == "a" else "y"
                load(f"%a_{t}", t, o[1])
                body.append(f" mov.b{width(t)} %v_{t}.{comp}, %a_{t};")
                ops.append(f"%v_{t}.{comp}")
            else:
                reg = f"%{which}_{rt}"
                load(reg, rt, o[1])
                ops.append(reg)
        if k["op"]:
            kind, v = k["c"]
            if kind in ("preg", "not"):
                load_pred("%c", v)
                ops.append("%c" if kind == "preg" else "!%c")
            elif kind in ("p", "q"):
                ops.append(f"%{kind}")
            else:
                ops.append(text("u64", k["c"]))
        guard = {None: "", True: "@%gt ", False: "@%gf ", "!true": "@!%gt ", "!false": "@!%gf "}[k["guard"]]
        dst = {"p": "%p", "pq": "%p|%q", "p_": "%p|_", "_q": "_|%q", "_": "_", "same": "%p|%p"}[k["dst"]]
        mods = k["cmp"] + (f".{k['op']}" if k["op"] else "") + (".ftz" if k["ftz"] else "") + f".{t}"
        body.append(f" {guard}setp.{mods} {dst}, {', '.join(ops)};")
        body.append(f" selp.u32 %w, 1, 0, %p; st.global.u32 [%buf+OUT+{16 * i}], %w;")
        body.append(f" selp.u32 %w, 1, 0, %q; st.global.u32 [%buf+OUT+{16 * i + 8}], %w;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: `%p` and `%q`, 0 or 1."""
    src, image = os.path.join(TMP, "setp.ptx"), os.path.join(TMP, "setp.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v & (2**64 - 1)) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i in range(len(cases)):
        p, q = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((p & 0xFFFFFFFF, q & 0xFFFFFFFF))
    return got


def observe(opt="-O0"):
    """Every case with what the device gives for `%p` and `%q`. The cases are run in a few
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
    fail, used, seen_names = 0, set(), set()
    for k, got in observe(opt):
        n = name(k)
        want = spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        if "--record" in sys.argv:
            mark = "" if got == want or k["dst"] == "same" else "   <-- differs"
            print(f"    {n!r}: p, q {got};   the section gives {want}{mark}")
        elif k["dst"] == "same":
            used.add(n)
            if SAME.get(n) == got:
                print(f"ok    {n}   (the device gives p {got[0]}; the section does not say)")
            else:
                print(f"FAIL  {n}: the device gives p, q {got}; recorded was {SAME.get(n)}")
                fail = 1
        elif n in DEVIATES:
            used.add(n)
            seen, entry = DEVIATES[n]
            if got == seen and got != want:
                print(f"ok    {n}   (the device gives p, q {got}, the section {want}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives p, q {got}; recorded was {seen}; the section gives {want}")
                fail = 1
        elif got == want:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives p, q {got}; the section gives {want}")
            fail = 1
    if "--record" not in sys.argv:
        for n in sorted((set(DEVIATES) | set(SAME)) - used):
            print(f"FAIL  {n}: listed as recorded, and not a case")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
