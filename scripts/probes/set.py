#!/usr/bin/env python3
"""`set` on the device (PTX ISA 9.7.7.1).

    set.CmpOp{.ftz}.dtype.stype         d, a, b;
    set.CmpOp.BoolOp{.ftz}.dtype.stype  d, a, b, {!}c;

"Compares two numeric values and optionally combines the result with another predicate
value by applying a Boolean operator. If this result is True, 1.0f is written for
floating-point destination types, and 0xffffffff is written for integer destination types.
Otherwise, 0x00000000 is written": `t = (a CmpOp b) ? 1 : 0; d = BoolOp(t, c) ? 1.0f :
0x00000000` for `.f32` and `? 0xffffffff : 0x00000000` for `.u32` and `.s32`. This runs `set`
on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is
of, and compares every result with what the section says. The reference is computed here,
from the text of the spec and not from the model: the Integer Notes and the Floating Point
Notes for the comparisons, "flushes subnormal inputs to sign-preserving zero" for `.ftz`.

**`setp` beside it.** Every case also runs `setp` with the same comparison, Boolean
operator, `.ftz`, type and sources into a predicate register, without a guard, and stores
it. The probe asks of every case in which `set` is executed that the device's `set` wrote
all ones (or 1.0) exactly where its `setp` gave true, and 0 where it gave false; the model
has the same as a theorem (`SetCompare.result_eq_setp`). Every case with a guard also runs
that `setp` under the same guard, into a predicate that holds the complement of its result
before, and asks that it is written where the guard holds and keeps its value where it does
not: so `setp` is run under a guard that does not hold with each of the eleven types, beside
the cases where `set` does not keep its destination (`docs/deviations.md`, D27). Where the
guard does not hold, `set` is not compared with `setp` (neither writes), but each with the
section: `set` keeps its destination, `setp` its predicate.

What the device gives for the cases in which the instruction is executed, whose form the
model defines and whose destinations are the three scalar registers, is written into
`Tests/Instructions/SetVectors.lean` (`scripts/probes/set-vectors.py`), where the model's
results are checked against it.

The destination is given a value before the instruction, `0x5A5A5A5A`, which is neither
of the two results, so that a write shows, and so does a missing one. A register operand
is loaded from memory, so that the assembler does not know its value.

What the cases are (`CASES`):

* the **grid of the edges**: every comparison with every source type it goes with (`.ftz`
  and without for `.f32`), with every pair of the edge values of the type as `a` and `b`
  from registers, and the three destination types `.u32`, `.s32` and `.f32` for each
  pair. The edges are those of `scripts/probes/setp.py`: for an integer or bit-size type
  of `n` bits 0, 1, 2, `2^(n-1) - 1`, `2^(n-1)`, `2^(n-1) + 1`, `2^n - 2` and `2^n - 1`; for
  `.f32` and `.f64` both zeros, 1, -1, 2, the smallest and the largest subnormal number of
  either sign, the smallest normal number of either sign, the largest finite number of
  either sign, both infinities, a quiet NaN of either sign and a signalling NaN of either
  sign (nineteen);
* the **grid of the Boolean operators**: every comparison with every source type it goes
  with (`.ftz` and without for `.f32`), each of `.and`, `.or` and `.xor`, `c` a predicate
  register that is false or true and the complement of one that is false or true, with
  every pair of three of the edges as `a` and `b`: for an integer type 0, `2^(n-1)` and
  `2^n - 1`, for `.f32` and `.f64` 1, minus infinity and a quiet NaN; the three
  destination types for each;
* constants as `c`: those of `scripts/probes/pred-const.ptx`, with each Boolean operator,
  where they decide the result (`.and` where the comparison holds, `.or` where it does
  not);
* the destinations: a `.b32` register with each destination type, a `.v2 .u32` or `.v2
  .f32` component (`.x` and `.y`; the other component is read after the case too), `d` the
  same register as `a` or as `b`; a guard that holds, one that does not, and both negated,
  with scalar registers and with components;
* constants as `a` and `b`: integers within the type and beyond it, negative ones and
  `WARP_SZ`, and floating-point constants (`0f`, `0d` and decimal), as in `setp.py`;
* registers of the other types of the size as sources, and components of a `.v2` register;
* the two examples of `set` in the section.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed and the entry of `docs/deviations.md`; the model does not define
those forms. Such a case is `ok` as long as the device gives what was recorded, and fails
when a later toolkit changes it.

Not run here: the packed types `.u16x2`, `.s16x2`, `.u8x4` and `.s8x4`, which need PTX 9.4
and `sm_107f` (this `ptxas` takes `.version 9.2` at most; `scripts/probes/gating.py`).

  set.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  set.py --record   print what the device gives beside what the section says
  set.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import math, os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

INTS = ["b16", "b32", "b64", "u16", "u32", "u64", "s16", "s32", "s64"]
FLOATS = ["f32", "f64"]
DTYPES = ["u32", "s32", "f32"]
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
BEFORE = 0x5A5A5A5A     # what a destination holds before the case
OTHER_BEFORE = 0xA5A5A5A5  # what the other component of a vector destination holds


def width(t): return int(t[1:])


def r(v): return ("reg", v)           # a register loaded with these bits
def c(v): return ("int", v)           # an integer constant, written in hexadecimal
def f32(bits): return ("f32", bits)   # `0f` and eight hex digits
def f64(bits): return ("f64", bits)   # `0d` and sixteen hex digits
def dec(text): return ("dec", text)   # a decimal floating-point constant
WARP = ("warp", 32)                   # the predefined constant `WARP_SZ`


def case(cmp, t, a, b, ftz=False, op=None, cc=None, dst="all", dt=None, guard=None, regs=None,
         before=BEFORE):
    """One case: `set.cmp{.op}{.ftz}.dt.t d, a, b{, cc}`, and `setp` with the same.

    `dst` is `all` (three scalar registers `.u32`, `.s32` and `.f32`, each written by the
    instruction with that destination type), `b32` (a `.b32` register, with the destination
    type `dt`), `x` or `y` (that component of a `.v2` register of type `dt`, `.u32` for an
    integer destination type), `a` or `b` (the register of that source, with `dt`). `cc` is
    `("preg", v)`, a register that holds `v`; `("not", v)`, the complement of such a
    register; or a constant. `guard` is None, True (a guard that holds), False (one that
    does not), `"!true"` (`@!` of a predicate that is false) or `"!false"` (`@!` of one that
    is true). `regs` are the types of the registers of `a` and `b`, `v2` for a component of
    a `.v2` register of the type. `before` is what the destination holds before the case."""
    return {"cmp": cmp, "t": t, "a": a, "b": b, "ftz": ftz, "op": op, "c": cc, "dst": dst,
            "dt": dt, "guard": guard, "regs": regs or (t, t), "before": before}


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
    """A source as the instruction of source type `t` reads it, by the spec: its bits."""
    kind, v = o
    n = width(t)
    if kind in ("reg", "int", "warp"):
        return v & (2**n - 1)       # 4.5.1: "converted to the appropriate size"
    if kind == "f32":
        assert t == "f32"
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
    which is true if it is not zero (4.5.3)."""
    kind, v = k["c"]
    if kind == "preg":
        return bool(v)
    if kind == "not":
        return not v
    return v != 0


def truth(k):
    """`BoolOp(t, c)`, or `t` without a Boolean operator: what `setp` gives its first
    destination, and what decides the value `set` writes."""
    t = k["t"]
    hold = compare(k["cmp"], value(t, bits(t, k["a"]), k["ftz"]), value(t, bits(t, k["b"]), k["ftz"]))
    if not k["op"]:
        return hold
    f = {"and": lambda x, y: x and y, "or": lambda x, y: x or y, "xor": lambda x, y: x != y}[k["op"]]
    return f(hold, c_value(k))


def written(dt, v):
    """"If this result is True, 1.0f is written for floating-point destination types, and
    0xffffffff is written for integer destination types. Otherwise, 0x00000000 is written." """
    if not v:
        return 0
    return 0x3F800000 if dt == "f32" else 0xFFFFFFFF


def holds_guard(k):
    return k["guard"] in (None, True, "!false")


def slots(k):
    """What the case stores: the words the probe reads back after `set`."""
    if k["dst"] == "all":
        return ["d.u32", "d.s32", "d.f32"]
    if k["dst"] in ("x", "y"):
        return ["d", "other"]
    return ["d"]


def guarded_setp(k):
    """A case with a guard also runs `setp` under the same guard: the predicate holds the
    complement of what `setp` gives before it, so that a write shows, and must keep it
    where the guard does not hold."""
    return k["guard"] is not None


def spec(k):
    """What the section gives for each stored word of `set`, for the first destination of
    `setp` beside it without a guard (1 or 0), and for a case with a guard, for that of
    `setp` under the same guard."""
    v = truth(k)
    run = holds_guard(k)
    if k["dst"] == "all":
        words = [written(dt, v) if run else k["before"] for dt in DTYPES]
    elif k["dst"] in ("x", "y"):
        words = [written(k["dt"], v) if run else k["before"], OTHER_BEFORE]
    elif k["dst"] in ("a", "b"):
        o = k[k["dst"]]
        words = [written(k["dt"], v) if run else bits(k["regs"][0 if k["dst"] == "a" else 1], o)]
    else:
        words = [written(k["dt"], v) if run else k["before"]]
    return tuple(words) + (int(v),) + ((int(v) if run else 1 - int(v),) if guarded_setp(k) else ())


def text(t, o):
    kind, v = o
    if kind == "int":
        return f"{v:#x}" if v >= 0 else f"-{-v:#x}"
    return {"warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}", "f64": lambda: f"0d{v:016X}",
            "dec": lambda: v}[kind]()


def mods(k, dt):
    """The modifiers of `set` with the destination type `dt`, in the order of the syntax."""
    return (k["cmp"] + (f".{k['op']}" if k["op"] else "") + (".ftz" if k["ftz"] else "")
            + f".{dt}.{k['t']}")


def setp_mods(k):
    """The modifiers of `setp` with the same comparison, operator, `.ftz` and type."""
    return k["cmp"] + (f".{k['op']}" if k["op"] else "") + (".ftz" if k["ftz"] else "") + f".{k['t']}"


def name(k):
    t = k["t"]
    fmt = lambda o: f"{o[1]:#x}" if o[0] == "reg" else f"const {text(t, o)}"
    dt = "*" if k["dst"] == "all" else k["dt"]
    s = f"set.{mods(k, dt)} {fmt(k['a'])} {fmt(k['b'])}"
    if k["op"]:
        kind, v = k["c"]
        s += " c " + {"preg": lambda: f"reg {v}", "not": lambda: f"!reg {v}"}.get(
            kind, lambda: f"const {text('u64', k['c'])}")()
    s += {"all": "", "b32": " to .b32", "x": " to v.x", "y": " to v.y", "a": " to a", "b": " to b"}[k["dst"]]
    s += {None: "", True: " under a true guard", False: " under a false guard",
          "!true": " under a negated true guard", "!false": " under a negated false guard"}[k["guard"]]
    if k["regs"] != (t, t):
        s += " with registers " + ", ".join("." + x for x in k["regs"])
    if k["before"] != BEFORE:
        s += f" over {k['before']:#x}"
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


def few(t):
    """Three of the edges, for the grid of the Boolean operators."""
    if t == "f32":
        return [0x3F800000, 0xFF800000, 0x7FC00000]
    if t == "f64":
        return [0x3FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000]
    n = width(t)
    return [0, 2**(n - 1), 2**n - 1]


def forms():
    for t in INTS + FLOATS:
        for cmp in CMPS[t[0]]:
            for ftz in ([False, True] if t == "f32" else [False]):
                yield cmp, t, ftz


CASES = []
# The grid of the edges.
for cmp, t, ftz in forms():
    for x in edges(t):
        for y in edges(t):
            CASES.append(case(cmp, t, r(x), r(y), ftz=ftz))

# The grid of the Boolean operators.
for cmp, t, ftz in forms():
    for op in ("and", "or", "xor"):
        for cc in (("preg", 0), ("preg", 1), ("not", 0), ("not", 1)):
            for x in few(t):
                for y in few(t):
                    CASES.append(case(cmp, t, r(x), r(y), ftz=ftz, op=op, cc=cc))

# Constants as `c`: those of `scripts/probes/pred-const.ptx`, where they decide the result:
# with `.and` where the comparison holds, with `.or` where it does not, and with `.xor`.
PRED = [0, 1, 2, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x100000001, 0x200000000,
        0x8000000000000000, -1, -0x100000000, 0xFFFFFFFF00000000]
for op in ("and", "or", "xor"):
    for v in PRED:
        a, b = (r(1), r(2)) if op != "or" else (r(2), r(1))
        CASES.append(case("lt", "u32", a, b, op=op, cc=c(v)))

# The destinations, under guards.
DESTS = [("lt", "u32", r(1), r(2)), ("lt", "u32", r(2), r(1)),
         ("ltu", "f32", r(0x7F800001), r(0x3F800000)), ("gt", "f32", r(0x3F800000), r(0x40000000))]
for (cmp, t, a, b) in DESTS:
    for dt in DTYPES:
        CASES.append(case(cmp, t, a, b, dst="b32", dt=dt))
        for comp in ("x", "y"):
            CASES.append(case(cmp, t, a, b, dst=comp, dt=dt))
    for g in (True, False, "!true", "!false"):
        for comp in ("x", "y"):
            CASES.append(case(cmp, t, a, b, dst=comp, dt="u32" if t == "u32" else "f32", guard=g))
# Guards with every source type and every destination type: a comparison that holds and
# one that does not, without a Boolean operator and with one, and several values before.
for t in INTS + FLOATS:
    cmp = "eq" if t[0] == "b" else "lt"
    lo, hi = (r(1), r(2)) if t[0] in "bus" else (r(bits(t, dec("1.0"))), r(bits(t, dec("2.0"))))
    for (a, b) in ((lo, hi), (hi, lo)):
        for g in (True, False, "!true", "!false"):
            for op, cc in ((None, None), ("xor", ("preg", 1))):
                for before in (BEFORE, 0x80000000, 0x00008000, 0x3F800000, 0x0000FFFF,
                               0xFFFFFFFF, 0):
                    CASES.append(case(cmp, t, a, b, op=op, cc=cc, guard=g, before=before))
# The destination as a source: read before it is written.
for (cmp, t, a, b, dt) in [("lt", "u32", r(1), r(2), "u32"), ("lt", "u32", r(2), r(1), "u32"),
                           ("lt", "s32", r(0xFFFFFFFF), r(1), "s32"), ("lt", "s32", r(1), r(0xFFFFFFFF), "u32"),
                           ("ne", "b32", r(7), r(8), "u32"), ("le", "f32", r(0x3F800000), r(0x40000000), "f32"),
                           ("gt", "f32", r(0x3F800000), r(0x40000000), "f32")]:
    for which in ("a", "b"):
        CASES.append(case(cmp, t, a, b, dst=which, dt=dt))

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

# The examples of the section: `@p set.lt.and.f32.s32 d,a,b,r;` and `set.eq.u32.u32 d,i,n;`.
CASES += [case("lt", "s32", r(0xFFFFFFFF), r(3), op="and", cc=("preg", 1), dst="b32", dt="f32", guard=True),
          case("lt", "s32", r(0xFFFFFFFF), r(3), op="and", cc=("preg", 1), dst="b32", dt="f32", guard=False),
          case("eq", "u32", r(7), r(7), dst="b32", dt="u32")]

# name -> (the words the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D4: the third source is cut to 32 bits before it is read as a predicate, as with
    # `setp`: a constant that is not zero and whose low 32 bits are zero is read as false.
    'set.lt.and.*.u32 0x1 0x2 c const 0x100000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.and.*.u32 0x1 0x2 c const 0x200000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.and.*.u32 0x1 0x2 c const 0x8000000000000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.and.*.u32 0x1 0x2 c const -0x100000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.and.*.u32 0x1 0x2 c const 0xffffffff00000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.or.*.u32 0x2 0x1 c const 0x100000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.or.*.u32 0x2 0x1 c const 0x200000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.or.*.u32 0x2 0x1 c const 0x8000000000000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.or.*.u32 0x2 0x1 c const -0x100000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.or.*.u32 0x2 0x1 c const 0xffffffff00000000': ((0x0, 0x0, 0x0, 0x0,), 'D4'),
    'set.lt.xor.*.u32 0x1 0x2 c const 0x100000000': ((0xffffffff, 0xffffffff, 0x3f800000, 0x1,), 'D4'),
    'set.lt.xor.*.u32 0x1 0x2 c const 0x200000000': ((0xffffffff, 0xffffffff, 0x3f800000, 0x1,), 'D4'),
    'set.lt.xor.*.u32 0x1 0x2 c const 0x8000000000000000': ((0xffffffff, 0xffffffff, 0x3f800000, 0x1,), 'D4'),
    'set.lt.xor.*.u32 0x1 0x2 c const -0x100000000': ((0xffffffff, 0xffffffff, 0x3f800000, 0x1,), 'D4'),
    'set.lt.xor.*.u32 0x1 0x2 c const 0xffffffff00000000': ((0xffffffff, 0xffffffff, 0x3f800000, 0x1,), 'D4'),
    # D1: a component of a vector register other than the first, under a guard that does
    # not hold, gets the value of the first.
    'set.lt.u32.u32 0x1 0x2 to v.y under a false guard': ((0xa5a5a5a5, 0xa5a5a5a5, 0x1, 0x0,), 'D1'),
    'set.lt.u32.u32 0x1 0x2 to v.y under a negated true guard': ((0xa5a5a5a5, 0xa5a5a5a5, 0x1, 0x0,), 'D1'),
    'set.lt.u32.u32 0x2 0x1 to v.y under a false guard': ((0xa5a5a5a5, 0xa5a5a5a5, 0x0, 0x1,), 'D1'),
    'set.lt.u32.u32 0x2 0x1 to v.y under a negated true guard': ((0xa5a5a5a5, 0xa5a5a5a5, 0x0, 0x1,), 'D1'),
    # D27: with the destination type `.f32`, under a guard that does not hold, a
    # component gets the single nearest to the integer it held (`kept`), and not the
    # value of the first component.
    'set.ltu.f32.f32 0x7f800001 0x3f800000 to v.x under a false guard': ((0x4eb4b4b5, 0xa5a5a5a5, 0x1, 0x0,), 'D27'),
    'set.ltu.f32.f32 0x7f800001 0x3f800000 to v.y under a false guard': ((0x4eb4b4b5, 0xa5a5a5a5, 0x1, 0x0,), 'D27'),
    'set.ltu.f32.f32 0x7f800001 0x3f800000 to v.x under a negated true guard': ((0x4eb4b4b5, 0xa5a5a5a5, 0x1, 0x0,), 'D27'),
    'set.ltu.f32.f32 0x7f800001 0x3f800000 to v.y under a negated true guard': ((0x4eb4b4b5, 0xa5a5a5a5, 0x1, 0x0,), 'D27'),
    'set.gt.f32.f32 0x3f800000 0x40000000 to v.x under a false guard': ((0x4eb4b4b5, 0xa5a5a5a5, 0x0, 0x1,), 'D27'),
    'set.gt.f32.f32 0x3f800000 0x40000000 to v.y under a false guard': ((0x4eb4b4b5, 0xa5a5a5a5, 0x0, 0x1,), 'D27'),
    'set.gt.f32.f32 0x3f800000 0x40000000 to v.x under a negated true guard': ((0x4eb4b4b5, 0xa5a5a5a5, 0x0, 0x1,), 'D27'),
    'set.gt.f32.f32 0x3f800000 0x40000000 to v.y under a negated true guard': ((0x4eb4b4b5, 0xa5a5a5a5, 0x0, 0x1,), 'D27'),
}


def sext16(v):
    v &= 0xFFFF
    return (v - 0x10000 if v & 0x8000 else v) & 0xFFFFFFFF


def as_float(n):
    """The bits of the single nearest to the integer `n`."""
    return struct.unpack("<I", struct.pack("<f", float(n)))[0]


def kept(k, dt, v):
    """D27: what the destination holds after `set` with destination type `dt` and source
    type `k["t"]` under a guard that does not hold, where it held `v` (observed 2026-12-09,
    RTX 5090, CUDA 13.2, `ptxas -O0` and `-O3`). The assembler makes the result of the
    comparison and writes it under the guard, and then converts the destination without
    the guard: with a 16-bit source type to the sign extension of its low 16 bits, and with
    `.f32` to the single nearest to the integer it holds (the absolute value of a 32-bit
    signed integer, `|-2^31|` being `-2^31`, or with a 16-bit source type of the 16-bit
signed integer in its low bits, `|-2^15|` being `-2^15`). The
    destination types `.u32` and `.s32` with a source type of 32 or 64 bits keep `v`."""
    short = width(k["t"]) == 16
    if dt != "f32":
        return sext16(v) if short else v
    w = 16 if short else 32
    n = v & (2**w - 1)
    n = n - 2**w if n >> (w - 1) else n
    if n != -2**(w - 1):
        n = abs(n)
    return as_float(n)


def deviation(k):
    """Where the device does not do what the section says by a rule (D27): the words it
    gives for a case with scalar registers as destination under a guard that does not
    hold."""
    if k["dst"] not in ("all", "b32") or holds_guard(k):
        return None
    dts = DTYPES if k["dst"] == "all" else [k["dt"]]
    words = tuple(kept(k, dt, k["before"]) for dt in dts) + spec(k)[len(dts):]
    return (words, "D27") if words != spec(k) else None


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 40 bytes: up to three words of `set`, the
    first destination of `setp` without a guard, and that of `setp` under the guard of the
    case (`guarded_setp`), each in 8 bytes."""
    types = sorted({x for k in cases for x in k["regs"] if x != "v2"} |
                   {k["t"] for k in cases if "v2" in k["regs"]} | {"u32", "s32", "f32", "b32"})
    vecs = sorted({k["t"] for k in cases if "v2" in k["regs"]} | {"u32", "f32"})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %w; .reg .pred %p, %q, %c, %gt, %gf;",
             " .reg .u32 %du; .reg .s32 %ds; .reg .f32 %df; .reg .b32 %db;"]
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

    def store(reg, i, slot):
        body.append(f" st.global.b32 [%buf+OUT+{40 * i + 8 * slot}], {reg};")

    for i, k in enumerate(cases):
        t = k["t"]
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
            else:
                ops.append(text("u64", k["c"]))
        src = ", ".join(ops)
        guard = {None: "", True: "@%gt ", False: "@%gf ", "!true": "@!%gt ", "!false": "@!%gf "}[k["guard"]]
        # `setp` beside it, without the guard.
        body.append(f" setp.{setp_mods(k)} %p, {src};")
        body.append(f" selp.u32 %w, 1, 0, %p; st.global.u32 [%buf+OUT+{40 * i + 24}], %w;")
        if guarded_setp(k):
            load_pred("%q", 1 - int(truth(k)))
            body.append(f" {guard}setp.{setp_mods(k)} %q, {src};")
            body.append(f" selp.u32 %w, 1, 0, %q; st.global.u32 [%buf+OUT+{40 * i + 32}], %w;")
        if k["dst"] == "all":
            for slot, (dt, reg) in enumerate((("u32", "%du"), ("s32", "%ds"), ("f32", "%df"))):
                body.append(f" mov.b32 {reg}, {k['before']:#x};")
                body.append(f" {guard}set.{mods(k, dt)} {reg}, {src};")
                store(reg, i, slot)
        elif k["dst"] == "b32":
            body.append(f" mov.b32 %db, {k['before']:#x};")
            body.append(f" {guard}set.{mods(k, k['dt'])} %db, {src};")
            store("%db", i, 0)
        elif k["dst"] in ("x", "y"):
            v = "%v_f32" if k["dt"] == "f32" else "%v_u32"
            other = "y" if k["dst"] == "x" else "x"
            body.append(f" mov.b32 {v}.{k['dst']}, {k['before']:#x}; mov.b32 {v}.{other}, {OTHER_BEFORE:#x};")
            body.append(f" {guard}set.{mods(k, k['dt'])} {v}.{k['dst']}, {src};")
            store(f"{v}.{k['dst']}", i, 0)
            store(f"{v}.{other}", i, 1)
        else:
            reg = ops[0 if k["dst"] == "a" else 1]
            assert reg.startswith("%")
            body.append(f" {guard}set.{mods(k, k['dt'])} {reg}, {src};")
            store(reg, i, 0)
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the words of `set` it stores, and `setp`."""
    src, image = os.path.join(TMP, "set.ptx"), os.path.join(TMP, "set.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 40 * len(cases)
    hexin = b"".join(struct.pack("<Q", v & (2**64 - 1)) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, k in enumerate(cases):
        words = struct.unpack_from("<QQQQQ", data, out + 40 * i)
        n = len(slots(k))
        got.append(tuple(w & 0xFFFFFFFF for w in words[:n]) + (words[3] & 0xFFFFFFFF,) +
                   ((words[4] & 0xFFFFFFFF,) if guarded_setp(k) else ()))
    return got


def observe(opt="-O0"):
    """Every case with what the device gives. The cases are run in a few modules, so that
    none is too large for the assembler to take quickly."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(CASES), 1000):
        got += run(CASES[i:i + 1000], runner, opt)
    return list(zip(CASES, got))


def beside(k, got):
    """Where `set` is executed and writes `d`: its word is all ones (or 1.0) exactly where
    `setp` beside it gave true, and 0 where it gave false."""
    if not holds_guard(k):
        return True
    p = got[len(slots(k))]
    if k["dst"] == "all":
        return all(w == written(dt, p) for dt, w in zip(DTYPES, got[:3]))
    return got[0] == written(k["dt"], p)


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail, used, seen_names = 0, set(), set()
    fmt = lambda ws: "(" + ", ".join(f"{w:#x}" for w in ws) + ")"
    for k, got in observe(opt):
        n = name(k)
        want = spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        if "--record" in sys.argv:
            mark = "" if got == want else "   <-- differs"
            print(f"    {n!r}: {fmt(got)};   the section gives {fmt(want)}{mark}")
            continue
        if not beside(k, got):
            print(f"FAIL  {n}: set gives {fmt(got[:-1])} and setp beside it {got[-1]}")
            fail = 1
        rule = deviation(k)
        if rule is not None:
            seen, entry = rule
            if got == seen:
                print(f"ok    {n}   (the device gives {fmt(got)}, the section {fmt(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {fmt(got)}; {entry} says {fmt(seen)}; the section gives {fmt(want)}")
                fail = 1
        elif n in DEVIATES:
            used.add(n)
            seen, entry = DEVIATES[n]
            if got == seen and got != want:
                print(f"ok    {n}   (the device gives {fmt(got)}, the section {fmt(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {fmt(got)}; recorded was {fmt(seen)}; the section gives {fmt(want)}")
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
    return fail


if __name__ == "__main__":
    sys.exit(main())
