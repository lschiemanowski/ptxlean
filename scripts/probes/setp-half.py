#!/usr/bin/env python3
"""Half-precision `setp` on the device (PTX ISA 9.7.8.2).

    setp.CmpOp{.ftz}.f16           p, a, b;
    setp.CmpOp.BoolOp{.ftz}.f16    p, a, b, {!}c;
    setp.CmpOp{.ftz}.f16x2         p|q, a, b;
    setp.CmpOp.BoolOp{.ftz}.f16x2  p|q, a, b, {!}c;
    setp.CmpOp.bf16                p, a, b;
    setp.CmpOp.BoolOp.bf16         p, a, b, {!}c;
    setp.CmpOp.bf16x2              p|q, a, b;
    setp.CmpOp.BoolOp.bf16x2       p|q, a, b, {!}c;

The semantics of the section: for `.f16` and `.bf16`, `t = (a CmpOp b) ? 1 : 0; p = BoolOp(t,
c)`; for `.f16x2` and `.bf16x2`, `t[i] = (fA[i] CmpOp fB[i]) ? 1 : 0` for the elements
`fA[0] = a[0:15]`, `fA[1] = a[16:31]` (and the same of `b`), `p = BoolOp(t[0], c)` and
`q = BoolOp(t[1], c)`. Without a Boolean operator `p = t` (`t[0]`) and `q = t[1]`. This runs
the instruction on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the spec and not from the model: the Floating
Point Notes for the comparisons, "flushes subnormal inputs to sign-preserving zero" for
`.ftz`. What the device gives for the cases in which the instruction is executed and whose
form the model defines is written into `Tests/Instructions/SetpHalfVectors.lean`
(`scripts/probes/setp-half-vectors.py`), where the model's results are checked against it.
The cases under a guard that does not hold are compared with the spec only.

A predicate cannot be stored: each case gives the predicate registers `%p` and `%q` a value
before the instruction (by `setp.ne.u32` from a word of memory) and reads both back after it
with `selp.u32` into memory. The value before is the complement of what the section gives,
so that a write shows, and so does a missing one; a register the instruction does not
write (`%q` with one destination, the bit bucket, a guard that does not hold) must keep it.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* each of the fourteen comparisons with each of the four types, `.ftz` and without for
  `.f16` and `.f16x2`, with every pair of nineteen edge values of the format as `a` and `b`
  from registers: both zeros, one and minus one, two, the smallest and the largest
  subnormal number of either sign, the smallest normal number of either sign, the largest
  finite number of either sign, both infinities, and quiet and signalling NaNs of either
  sign. For a packed type the pair is in element 0, and element 1 has another pair of the
  same list, so that each element has each of the 361 pairs once (`pair1`);
* each Boolean operator with comparisons that hold and that do not (for a packed type one
  of each in the two elements), `c` a predicate register that is true or false, its
  complement, a destination itself, and twelve constants (those of
  `scripts/probes/pred-const.ptx`);
* one destination for `.f16` and `.bf16`, the pair, the bit bucket first and second for
  the packed types, and the bit bucket alone; the register a destination does not name
  keeps its value;
* a guard that holds and one that does not, also negated;
* the register types the section gives (`.f16` and `.b16` for `.f16`, `.b16` for
  `.bf16`, `.b32` for the packed types), components of `.v2` and `.v4` registers of them,
  and one register as both sources;
* the forms that `ptxas` takes and the section does not have (`wider`): an `.f16x2`
  register and a component of a `.v2 .f16x2` register as sources of `.f16x2`, and one
  destination or the bit bucket alone for a packed type. The model refuses them; what the
  device gives is compared with a reading stated where the case is made;
* the same register as both destinations of a packed type (`p|p`), which the model does
  not define: the section does not say which of the two results the register holds. What
  the device gives is recorded in `SAME` and must not change;
* the four examples of the section.

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (RTX 5090, CUDA 13.2) and the entry of `docs/deviations.md`; the
model does not define those forms. Such a case is `ok` as long as the device gives what was
recorded, and fails when a later toolkit changes it.

Not run here: a guard with the bit bucket as first destination, which crashes `ptxas` as it
does for `setp` (`docs/deviations.md`, A11; `scripts/probes/instructions.sh`).

  setp-half.py            compare with the spec and the recorded results; exit status 1 on a difference
  setp-half.py --record   print what the device gives beside what the section says
  setp-half.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import math, os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["f16", "f16x2", "bf16", "bf16x2"]
CMPS = ["eq", "ne", "lt", "le", "gt", "ge", "equ", "neu", "ltu", "leu", "gtu", "geu", "num", "nan"]


def packed(t): return t.endswith("x2")
def brain(t): return t.startswith("bf")
def width(t): return 32 if packed(t) else 16


def r(v): return ("reg", v)           # a register loaded with these bits
def c(v): return ("int", v)           # an integer constant, as the third source


def case(cmp, t, a, b, ftz=False, op=None, cc=None, dst=None, guard=None, regs=None,
         wider=False, same_src=False):
    """One instruction: `setp.cmp{.op}{.ftz}.t dst, a, b{, cc}`.

    `a` and `b` are the bits of the whole register (two elements side by side for a packed
    type, element 0 low). `dst` is `p` (one destination), `pq` (the pair `%p|%q`), `p_`,
    `_q`, `_` (the bit bucket alone) or `same` (`%p|%p`); by default `p` for a scalar type
    and `pq` for a packed one. `cc` is `("preg", v)`, a register that holds `v`;
    `("not", v)`, its complement; `("p", None)` or `("q", None)`, the destination itself; or
    a constant. `guard` is None, True, False, `"!true"` (`@!` of a predicate that is false)
    or `"!false"`. `regs` are the declared types of the registers of `a` and `b`: a type,
    or `v2:T` / `v4:T` for a component of a vector register of element type `T`. `wider`
    marks a form that `ptxas` takes and the spec does not have (`STRICTER`). `same_src`:
    one register as both sources (`a` must equal `b`)."""
    if dst is None:
        dst = "pq" if packed(t) else "p"
    base = "b32" if packed(t) else ("f16" if t == "f16" else "b16")
    return {"cmp": cmp, "t": t, "a": a, "b": b, "ftz": ftz, "op": op, "c": cc, "dst": dst,
            "guard": guard, "regs": regs or (base, base), "wider": wider, "same_src": same_src}


# What the instruction reads.

def elements(t, v):
    """The elements of a source: `a[0:15]` and `a[16:31]` for a packed type."""
    return [v & 0xFFFF, v >> 16] if packed(t) else [v]


def subnormal(t, e):
    if brain(t):
        return (e >> 7) & 0xFF == 0 and e & 0x7F != 0
    return (e >> 10) & 0x1F == 0 and e & 0x3FF != 0


def value(t, e, ftz):
    """The value an element stands for; with `.ftz` a subnormal number is a zero of its
    sign ("flushes subnormal inputs to sign-preserving zero")."""
    if ftz and subnormal(t, e):
        return -0.0 if e >> 15 else 0.0
    if brain(t):
        return struct.unpack("<f", struct.pack("<I", e << 16))[0]
    return struct.unpack("<e", struct.pack("<H", e))[0]


def compare(cmp, x, y):
    """The comparison, as the Floating Point Notes say. With a NaN among the operands an
    ordered comparison is false ("If either operand is NaN, the result is False"), an
    unordered one true, `num` false and `nan` true. Python's comparisons of floats are IEEE
    754's: `-0.0 == 0.0`, and every comparison with a NaN but `!=` is false."""
    nan = math.isnan(x) or math.isnan(y)
    base = {"eq": lambda: x == y, "ne": lambda: x != y, "lt": lambda: x < y, "le": lambda: x <= y,
            "gt": lambda: x > y, "ge": lambda: x >= y}
    if cmp in base:
        return False if nan else base[cmp]()
    if cmp in ("equ", "neu", "ltu", "leu", "gtu", "geu"):
        return True if nan else base[cmp[:2]]()
    return (not nan) if cmp == "num" else nan


def holds(k):
    """`t`, or `t[0]` and `t[1]`."""
    t = k["t"]
    return [compare(k["cmp"], value(t, x, k["ftz"]), value(t, y, k["ftz"]))
            for x, y in zip(elements(t, k["a"][1]), elements(t, k["b"][1]))]


def c_value(k):
    """`c` as a predicate, by the spec: a register's value, its complement, or a constant,
    which is true if it is not zero (4.5.3). A destination as `c` is read before the
    instruction writes it."""
    kind, v = k["c"]
    if kind == "preg":
        return bool(v)
    if kind == "not":
        return not v
    if kind in ("p", "q"):
        return bool(before(k)[0 if kind == "p" else 1])
    return v != 0


def result(k):
    """What the section gives for `p` and, for a packed type, `q`: `BoolOp(t[i], c)`, or
    `t[i]` without a Boolean operator. For a scalar type the second is None. For one
    destination of a packed type (`wider`) `p` is read as the first."""
    ts = holds(k)
    if k["op"]:
        f = {"and": lambda x, y: x and y, "or": lambda x, y: x or y, "xor": lambda x, y: x != y}[k["op"]]
        cv = c_value(k)
        ts = [f(x, cv) for x in ts]
    return int(ts[0]), (int(ts[1]) if len(ts) > 1 else None)


def before(k):
    """What `%p` and `%q` hold before the instruction: the complement of what the section
    gives for each, and 1 for `%q` where the form has no second result. (Where `c` is one of
    them, the complement of the bare comparison, `t[0]` or `t[1]`.)"""
    ts = holds(k)
    if k["c"] and k["c"][0] in ("p", "q"):
        return int(not ts[0]), int(not ts[-1]) if len(ts) > 1 else 1
    p, q = result(k)
    return 1 - p, (1 - q if q is not None else 1)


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
    wp = k["dst"] in ("p", "pq", "p_")
    wq = k["dst"] in ("pq", "_q")
    return (p if wp else p0), (q if wq else q0)


def name(k):
    t = k["t"]
    mods = k["cmp"] + (f".{k['op']}" if k["op"] else "") + (".ftz" if k["ftz"] else "") + f".{t}"
    s = f"setp.{mods} {k['a'][1]:#x} {k['b'][1]:#x}"
    if k["op"]:
        kind, v = k["c"]
        s += " c " + {"preg": lambda: f"reg {v}", "not": lambda: f"!reg {v}", "p": lambda: "p itself",
                      "q": lambda: "q itself"}.get(kind, lambda: f"const {v:#x}" if v >= 0 else f"const -{-v:#x}")()
    s += {"p": " to p", "pq": " to p|q", "p_": " to p|_", "_q": " to _|q", "_": " to _",
          "same": " to p|p"}[k["dst"]]
    s += {None: "", True: " under a true guard", False: " under a false guard",
          "!true": " under a negated true guard", "!false": " under a negated false guard"}[k["guard"]]
    base = case(k["cmp"], t, k["a"], k["b"])["regs"]
    if k["regs"] != base:
        s += " with registers " + ", ".join("." + x for x in k["regs"])
    if k["same_src"]:
        s += " from one register"
    if k["wider"]:
        s += " (not PTX for the spec; ptxas takes it)"
    return s


# The cases.

F16 = [0x0000, 0x8000, 0x3C00, 0xBC00, 0x4000, 0x0001, 0x03FF, 0x8001, 0x83FF, 0x0400, 0x8400,
       0x7BFF, 0xFBFF, 0x7C00, 0xFC00, 0x7E00, 0x7C01, 0xFE00, 0xFC01]
BF16 = [0x0000, 0x8000, 0x3F80, 0xBF80, 0x4000, 0x0001, 0x007F, 0x8001, 0x807F, 0x0080, 0x8080,
        0x7F7F, 0xFF7F, 0x7F80, 0xFF80, 0x7FC0, 0x7F81, 0xFFC0, 0xFF81]


def edges(t): return BF16 if brain(t) else F16


def pairs(t): return [(x, y) for x in edges(t) for y in edges(t)]


def pair1(t, i):
    """The pair of element 1 beside pair `i` in element 0: `7 i + 3` modulo 361, which
    takes each of the 361 pairs once as `i` does."""
    ps = pairs(t)
    return ps[(7 * i + 3) % len(ps)]


def pack(x0, x1): return x0 | (x1 << 16)


def ftzs(t): return [False] if brain(t) else [False, True]


CASES = []
# Every comparison with every type, every pair of edges (in each element of a packed type).
for t in TYPES:
    for cmp in CMPS:
        for ftz in ftzs(t):
            for i, (x, y) in enumerate(pairs(t)):
                if packed(t):
                    x1, y1 = pair1(t, i)
                    CASES.append(case(cmp, t, r(pack(x, x1)), r(pack(y, y1)), ftz=ftz))
                else:
                    CASES.append(case(cmp, t, r(x), r(y), ftz=ftz))

ONE = {"f16": 0x3C00, "bf16": 0x3F80}
TWO = 0x4000
SUB = 0x0001          # the smallest subnormal number of both formats
QNAN = {"f16": 0x7E00, "bf16": 0x7FC0}


def scalar(t): return t[:-2] if packed(t) else t


# The Boolean operators: comparisons that hold and that do not, with each kind of `c`. For a
# packed type the two elements differ (`lt` of (1, 2) holds and of (2, 1) does not).
def bool_sources(t):
    one = ONE[scalar(t)]
    if packed(t):
        return [("lt", r(pack(one, TWO)), r(pack(TWO, one)), False),
                ("gt", r(pack(SUB, SUB)), r(pack(0, 0x8000)), True),
                ("equ", r(pack(QNAN[scalar(t)], one)), r(pack(one, TWO)), False)]
    return [("lt", r(one), r(TWO), False), ("lt", r(TWO), r(one), False),
            ("gt", r(SUB), r(0), True), ("nan", r(one), r(QNAN[t]), False)]


for op in ("and", "or", "xor"):
    for t in TYPES:
        for (cmp, a, b, ftz) in bool_sources(t):
            if ftz and brain(t):
                ftz = False
            for cc in (("preg", 0), ("preg", 1), ("not", 0), ("not", 1)):
                CASES.append(case(cmp, t, a, b, ftz=ftz, op=op, cc=cc))
            for cc in ((("p", None), ("q", None)) if packed(t) else (("p", None),)):
                CASES.append(case(cmp, t, a, b, ftz=ftz, op=op, cc=cc))
            if packed(t):
                for dst in ("p_", "_q"):
                    CASES.append(case(cmp, t, a, b, ftz=ftz, op=op, cc=("preg", 1), dst=dst))
            CASES.append(case(cmp, t, a, b, ftz=ftz, op=op, cc=("preg", 1), dst="_"))
    # Constants as `c`: those of `scripts/probes/pred-const.ptx`, where they decide `p`: with
    # `.and` where the comparison holds, with `.or` where it does not. `ptxas` takes no
    # constant `c` with `.bf16` and `.bf16x2` ("Arguments mismatch"), so these are of the
    # `.f16` types only.
    PRED = [0, 1, 2, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x100000001, 0x200000000,
            0x8000000000000000, -1, -0x100000000, 0xFFFFFFFF00000000]
    for t in ("f16", "f16x2"):
        one = ONE[scalar(t)]
        a, b = (one, TWO) if op != "or" else (TWO, one)
        if packed(t):
            a, b = pack(a, a), pack(b, b)
        for v in PRED:
            CASES.append(case("lt", t, r(a), r(b), op=op, cc=c(v)))

# The destinations, under guards.
for t in TYPES:
    one = ONE[scalar(t)]
    srcs = ([("lt", pack(one, TWO), pack(TWO, one)), ("ltu", pack(QNAN[scalar(t)], TWO), pack(one, one))]
            if packed(t) else [("lt", one, TWO), ("lt", TWO, one), ("ltu", 0x7C01 if t == "f16" else 0x7F81, one)])
    for (cmp, a, b) in srcs:
        # (one destination of a scalar type and the pair of a packed one, without a guard,
        # are among the edges above)
        dsts = ("p_", "_q", "_") if packed(t) else ("_",)
        for dst in dsts:
            CASES.append(case(cmp, t, r(a), r(b), dst=dst))
        for g in (True, False, "!true", "!false"):
            for dst in (("pq", "p_") if packed(t) else ("p",)):
                CASES.append(case(cmp, t, r(a), r(b), dst=dst, guard=g))
            CASES.append(case(cmp, t, r(a), r(b), op="xor", cc=("preg", 1), guard=g))

# The register types the section gives, components of vector registers, one register as
# both sources.
REGS = {"f16": [("b16", "b16"), ("f16", "b16"), ("b16", "f16"), ("v2:f16", "v2:f16"),
                ("v2:b16", "f16"), ("v4:b16", "v4:b16"), ("v4:f16", "v2:b16")],
        "bf16": [("v2:b16", "v2:b16"), ("v4:b16", "b16")],
        "f16x2": [("v2:b32", "v2:b32"), ("v4:b32", "b32")],
        "bf16x2": [("v2:b32", "v2:b32"), ("b32", "v4:b32")]}
for t, regss in REGS.items():
    es = edges(t)
    for regs in regss:
        for cmp in ("eq", "lt", "gtu", "nan"):
            for ftz in ftzs(t):
                for i, (x, y) in enumerate([(es[2], es[4]), (es[4], es[2]), (es[5], es[0]), (es[15], es[2])]):
                    if packed(t):
                        x1, y1 = pair1(t, 11 * i + 5)
                        CASES.append(case(cmp, t, r(pack(x, x1)), r(pack(y, y1)), ftz=ftz, regs=regs))
                    else:
                        CASES.append(case(cmp, t, r(x), r(y), ftz=ftz, regs=regs))
for t in TYPES:
    for cmp in ("eq", "ne", "le", "equ", "num", "nan"):
        for ftz in ftzs(t):
            for x in edges(t)[::2]:
                v = pack(x, edges(t)[-1 - edges(t).index(x)]) if packed(t) else x
                CASES.append(case(cmp, t, r(v), r(v), ftz=ftz, same_src=True))

# What `ptxas` takes and the section does not have (`wider`): the reading is that of the
# rest of the half-precision group for an `.f16x2` register (its bits, as a `.b32` one's),
# and for one destination of a packed type `p` the first result, `BoolOp(t[0], c)`, the
# bit bucket alone writing nothing.
for regs in (("f16x2", "f16x2"), ("v2:f16x2", "b32"), ("b32", "v2:f16x2")):
    for (x, y) in [(0x3C004000, 0x40003C00), (0x7E000001, 0x7E000000)]:
        CASES.append(case("lt", "f16x2", r(x), r(y), regs=regs, wider=True))
        CASES.append(case("gt", "f16x2", r(x), r(y), ftz=True, regs=regs, wider=True))
for t in ("f16x2", "bf16x2"):
    one = ONE[scalar(t)]
    for (a, b) in [(pack(one, TWO), pack(TWO, one)), (pack(TWO, one), pack(one, TWO))]:
        CASES.append(case("lt", t, r(a), r(b), dst="p", wider=True))
        CASES.append(case("lt", t, r(a), r(b), op="or", cc=("preg", 0), dst="p", wider=True))
        CASES.append(case("lt", t, r(a), r(b), dst="_", wider=True))

# The same register as both destinations: not defined, recorded.
for t in ("f16x2", "bf16x2"):
    one = ONE[scalar(t)]
    for (a, b) in [(pack(one, TWO), pack(TWO, one)), (pack(TWO, one), pack(one, TWO)),
                   (pack(one, one), pack(TWO, TWO))]:
        CASES.append(case("lt", t, r(a), r(b), dst="same"))
        CASES.append(case("lt", t, r(a), r(b), op="xor", cc=("preg", 1), dst="same"))

# The examples of the section: `setp.lt.and.f16x2 p|q,a,b,r;`, `@q setp.eq.f16 p,i,n;`,
# `setp.gt.or.bf16x2 u|v,c,d,s;`, `@q setp.eq.bf16 u,j,m;`.
CASES += [case("lt", "f16x2", r(0x3C00BC00), r(0x40000000), op="and", cc=("preg", 1)),
          case("eq", "f16", r(0x3C00), r(0x3C00), guard=True),
          case("eq", "f16", r(0x3C00), r(0x3C00), guard=False),
          case("gt", "bf16x2", r(0x3F80BF80), r(0x40000000), op="or", cc=("preg", 0)),
          case("eq", "bf16", r(0x3F80), r(0x4000), guard=True),
          case("eq", "bf16", r(0x3F80), r(0x4000), guard=False)]

# name -> ((p, q) the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D4, as with `setp` (9.7.7.2): the third source is cut to 32 bits before it is read as
    # a predicate, so a constant that is not zero and whose low 32 bits are zero is read as
    # false. For `.f16` `%q` is not a destination and keeps its value (1).
    'setp.lt.and.f16 0x3c00 0x4000 c const 0x100000000 to p': ((0, 1), "D4"),
    'setp.lt.and.f16 0x3c00 0x4000 c const 0x200000000 to p': ((0, 1), "D4"),
    'setp.lt.and.f16 0x3c00 0x4000 c const 0x8000000000000000 to p': ((0, 1), "D4"),
    'setp.lt.and.f16 0x3c00 0x4000 c const -0x100000000 to p': ((0, 1), "D4"),
    'setp.lt.and.f16 0x3c00 0x4000 c const 0xffffffff00000000 to p': ((0, 1), "D4"),
    'setp.lt.and.f16x2 0x3c003c00 0x40004000 c const 0x100000000 to p|q': ((0, 0), "D4"),
    'setp.lt.and.f16x2 0x3c003c00 0x40004000 c const 0x200000000 to p|q': ((0, 0), "D4"),
    'setp.lt.and.f16x2 0x3c003c00 0x40004000 c const 0x8000000000000000 to p|q': ((0, 0), "D4"),
    'setp.lt.and.f16x2 0x3c003c00 0x40004000 c const -0x100000000 to p|q': ((0, 0), "D4"),
    'setp.lt.and.f16x2 0x3c003c00 0x40004000 c const 0xffffffff00000000 to p|q': ((0, 0), "D4"),
    'setp.lt.or.f16 0x4000 0x3c00 c const 0x100000000 to p': ((0, 1), "D4"),
    'setp.lt.or.f16 0x4000 0x3c00 c const 0x200000000 to p': ((0, 1), "D4"),
    'setp.lt.or.f16 0x4000 0x3c00 c const 0x8000000000000000 to p': ((0, 1), "D4"),
    'setp.lt.or.f16 0x4000 0x3c00 c const -0x100000000 to p': ((0, 1), "D4"),
    'setp.lt.or.f16 0x4000 0x3c00 c const 0xffffffff00000000 to p': ((0, 1), "D4"),
    'setp.lt.or.f16x2 0x40004000 0x3c003c00 c const 0x100000000 to p|q': ((0, 0), "D4"),
    'setp.lt.or.f16x2 0x40004000 0x3c003c00 c const 0x200000000 to p|q': ((0, 0), "D4"),
    'setp.lt.or.f16x2 0x40004000 0x3c003c00 c const 0x8000000000000000 to p|q': ((0, 0), "D4"),
    'setp.lt.or.f16x2 0x40004000 0x3c003c00 c const -0x100000000 to p|q': ((0, 0), "D4"),
    'setp.lt.or.f16x2 0x40004000 0x3c003c00 c const 0xffffffff00000000 to p|q': ((0, 0), "D4"),
    'setp.lt.xor.f16 0x3c00 0x4000 c const 0x100000000 to p': ((1, 1), "D4"),
    'setp.lt.xor.f16 0x3c00 0x4000 c const 0x200000000 to p': ((1, 1), "D4"),
    'setp.lt.xor.f16 0x3c00 0x4000 c const 0x8000000000000000 to p': ((1, 1), "D4"),
    'setp.lt.xor.f16 0x3c00 0x4000 c const -0x100000000 to p': ((1, 1), "D4"),
    'setp.lt.xor.f16 0x3c00 0x4000 c const 0xffffffff00000000 to p': ((1, 1), "D4"),
    'setp.lt.xor.f16x2 0x3c003c00 0x40004000 c const 0x100000000 to p|q': ((1, 1), "D4"),
    'setp.lt.xor.f16x2 0x3c003c00 0x40004000 c const 0x200000000 to p|q': ((1, 1), "D4"),
    'setp.lt.xor.f16x2 0x3c003c00 0x40004000 c const 0x8000000000000000 to p|q': ((1, 1), "D4"),
    'setp.lt.xor.f16x2 0x3c003c00 0x40004000 c const -0x100000000 to p|q': ((1, 1), "D4"),
    'setp.lt.xor.f16x2 0x3c003c00 0x40004000 c const 0xffffffff00000000 to p|q': ((1, 1), "D4"),
}

# name -> (p, q) the device gives where the section does not say: `p|p`. The model does
# not define this form, whatever the operands, also where the two results are equal. The
# device gives `%p` the first result, `BoolOp(t[0], c)` or `t[0]`, as `setp` does
# (9.7.7.2); `%q`, which the instruction does not name, keeps its value (1).
SAME = {
    'setp.lt.f16x2 0x40003c00 0x3c004000 to p|p': (1, 1),
    'setp.lt.xor.f16x2 0x40003c00 0x3c004000 c reg 1 to p|p': (0, 1),
    'setp.lt.f16x2 0x3c004000 0x40003c00 to p|p': (0, 1),
    'setp.lt.xor.f16x2 0x3c004000 0x40003c00 c reg 1 to p|p': (1, 1),
    'setp.lt.f16x2 0x3c003c00 0x40004000 to p|p': (1, 1),
    'setp.lt.xor.f16x2 0x3c003c00 0x40004000 c reg 1 to p|p': (0, 1),
    'setp.lt.bf16x2 0x40003f80 0x3f804000 to p|p': (1, 1),
    'setp.lt.xor.bf16x2 0x40003f80 0x3f804000 c reg 1 to p|p': (0, 1),
    'setp.lt.bf16x2 0x3f804000 0x40003f80 to p|p': (0, 1),
    'setp.lt.xor.bf16x2 0x3f804000 0x40003f80 c reg 1 to p|p': (1, 1),
    'setp.lt.bf16x2 0x3f803f80 0x40004000 to p|p': (1, 1),
    'setp.lt.xor.bf16x2 0x3f803f80 0x40004000 c reg 1 to p|p': (0, 1),
}


def regdecl(x):
    """The register type of a source type of `regs`, and the vector size."""
    if ":" in x:
        v, et = x.split(":")
        return et, v
    return x, None


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: `%p` and `%q` after the case."""
    scal = sorted({regdecl(x)[0] for k in cases for x in k["regs"] if regdecl(x)[1] is None})
    vecs = sorted({regdecl(x) for k in cases for x in k["regs"] if regdecl(x)[1] is not None})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %w; .reg .pred %p, %q, %c, %gt, %gf;",
             " .reg .b16 %t16; .reg .b32 %t32;"]
    for t in scal:
        lines.append(f" .reg .{t} %a_{t}, %b_{t};")
    for et, v in vecs:
        lines.append(f" .reg .{v} .{et} %{v}a_{et}, %{v}b_{et};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %gt, %one, 1;", " setp.eq.u32 %gf, %one, 0;"]
    body = []

    def load_pred(reg, v):
        body.append(f" ld.global.u32 %w, [%buf+{8 * len(mem)}]; setp.ne.u32 {reg}, %w, 0;")
        mem.append(v)

    for i, k in enumerate(cases):
        t = k["t"]
        w = width(t)
        p0, q0 = before(k) if k["dst"] != "same" else (0, 1)
        load_pred("%p", p0)
        load_pred("%q", q0)
        ops = []
        for which, o, rt in (("a", k["a"], k["regs"][0]), ("b", k["b"], k["regs"][1])):
            if k["same_src"] and which == "b":
                ops.append(ops[0])
                continue
            et, v = regdecl(rt)
            body.append(f" ld.global.b{w} %t{w}, [%buf+{8 * len(mem)}];")
            mem.append(o[1])
            if v is None:
                reg = f"%{which}_{et}"
            else:
                comp = {("v2", "a"): "x", ("v2", "b"): "y", ("v4", "a"): "z", ("v4", "b"): "w"}[(v, which)]
                reg = f"%{v}{which}_{et}.{comp}"
            body.append(f" mov.b{w} {reg}, %t{w};")
            ops.append(reg)
        if k["op"]:
            kind, v = k["c"]
            if kind in ("preg", "not"):
                load_pred("%c", v)
                ops.append("%c" if kind == "preg" else "!%c")
            elif kind in ("p", "q"):
                ops.append(f"%{kind}")
            else:
                ops.append(f"{v:#x}" if v >= 0 else f"-{-v:#x}")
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
    src, image = os.path.join(TMP, "setp-half.ptx"), os.path.join(TMP, "setp-half.o")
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
