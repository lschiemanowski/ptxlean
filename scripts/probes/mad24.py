#!/usr/bin/env python3
"""`mad24` on the device (PTX ISA 9.7.1.7).

```
mad24.mode.type  d, a, b, c;      .mode = { .hi, .lo }
mad24.hi.sat.s32 d, a, b, c;      .type = { .u32, .s32 }
```

"Compute the product of two 24-bit integer values held in 32-bit source registers, and add
a third, 32-bit value to either the high or low 32-bits of the 48-bit result": `t = a * b`,
`d = t<47..16> + c` for `.hi`, `d = t<31..0> + c` for `.lo`; `.sat` "limits result of
32-bit signed addition to MININT..MAXINT (no overflow). Applies only to .s32 type in .hi
mode." This runs `mad24` on the local GPU, the module assembled by `ptxas -O0`, which is
the toolchain the model is of, and compares every result with the section as read here, in
Python, and not with the model.

**Which operands the section gives a result for.** `a` and `b` hold 24-bit integer values
of the type, as for `mul24` (9.7.1.6, `scripts/probes/mul24.py`): for `.u32` a number
0..2^24-1, whose bits 31..24 are 0; for `.s32` a number -2^23..2^23-1, whose bits 31..24
are copies of the bit 23. `c` is any 32-bit value. For those the reference is the exact
product of `a` and `b` as 48 bits, two's complement for `.s32`, its bits 47..16 or 31..0,
plus `c` modulo 2^32; with `.sat` the part and `c` are added as signed 32-bit numbers and
the sum is limited to -2^31..2^31-1. Those cases are checked. A case executed with `a` or
`b` not a 24-bit value of the type (`beyond`) is an observation: it is printed with what
the device gives and what the reading the device was seen to follow for `mul24` gives (bits
23..0 of `a` and `b` as numbers of the type), and nothing is asserted of it; the model does
not define those cases (`Mad24.exec`, `Mul24.constant24`). An instruction under a guard
that does not hold is not executed and shows nothing of how a source is read: such a case
is checked (the destination keeps its value) whatever its sources, and is no observation.

What the device gives for the cases in which the instruction is executed and whose form the
model defines is written into `Tests/Instructions/Mad24Vectors.lean`
(`scripts/probes/mad24-vectors.py`).

The cases, for each of the five forms (`.hi` and `.lo` by `.u32` and `.s32`, and
`.hi.sat.s32`), from registers unless said:

* every pair of the sixteen 24-bit values of `edges(t)` as `a` and `b` (as for `mul24`),
  with `c` going round the sixteen values of `CEDGES`; for `.hi.sat.s32` every pair with
  every one of them as `c`;
* the edges of the sum (`targets`): the pairs of 24-bit values whose part of the product (as
  a number of the type) is the largest and the smallest of all pairs (`EXTREMA`), each with `c` at both ends of the
  range of the type and with the `c` that puts the sum at either bound of the range of the
  type and one past it, on both sides;
* each of eight values that are not 24-bit values of the type (`wides(t)`) with each of the
  sixteen as `a` and as `b`, and every pair of the eight;
* 64 random triples with 24-bit `a` and `b`, and 64 random triples of 32-bit values
  (`random.Random` with the seed 9717);
* each of the edges of the sum above with constants in every combination of positions:
  `a`, `b`, `c`, `a` and `b`, `a` and `c`, `b` and `c`, all three;
* constants as `c` in other spellings (`2147483648`, `-2147483648`, `-1`, `2^32 + 5`,
  `WARP_SZ`), and as `a` and `b` that are not 24-bit values (`2^24`, `-2^23 - 1`,
  `2^32 - 1`);
* registers of the three types of the size (`.u32`, `.s32`, `.b32`) as each source and as
  the destination;
* a guard that holds and one that does not; a component of a `.v2` register as destination,
  the first and the second, with a guard and without, and for `.hi.sat.s32` at sums above
  the range, below it and within it, of a `.v2` and of a `.v4` register; each component of
  a `.v2` and of a `.v4` register as `a`, as `b` and as `c` (the units of `bfe` and `bfi`
  found faults of the device there, `docs/deviations.md`, D20 and D26); the destination as
  each source; one register as `a` and `b`;
* a source written just before the instruction by an `add` with a constant, by a `mad24`
  with constants, and by a `mad24.hi.sat.s32` (`CHAINS`), where the assembler might fold
  the two (D10 is such a folding of `add` and `add.sat`).

The last line `main` prints is the counts: the cases, those checked against the section
(and of them those with a source beyond 24 bits under a guard that does not hold), and
those executed with a source beyond 24 bits and observed, and how many of them follow the
reading above. A register operand is loaded from memory, and a component through a scalar
register and a `mov`, so that the assembler does not know its value; a constant it knows,
and with `-O3` it may fold the instruction.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (RTX 5090, CUDA 13.2) and the entry of `docs/deviations.md`, and
the toolchains (`-O0`, `-O3`) it was seen with. Such a case is `ok` as long as the device
gives what was recorded, and fails when a later toolkit changes it.

  mad24.py            compare; exit status 1 on a difference
  mad24.py --record   print what the device gives beside the reference
  mad24.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

# The five forms: (mode, type, sat).
FORMS = [("hi", "u32", False), ("hi", "s32", False), ("lo", "u32", False),
         ("lo", "s32", False), ("hi", "s32", True)]
M32 = 2**32 - 1


def r(v): return ("reg", v & M32)
def c(v): return ("int", v)          # an integer constant, written in decimal
def comp(n, i, v): return ("creg", v & M32, n, "xyzw"[i])   # component i of a .vn register
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def pre(kind, u, k1, k2=None):
    """A register written just before the instruction: `add.u32 x, u, K1` (`add`),
    `mad24.hi.s32 x, K1, K2, u` (`mad24hi`), `mad24.hi.sat.s32 x, K1, K2, u` (`mad24sat`),
    or `mad24.lo.s32 x, u, K1, K2` (`mad24lo`), with `u` a register loaded from memory and
    `K1`, `K2` constants. Its value as the section gives it."""
    if kind == "add":
        v = u + k1
    elif kind == "mad24hi":
        v = part("hi", "s32", k1, k2) + u
    elif kind == "mad24sat":
        v = satsum(part("hi", "s32", k1, k2), u)
    else:
        v = part("lo", "s32", u, k1) + k2
    return ("pre", v & M32, kind, u & M32, k1, k2)


def case(mode, t, sat, a, b, cc, dst="reg", guard=None, regs=None):
    """One instruction: `mad24.mode{.sat}.t dst, a, b, c`. `dst` is a register (`reg`), the
    second component of a `.v2` register (`comp`), its first component (`first`), a
    component of a `.v4` register (`v4x` .. `v4w`), or the register of `a`, `b` or `c`
    (`same_a`, `same_b`, `same_c`). `b` may be `"a"`: the register of `a`. `guard` is None,
    True or False. `regs` are the types of the registers of `dst`, `a`, `b` and `c`."""
    return {"mode": mode, "t": t, "sat": sat, "a": a, "b": b, "c": cc, "dst": dst,
            "guard": guard, "regs": regs or (t, t, t, t)}


def bits(o):
    """A source as 32 bits: a register's, or the low 32 bits of an integer constant
    ("converted to the appropriate size", 4.5.1)."""
    return o[1] & M32


def signed(v):
    v &= M32
    return v - 2**32 if v >= 2**31 else v


def low24(t, v):
    """The number the bits 23..0 of `v` are, signed for `.s32`."""
    v &= 0xFFFFFF
    return v - 2**24 if t == "s32" and v >= 2**23 else v


def is24(t, v):
    """`v` is a 24-bit integer value of the type: its bits are those of `low24`."""
    return (low24(t, v) & M32) == (v & M32)


def part(mode, t, x, y):
    """The part of the 48-bit product of the 24 bits of `x` and `y` the mode keeps."""
    full = (low24(t, x) * low24(t, y)) & (2**48 - 1)
    return (full >> 16) & M32 if mode == "hi" else full & M32


def satsum(p, z):
    """`.sat`: the two as signed 32-bit numbers, added, limited to -2^31..2^31-1."""
    return max(-2**31, min(2**31 - 1, signed(p) + signed(z))) & M32


def srcs(k):
    return [k["a"], k["a"] if k["b"] == "a" else k["b"], k["c"]]


def beyond(k):
    """`a` or `b` is not a 24-bit value of the type: the section does not say."""
    return not all(is24(k["t"], bits(o)) for o in srcs(k)[:2])


def text(o):
    kind, v = o[0], o[1]
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def mods(k):
    return f"{k['mode']}{'.sat' if k['sat'] else ''}.{k['t']}"


def name(k):
    def op(o):
        if o == "a":
            return "itself"
        if o[0] == "reg":
            return f"{bits(o):#x}"
        if o[0] == "creg":
            return f"{bits(o):#x} in .v{o[2]}.{o[3]}"
        if o[0] == "pre":
            _, v, kind, u, k1, k2 = o
            how = {"add": f"add {u:#x} + {k1}", "mad24hi": f"mad24.hi.s32 {k1}, {k2}, {u:#x}",
                   "mad24sat": f"mad24.hi.sat.s32 {k1}, {k2}, {u:#x}",
                   "mad24lo": f"mad24.lo.s32 {u:#x}, {k1}, {k2}"}[kind]
            return f"{v:#x} from {how}"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "v4x": " to .v4.x", "v4y": " to .v4.y", "v4z": " to .v4.z", "v4w": " to .v4.w",
             "same_a": " to a", "same_b": " to b", "same_c": " to c"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    t = k["t"]
    types = "" if k["regs"] == (t, t, t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"mad24.{mods(k)} {op(k['a'])} by {op(k['b'])} plus {op(k['c'])}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A, 0x11111111
COMPS = ("comp", "first", "v4x", "v4y", "v4z", "v4w")


def before(k):
    if k["dst"].startswith("same_"):
        return bits(srcs(k)["abc".index(k["dst"][-1])])
    return BEFORE


def reference(k):
    """The result: the section's where `a` and `b` are 24-bit values; beyond them the
    reading the device was seen to follow for `mul24`, bits 23..0 as a number of the
    type."""
    if k["guard"] is False:
        return before(k)
    x, y, z = (bits(o) for o in srcs(k))
    p = part(k["mode"], k["t"], x, y)
    return satsum(p, z) if k["sat"] else (p + z) & M32


def values(t, vs):
    """The 24 bits as a register of the type holds the value: sign-extended for `.s32`."""
    return list(dict.fromkeys(low24(t, v) & M32 for v in vs))


def edges(t):
    return values(t, [0, 1, 2, 3, 2**12 - 1, 2**12, 2**12 + 1, 2**23 - 1, 2**23, 2**23 + 1,
                      2**24 - 1, 2**24 - 2, 0xAAAAAA, 0x555555, 0xCAFEF0, 0xABCDEF])


# Values of `c`: the ends of the ranges of `.u32` and `.s32`, and the `c` that puts the
# largest high part of `.s32` (2^30) at 2^31 - 1 and one past it, and the smallest
# (-2^30 + 2^7) at -2^31 and one past it.
CEDGES = [0, 1, 2, 3, 0x7FFFFFFF, 0x80000000, 0x80000001, 0x7FFFFFFE, 0xFFFFFFFF,
          0xFFFFFFFE, 0x3FFFFFFF, 0x40000000, 0xBFFFFF80, 0xBFFFFF7F, 0x12345678, 0xDEADBEEF]


def wides(t):
    """Registers that do not hold a 24-bit value of the type."""
    vs = [0x01000000, 0xFF000000, 0x80000000, 0xFFFFFFFF, 0xFF7FFFFF, 0x7FFFFFFF,
          0x12345678, 0xDEADBEEF] if t == "u32" else \
         [0x00800000, 0x00FFFFFF, 0x01000000, 0xFF7FFFFF, 0x80000000, 0x7FFFFFFF,
          0x12345678, 0xDEADBEEF]
    assert not any(is24(t, v) for v in vs)
    return vs


def number(t, v):
    return signed(v) if t == "s32" else v & M32


# The pairs of 24-bit values whose part of the product is the largest and the smallest of
# all 2^48 pairs, as a number of the type, found by a search over every `a` and the `b` that
# gives a wanted low part (`a` times the inverse of its odd part modulo 2^32): for `.hi` the
# products at the ends, for `.lo.u32` `257 * 16711935 = 2^32 - 1`, for `.lo.s32`
# `1961 * -5475481`, whose low 32 bits are `0x7fffffff`, and `256 * -2^23 = -2^31`. The
# extreme parts are checked when the cases are made (`targets`).
EXTREMA = {
    ("hi", "u32"): (((0xFFFFFF, 0xFFFFFF), 0xFFFFFE00), ((0, 0), 0)),
    ("hi", "s32"): (((-2**23, -2**23), 2**30), ((2**23 - 1, -2**23), -2**30 + 2**7)),
    ("lo", "u32"): (((257, 16711935), M32), ((0, 0), 0)),
    ("lo", "s32"): (((1961, -5475481), 2**31 - 1), ((256, -2**23), -2**31)),
}


def targets(mode, t, sat):
    """The edges of the sum: `(a, b, c)` with `a` and `b` the pair whose part is the largest
    and the smallest of the form as a number of the type (`EXTREMA`), and `c` each end of the
    range of the type, and the `c` that puts the sum at either bound of the range and one past
    it."""
    lo, hi = (-2**31, 2**31 - 1) if t == "s32" else (0, M32)
    out = []
    for (x, y), p in EXTREMA[(mode, t)]:
        x, y = x & M32, y & M32
        assert number(t, part(mode, t, x, y)) == p
        for z in (lo, hi, hi - p, hi - p + 1, lo - p, lo - p - 1):
            out.append((x, y, z & M32))
    return list(dict.fromkeys(out))


def constant(t, v):
    """A 32-bit value as a constant of the type, written in decimal: negative where `.s32`
    reads it so."""
    return c(signed(v) if t == "s32" else v & M32)


CASES = []
rng = random.Random(9717)
for mode, t, sat in FORMS:
    K = lambda a, b, cc, **kw: case(mode, t, sat, a, b, cc, **kw)
    E, W = edges(t), wides(t)
    for i, x in enumerate(E):
        for j, y in enumerate(E):
            for z in (CEDGES if sat else [CEDGES[(i + j) % 16]]):
                CASES.append(K(r(x), r(y), r(z)))
    T = targets(mode, t, sat)
    for x, y, z in T:
        for ca in (False, True):
            for cb in (False, True):
                for cz in (False, True):
                    CASES.append(K(constant(t, x) if ca else r(x), constant(t, y) if cb else r(y),
                                   constant("s32", z) if cz else r(z)))
    for n, w in enumerate(W):
        for x in E:
            CASES += [K(r(w), r(x), r(CEDGES[n])), K(r(x), r(w), r(CEDGES[n + 8]))]
        for w2 in W:
            CASES.append(K(r(w), r(w2), r(0x40000000)))
    for _ in range(64):
        x, y, z = rng.getrandbits(24), rng.getrandbits(24), rng.getrandbits(32)
        CASES.append(K(r(low24(t, x)), r(low24(t, y)), r(z)))
    for _ in range(64):
        CASES.append(K(r(rng.getrandbits(32)), r(rng.getrandbits(32)), r(rng.getrandbits(32))))
    # Constants as `c` in other spellings, and as `a` and `b` beyond 24 bits.
    x, y, _ = T[0]
    for k in (2**31, -2**31, 2**31 - 1, -1, 2**32 - 1, 2**32 + 5, -2**32 - 1):
        CASES += [K(r(x), r(y), c(k)), K(constant(t, x), constant(t, y), c(k))]
    CASES += [K(r(x), r(y), WARP), K(WARP, r(y), r(5)), K(r(x), WARP, c(-7))]
    for k in (2**24, -2**23 - 1, 2**32 - 1, 2**23 if t == "s32" else -1):
        CASES += [K(c(k), r(y), r(0x40000000)), K(r(x), c(k), r(0x40000000)),
                  K(c(k), c(k), c(2**31 - 1))]
    mid, neg = (0x123456, 0xABCDEF) if t == "u32" else (0x123456, 0xFFABCDEF)
    cz = 0x7FFFFF00
    for o in ("u32", "s32", "b32"):
        for d in ("u32", "s32", "b32"):
            if (d, o) != (t, t):
                CASES.append(K(r(neg), r(mid), r(cz), regs=(d, o, o, o)))
        if o != t:
            CASES += [K(r(neg), r(mid), r(cz), regs=(t, o, t, t)),
                      K(r(mid), r(neg), r(cz), regs=(t, t, o, t)),
                      K(r(neg), r(mid), r(cz), regs=(t, t, t, o))]
    CASES += [K(r(neg), r(mid), r(cz), guard=True), K(r(neg), r(mid), r(cz), guard=False),
              K(c(-3), c(7), c(9), guard=True), K(c(-3), c(7), c(9), guard=False),
              K(r(neg), r(mid), r(cz), dst="comp"), K(r(neg), r(mid), r(cz), dst="first"),
              K(r(neg), r(mid), r(cz), dst="comp", guard=True),
              K(r(neg), r(mid), r(cz), dst="comp", guard=False),
              K(r(neg), r(mid), r(cz), dst="first", guard=True),
              K(r(neg), r(mid), r(cz), dst="first", guard=False),
              K(r(neg), r(mid), r(cz), dst="v4w"),
              K(r(neg), "a", r(cz)), K(r(mid), "a", r(cz)),
              K(r(neg), r(mid), r(cz), dst="same_a"), K(r(neg), r(mid), r(cz), dst="same_b"),
              K(r(neg), r(mid), r(cz), dst="same_c"),
              K(r(neg), r(mid), r(cz), dst="same_c", guard=True),
              K(r(neg), r(mid), r(cz), dst="same_c", guard=False)]
    # A component of a vector register as destination at the edges of the sum: for `.sat`
    # above the range, below it and within it (`add.sat`, `sub.sat` and `mad.hi.sat.s32` do
    # not limit there, D2).
    for x, y, z in (T if sat else T[:2]):
        for dst in COMPS:
            CASES.append(K(r(x), r(y), r(z), dst=dst))
    # Each component of a `.v2` and a `.v4` register as `a`, `b` and `c`.
    for n in (2, 4):
        for i in range(n):
            CASES += [K(comp(n, i, neg), r(mid), r(cz)), K(r(neg), comp(n, i, mid), r(cz)),
                      K(r(neg), r(mid), comp(n, i, cz))]
    # A component beyond 24 bits, as `a` and as `b`.
    CASES += [K(comp(4, 3, 0xDEADBEEF), r(mid), r(cz)), K(r(neg), comp(2, 1, 0x80000000), r(cz))]

# A source written just before the instruction by an `add` with a constant or by a `mad24`
# with constants: where the assembler knows the constants of both it may fold the two (D10:
# an `add` with a constant before an `add.sat` with a constant). `u` is loaded from memory.
CHAINS = []
U, UN = 0x16CF561E, 0x96CF561E
PAIRS = [(-2**23, -2**23), (-2**23, 2**23 - 1), (1, 1), (-1, 1), (2**23 - 1, 2**23 - 1), (0, 0)]
for u in (U, UN):
    for k1 in (2**31, 16, 2**31 - 1, -16, 0x7FFFFFFF - U, 0x80000000 - U, -(U + 1)):
        x = pre("add", u, k1)
        for a, b in PAIRS:
            CHAINS += [case("hi", "s32", True, c(a), c(b), x), case("hi", "s32", True, r(a), c(b), x),
                       case("hi", "s32", False, c(a), c(b), x)]
        CHAINS += [case("lo", "u32", False, c(2**23 - 1), c(2**24 - 1), x),
                   case("lo", "s32", False, c(-2**23), c(3), x)]
    for a1, b1 in PAIRS[:4]:
        for kind in ("mad24hi", "mad24sat"):
            x = pre(kind, u, a1, b1)
            for a, b in PAIRS[:4]:
                CHAINS.append(case("hi", "s32", True, c(a), c(b), x))
            CHAINS.append(case("hi", "s32", False, c(-2**23), c(-2**23), x))
# A 24-bit `a` from an `add` with a constant and from a `mad24.lo`, `c` a constant.
for u, k1 in ((0x12345, 0x7FFFFF - 0x12345), (0x12345, 0xFF800000 - 0x12345), (0x12345, -0x12345)):
    x = pre("add", u, k1)
    for z in (2**31 - 1, -2**31, 0x3FFFFFFF, -0x40000081):
        CHAINS += [case("hi", "s32", True, x, c(-2**23), c(z)), case("hi", "s32", True, c(2**23 - 1), x, c(z))]
for u, k1, k2 in ((0x1000, 0x7FF, -1), (0x800, -0x1000, 0)):
    x = pre("mad24lo", u, k1, k2)
    for z in (2**31 - 1, -2**31):
        CHAINS.append(case("hi", "s32", True, x, c(-2**23), c(z)))
    for a, b in PAIRS[:3]:
        CHAINS.append(case("hi", "s32", True, c(a), c(b), x))
CASES += CHAINS

# The witness of the review: the smallest part of `.lo.s32`, `-2^31`, with `c` = -1.
CASES += [case("lo", "s32", False, c(-2**23), c(256), c(-1)), case("lo", "s32", False, r(-2**23), r(256), r(-1))]
# The example of the section: `mad24.lo.s32 d,a,b,c;`.
CASES += [case("lo", "s32", False, r(0xFF800001), r(0x7FFFFF), r(0x12345678))]

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md, the toolchains it was seen
# with); observed 2026-12-10.
BOTH, O3 = ("-O0", "-O3"), ("-O3",)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first.
    'mad24.hi.u32 0xabcdef by 0x123456 plus 0x7fffff00 to a component under a false guard': (0x11111111, "D1", BOTH),
    'mad24.hi.s32 0xffabcdef by 0x123456 plus 0x7fffff00 to a component under a false guard': (0x11111111, "D1", BOTH),
    'mad24.lo.u32 0xabcdef by 0x123456 plus 0x7fffff00 to a component under a false guard': (0x11111111, "D1", BOTH),
    'mad24.lo.s32 0xffabcdef by 0x123456 plus 0x7fffff00 to a component under a false guard': (0x11111111, "D1", BOTH),
    'mad24.hi.sat.s32 0xffabcdef by 0x123456 plus 0x7fffff00 to a component under a false guard': (0x11111111, "D1", BOTH),
    # D2: `mad24.hi.sat.s32` with a component of a vector register as destination, without a
    # guard: the sum is not limited, but cut to 32 bits.
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x7fffffff to a component': (0xbfffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x7fffffff to the first component': (0xbfffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x7fffffff to .v4.x': (0xbfffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x7fffffff to .v4.y': (0xbfffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x7fffffff to .v4.z': (0xbfffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x7fffffff to .v4.w': (0xbfffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x40000000 to a component': (0x80000000, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x40000000 to the first component': (0x80000000, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x40000000 to .v4.x': (0x80000000, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x40000000 to .v4.y': (0x80000000, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x40000000 to .v4.z': (0x80000000, "D2", BOTH),
    'mad24.hi.sat.s32 0xff800000 by 0xff800000 plus 0x40000000 to .v4.w': (0x80000000, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0x80000000 to a component': (0x40000080, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0x80000000 to the first component': (0x40000080, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0x80000000 to .v4.x': (0x40000080, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0x80000000 to .v4.y': (0x40000080, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0x80000000 to .v4.z': (0x40000080, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0x80000000 to .v4.w': (0x40000080, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0xbfffff7f to a component': (0x7fffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0xbfffff7f to the first component': (0x7fffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0xbfffff7f to .v4.x': (0x7fffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0xbfffff7f to .v4.y': (0x7fffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0xbfffff7f to .v4.z': (0x7fffffff, "D2", BOTH),
    'mad24.hi.sat.s32 0x7fffff by 0xff800000 plus 0xbfffff7f to .v4.w': (0x7fffffff, "D2", BOTH),
    # D10, with the optimizer only: an `add` or a `mad24.hi.s32` with constants just before a
    # `mad24.hi.sat.s32` whose `a` and `b` the assembler knows.
    'mad24.hi.sat.s32 const -8388608 by const 8388607 plus 0x96cf561e from add 0x16cf561e + 2147483648': (0x56cf569e, "D10", O3),
    'mad24.hi.sat.s32 const -1 by const 1 plus 0x96cf561e from add 0x16cf561e + 2147483648': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const 8388607 plus 0x96cf561d from add 0x16cf561e + 2147483647': (0x56cf569d, "D10", O3),
    'mad24.hi.sat.s32 const 1 by const 1 plus 0x96cf561d from add 0x16cf561e + 2147483647': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 const -1 by const 1 plus 0x96cf561d from add 0x16cf561e + 2147483647': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 const 0 by const 0 plus 0x96cf561d from add 0x16cf561e + 2147483647': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 0x0 by const 0 plus 0x96cf561d from add 0x16cf561e + 2147483647': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0x7fffffff from add 0x16cf561e + 1764796897': (0xbfffffff, "D10", O3),
    'mad24.hi.sat.s32 const 8388607 by const 8388607 plus 0x7fffffff from add 0x16cf561e + 1764796897': (0xbffffeff, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const 8388607 plus 0x80000000 from add 0x16cf561e + 1764796898': (0x40000080, "D10", O3),
    'mad24.hi.sat.s32 const 1 by const 1 plus 0x80000000 from add 0x16cf561e + 1764796898': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 const -1 by const 1 plus 0x80000000 from add 0x16cf561e + 1764796898': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 const 0 by const 0 plus 0x80000000 from add 0x16cf561e + 1764796898': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 0x0 by const 0 plus 0x80000000 from add 0x16cf561e + 1764796898': (0x7fffffff, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0x56cf561e from mad24.hi.s32 -8388608, -8388608, 0x16cf561e': (0x96cf561e, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0x16cf561e from add 0x96cf561e + 2147483648': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 1 by const 1 plus 0x16cf561e from add 0x96cf561e + 2147483648': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 8388607 by const 8388607 plus 0x16cf561e from add 0x96cf561e + 2147483648': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 0 by const 0 plus 0x16cf561e from add 0x96cf561e + 2147483648': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 0x0 by const 0 plus 0x16cf561e from add 0x96cf561e + 2147483648': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0x16cf561d from add 0x96cf561e + 2147483647': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 8388607 by const 8388607 plus 0x16cf561d from add 0x96cf561e + 2147483647': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0xffffffff from add 0x96cf561e + 1764796897': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 8388607 by const 8388607 plus 0xffffffff from add 0x96cf561e + 1764796897': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0x0 from add 0x96cf561e + 1764796898': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 8388607 by const 8388607 plus 0x0 from add 0x96cf561e + 1764796898': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0x7fffffff from add 0x96cf561e + -382686751': (0xbfffffff, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const 8388607 plus 0x7fffffff from add 0x96cf561e + -382686751': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 1 by const 1 plus 0x7fffffff from add 0x96cf561e + -382686751': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const -1 by const 1 plus 0x7fffffff from add 0x96cf561e + -382686751': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 8388607 by const 8388607 plus 0x7fffffff from add 0x96cf561e + -382686751': (0xbffffeff, "D10", O3),
    'mad24.hi.sat.s32 const 0 by const 0 plus 0x7fffffff from add 0x96cf561e + -382686751': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 0x0 by const 0 plus 0x7fffffff from add 0x96cf561e + -382686751': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0xd6cf561e from mad24.hi.s32 -8388608, -8388608, 0x96cf561e': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const -8388608 plus 0x56cf569e from mad24.hi.s32 -8388608, 8388607, 0x96cf561e': (0x96cf569e, "D10", O3),
    'mad24.hi.sat.s32 const -8388608 by const 8388607 plus 0x56cf569e from mad24.hi.s32 -8388608, 8388607, 0x96cf561e': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const 1 by const 1 plus 0x56cf569e from mad24.hi.s32 -8388608, 8388607, 0x96cf561e': (0x80000000, "D10", O3),
    'mad24.hi.sat.s32 const -1 by const 1 plus 0x56cf569e from mad24.hi.s32 -8388608, 8388607, 0x96cf561e': (0x80000000, "D10", O3),
}


def folded(k):
    """What D10 reads the optimizer as doing, for a `mad24.hi.sat.s32` whose `c` an `add` or a
    `mad24.hi.s32` with constants wrote from `u`: the constants added first, cut to 32 bits
    (`K + t<47..16>`, or the two high parts), and then one limited sum with `u`."""
    _, _, kind, u, k1, k2 = k["c"]
    p = part("hi", "s32", bits(k["a"]), bits(k["b"]))
    kc = k1 + p if kind == "add" else part("hi", "s32", k1, k2) + p
    return satsum(kc & M32, u)


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 8 bytes: the destination, and for a component
    the other component of its vector register."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o, %u, %x;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %c_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %w2_{t}; .reg .v4 .{t} %v4_{t}, %w4_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(o, which, rt):
        if o[0] in ("int", "warp"):
            return text(o)
        if o[0] == "pre":
            _, v, kind, u, k1, k2 = o
            body.append(f" ld.global.b32 %u, [%buf+{slot(u)}];")
            body.append({"add": f" add.u32 %x, %u, {k1};",
                         "mad24hi": f" mad24.hi.s32 %x, {k1}, {k2}, %u;",
                         "mad24sat": f" mad24.hi.sat.s32 %x, {k1}, {k2}, %u;",
                         "mad24lo": f" mad24.lo.s32 %x, %u, {k1}, {k2};"}[kind])
            return "%x"
        reg = f"%{which}_{rt}"
        body.append(f" ld.global.b32 {reg}, [%buf+{slot(bits(o))}];")
        if o[0] == "creg":
            n, cx = o[2], o[3]
            vec = f"%w{n}_{rt}"
            # The other components hold a value of their own, so that a read of the wrong
            # one shows.
            for other in "xyzw"[:n]:
                if other != cx:
                    body.append(f" mov.b32 {vec}.{other}, 0x55;")
            body.append(f" mov.b32 {vec}.{cx}, {reg};")
            return f"{vec}.{cx}"
        return reg

    for i, k in enumerate(cases):
        rd, ra, rb, rc = k["regs"]
        a = source(k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k["b"], "b", rb)
        cc = source(k["c"], "c", rc)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        if k["dst"] in ("comp", "first"):
            written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
            dst, oth = f"%v_{rd}.{written}", f"%v_{rd}.{other}"
        elif k["dst"].startswith("v4"):
            written = k["dst"][-1]
            other = "x" if written != "x" else "y"
            dst, oth = f"%v4_{rd}.{written}", f"%v4_{rd}.{other}"
        elif k["dst"].startswith("same_"):
            dst, oth = [a, b, cc]["abc".index(k["dst"][-1])], None
        else:
            dst, oth = f"%d_{rd}", None
        if oth:
            body.append(f" mov.b32 {oth}, {FIRST};")
        if not k["dst"].startswith("same_"):
            body.append(f" mov.b32 {dst}, {before(k)};")
        body.append(f" {guard}mad24.{mods(k)} {dst}, {a}, {b}, {cc};")
        body.append(f" mov.b32 %o, {dst}; st.global.b32 [%buf+OUT+{8 * i}], %o;")
        if oth:
            body.append(f" mov.b32 %o, {oth}; st.global.b32 [%buf+OUT+{8 * i + 4}], %o;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    src, image = os.path.join(TMP, "mad24.ptx"), os.path.join(TMP, "mad24.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 8 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return [struct.unpack_from("<II", data, out + 8 * i) for i in range(len(cases))]


def observe(opt="-O0"):
    """Every case with what the device gives: the destination, and the other component of
    the vector register where the destination is a component."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    # A module of all the cases is larger than `kernelrun` reads (4 MB): they are run in
    # modules of `CHUNK` cases each.
    out = []
    for i in range(0, len(CASES), CHUNK):
        out += run(CASES[i:i + CHUNK], runner, opt)
    return list(zip(CASES, out))


CHUNK = 2000


def main():
    """A case whose `a` and `b` are 24-bit values of the type is checked against the section
    (or against a recorded deviation), and so is a case under a guard that does not hold,
    whatever its sources: the destination keeps its value. A case that is executed with `a`
    or `b` beyond 24 bits is an observation: it is printed with what the device gives and
    what the reading the device was seen to follow gives, and nothing is asserted of it; the
    model refuses those cases."""
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, used, seen = 0, set(), set()
    count = {"checked": 0, "observed": 0, "reading": 0, "skipped": 0}
    for k, (d, other) in observe(opt):
        n, want = name(k), reference(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        kept = k["dst"] not in COMPS or other == FIRST
        if beyond(k) and k["guard"] is False:
            count["skipped"] += 1
        if beyond(k) and k["guard"] is not False:
            same = d == want and kept
            count["observed"] += 1
            count["reading"] += same
            print(f"{'    ' if record else 'ok  '}  observed  {n}: the device gives {d:#x}; bits 23..0 of "
                  f"a and b as numbers of the type give {want:#x}" + ("" if same else ", NOT that reading"))
            continue
        count["checked"] += 1
        dev = DEVIATES.get(n)
        if record:
            mark = "" if d == want and kept else "   <-- differs"
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") + mark)
        elif dev and opt in dev[2]:
            used.add(n)
            got, entry, _ = dev
            # D10: the recorded value is also what the reading of D10 gives (`folded`).
            if entry == "D10" and folded(k) != got:
                print(f"FAIL  {n}: recorded {got:#x}, and the reading of D10 gives {folded(k):#x}")
                fail = 1
            elif d == got and d != want and kept:
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}: {entry}" +
                      (", as the constants added first and one limited sum give" if entry == "D10" else "") + ")")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {got:#x}, the section gives {want:#x}" +
                      ("" if kept else f"; the other component is {other:#x}"))
                fail = 1
        elif d == want and kept:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}"))
            fail = 1
    if not record:
        for n in sorted(n for n, v in DEVIATES.items() if opt in v[2] and n not in used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
        lead = "FAIL" if fail else "ok  "
        print(f"{lead}  {len(CASES)} cases ({opt}): {count['checked']} checked against the section "
              f"({count['checked'] - count['skipped']} with 24-bit values of a and b, and {count['skipped']} with a "
              f"source beyond 24 bits under a guard that does not hold, which keep the destination); "
              f"{count['observed']} executed with a or b beyond 24 bits, observed, of which "
              f"{count['reading']} give bits 23..0 of a and b as numbers of the type")
    return fail


if __name__ == "__main__":
    sys.exit(main())
