#!/usr/bin/env python3
"""Integer `mad` on the device (PTX ISA 9.7.1.4).

```
mad.mode.type  d, a, b, c;      .mode = { .hi, .lo, .wide }
mad.hi.sat.s32 d, a, b, c;      .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
```

"Multiplies two values, optionally extracts the high or low half of the intermediate
result, and adds a third value": `t = a * b`, `n` the bit width of the type, and
`d = t + c` for `.wide`, `d = t<2n-1..n> + c` for `.hi`, `d = t<n-1..0> + c` for `.lo`.
"If .hi or .lo is specified, then d and c are the same size as a and b [...]. If .wide is
specified, then d and c are twice as wide as a and b". `.sat` "limits result to
MININT..MAXINT (no overflow) for the size of the operation. Applies only to .s32 type in
.hi mode." This runs `mad` on the local GPU, the module assembled by `ptxas -O0`, which is
the toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the spec and not from the model: the product
of `a` and `b` read as signed numbers for a signed type and as unsigned ones for an
unsigned type, the part of it the mode keeps, and `c` added to it, cut to the size of the
destination; with `.sat` the part and `c` are added as signed numbers and the sum is
limited to the range of `.s32`. What the device gives for the cases in which the
instruction is executed and whose form the model defines is written into
`Tests/Instructions/MadIntVectors.lean` (`scripts/probes/mad-vectors.py`), where the model's
value is checked against it; so the device is compared with the spec as read here, and for
those cases the model with the device. The cases under a guard that does not hold are
compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each of the seventeen forms (three modes by six types, less `.wide` with the 64-bit
  types, and `mad.hi.sat.s32`), every pair of the values of `edges(n)` as `a` and `b`, from
  registers, with a `c` that changes from pair to pair among the edges of its size; and for
  some pairs every edge as `c`. Among them a carry of the addition out of the size of the
  destination, for each mode: `.lo` with the low half all ones and `c` = 1, `.hi` with the
  high half near the top, `.wide` with the whole product near the top;
* `mad.hi.sat.s32` with every pair of the edges and every edge as `c`: sums above
  `2^31 - 1` and below `-2^31`, at the bounds and one past them, in both directions;
* constants as each source and as all three: within the type, at its edges, and ones that
  are not values of the type, of which an integer constant gives its low bits ("converted
  to the appropriate size", 4.5.1); `c` is read with the type of the destination, so
  `.wide` takes a constant of twice the width there; and `WARP_SZ`;
* registers of every integer and bit-size type of the size as the sources and as the
  destination;
* a source in a register of the bit-size type that a floating-point instruction wrote
  (`ld.global.f32`, `add.f32`, `ld.global.f64`, `add.f64`, `add.rn.f16`), as `a`, as `b`
  and as `c`: for `shl.b64` the assembler converts such a register when it is a 32-bit
  operand beside 64-bit ones (`docs/deviations.md`, D17), and `mad.wide.u32` and
  `mad.wide.s32` have 32-bit sources beside a 64-bit `c`;
* a guard that holds and one that does not, and a component of a vector register as
  destination, the first and the second, with a guard and without (D1 for a guard that
  does not hold); with `.sat` a component as destination at the edges of the range
  (`add.sat` and `sub.sat` do not limit there, D2); components of a vector register as
  the sources;
* the destination as `a`, as `b` and as `c` (the example of the section,
  `mad.lo.s32 r,p,q,r;`), and one register as both `a` and `b`.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed and the entry of `docs/deviations.md`; the model does not define
those forms. Such a case is `ok` as long as the device gives what was recorded, and fails
when a later toolkit changes it, so that the form can then be defined.

  mad.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  mad.py --record   print what the device gives beside what the section says
  mad.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["u16", "u32", "u64", "s16", "s32", "s64"]
WIDTH = {t: int(t[1:]) for t in TYPES}


def forms():
    """The seventeen forms: (mode, type, sat). `.wide` "only for 16-bit and 32-bit integer
    types"; `.sat` "only to .s32 type in .hi mode"."""
    out = []
    for t in TYPES:
        for mode in ["hi", "lo"] + (["wide"] if WIDTH[t] < 64 else []):
            out.append((mode, t, False))
    return out + [("hi", "s32", True)]


def dwidth(mode, t):
    """The width of the destination and of `c`: twice that of the type for `.wide`."""
    return 2 * WIDTH[t] if mode == "wide" else WIDTH[t]


def dtype(mode, t):
    """The type of the destination and of `c`: for `.wide` the type of twice the width, of
    the same signedness."""
    return f"{t[0]}{dwidth(mode, t)}"


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"u{w}", f"s{w}", f"b{w}"]


def r(v): return ("reg", v)
def cr(v): return ("creg", v)        # a component of a `.v2` register
def c(v): return ("int", v)          # an integer constant, written in decimal
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(mode, t, a, b, cc, sat=False, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `mad.mode{.sat}.t dst, a, b, c`. `dst` is a register (`reg`), the
    second component of a `.v2` register (`comp`), its first component (`first`), or the
    register of `a`, `b` or `c` (`same_a`, `same_b`, `same_c`). `a`, `b` and `cc` are
    registers, components (`cr`) or constants, or `b` is `"a"`: the register of `a`.
    `guard` is None, True (a guard that holds) or False (one that does not). `regs` are the
    types of the registers of `dst`, `a`, `b` and `c`. `fl` is `(which, instruction)`: the
    floating-point instruction that writes the source `which` (a register of the bit-size
    type): `ld.f32`, `add.f32`, `ld.f64`, `add.f64` or `add.f16`."""
    q = dtype(mode, t)
    return {"mode": mode, "t": t, "sat": sat, "a": a, "b": b, "c": cc, "dst": dst,
            "guard": guard, "regs": regs or (q, t, t, q), "fl": fl}


def width_of(k, which):
    """The width a source is read with: that of the type for `a` and `b`, that of the
    destination for `c`."""
    return dwidth(k["mode"], k["t"]) if which == "c" else WIDTH[k["t"]]


def bits(w, o):
    """A source as an instruction reads it with a type of width `w`, by the spec, as bits."""
    kind, v = o
    assert kind in ("reg", "creg", "int", "warp")
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**w - 1)


def signed(w, v):
    return v - 2**w if v >= 2**(w - 1) else v


def number(t, o):
    """A source `a` or `b` as a number: signed for a signed type."""
    v, w = bits(WIDTH[t], o), WIDTH[t]
    return signed(w, v) if t[0] == "s" else v


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def mods(k):
    return f"{k['mode']}{'.sat' if k['sat'] else ''}.{k['t']}"


def name(k):
    def op(o, which):
        if o == "a":
            return "itself"
        kind = o[0]
        if kind == "reg":
            s = f"{bits(width_of(k, which), o):#x}"
            if k["fl"] and k["fl"][0] == which:
                s += f" written by {k['fl'][1]}"
            return s
        if kind == "creg":
            return f"{bits(width_of(k, which), o):#x} in a component"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same_a": " to a", "same_b": " to b", "same_c": " to c"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    q = dtype(k["mode"], k["t"])
    default = (q, k["t"], k["t"], q)
    types = "" if k["regs"] == default else " with registers " + ", ".join("." + x for x in k["regs"])
    return (f"mad.{mods(k)} {op(k['a'], 'a')} by {op(k['b'], 'b')} plus {op(k['c'], 'c')}"
            f"{where}{g}{types}")


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"].startswith("same_"):
        which = k["dst"][-1]
        return bits(width_of(k, which), k[which])
    return BEFORE & (2**dwidth(k["mode"], k["t"]) - 1)


def spec(k):
    """The result the section gives, as the bits of the destination: `t = a * b`; the whole
    of it for `.wide`, its bits `2n-1..n` for `.hi`, its bits `n-1..0` for `.lo`; plus `c`,
    in the size of the destination. With `.sat` the part of the product and `c` are added
    as signed numbers, and the sum is limited to MININT..MAXINT."""
    if k["guard"] is False:
        return before(k)
    t, w = k["t"], WIDTH[k["t"]]
    dw = dwidth(k["mode"], t)
    b = k["a"] if k["b"] == "a" else k["b"]
    p = number(t, k["a"]) * number(t, b)
    if k["mode"] == "wide":
        part = p & (2**(2 * w) - 1)
    elif k["mode"] == "hi":
        part = (p >> w) & (2**w - 1)
    else:
        part = p & (2**w - 1)
    cv = bits(dw, k["c"])
    if k["sat"]:
        s = signed(dw, part) + signed(dw, cv)
        s = max(-2**(dw - 1), min(2**(dw - 1) - 1, s))
        return s & (2**dw - 1)
    return (part + cv) & (2**dw - 1)


def edges(w):
    """The values of a type of width `w` the forms are run with."""
    m = 2**w - 1
    return list(dict.fromkeys(v & m for v in [
        0, 1, 2, 3, 2**(w // 2) - 1, 2**(w // 2), 2**(w // 2) + 1, 2**(w - 1) - 1,
        2**(w - 1), 2**(w - 1) + 1, 2**w - 1, 2**w - 2, 0xAAAAAAAAAAAAAAAA,
        0x5555555555555555, 0xDEADBEEFCAFEF00D, 0x0123456789ABCDEF]))


def consts(w):
    """Constants for a type of width `w`: values of the type, and ones whose low `w` bits
    are taken."""
    out = [0, 1, 2, -1, -2, 7, 2**(w - 1) - 1, 2**(w - 1), -2**(w - 1), 2**w - 1]
    if w < 64:
        out += [2**w, 2**w + 3, 2**w + 2**(w - 1), -2**w - 1, -2**(w - 1) - 1, 2**63, 2**64 - 1]
    else:
        out += [-2**63 + 1, 2**63 + 5]
    return list(dict.fromkeys(out))


CASES = []
for mode, t, sat in forms():
    w = WIDTH[t]
    dw = dwidth(mode, t)
    m, dm = 2**w - 1, 2**dw - 1
    big, odd = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m
    cbig = 0x0123456789ABCDEF & dm
    E, CE = edges(w), edges(dw)
    K = dict(sat=sat)
    # Every pair of the edges as `a` and `b`, with a `c` that changes from pair to pair;
    # with `.sat` every edge as `c` too.
    for i, x in enumerate(E):
        for j, y in enumerate(E):
            if sat:
                for z in CE:
                    CASES.append(case(mode, t, r(x), r(y), r(z), **K))
            else:
                CASES.append(case(mode, t, r(x), r(y), r(CE[(i * len(E) + j) % len(CE)]), **K))
    # Every edge as `c`, for some pairs: the largest values, the smallest signed number
    # times itself and times -1, and two of mixed bits.
    for x, y in [(m, m), (m, 1), (2**(w - 1), 2**(w - 1)), (2**(w - 1), m), (big, odd),
                 (0, 0), (1, 1)]:
        for z in CE:
            CASES.append(case(mode, t, r(x), r(y), r(z), **K))
    # The carry of the addition out of the size of the destination: the part of the
    # product the mode keeps is all ones or near it, and `c` takes it over the top.
    if mode == "lo":
        CASES += [case(mode, t, r(m), r(1), r(1), **K), case(mode, t, r(m), r(m), r(m), **K)]
    if mode == "hi" and not sat:
        # `(2^n - 1)^2` has the high half 2^n - 2 unsigned, 0 signed.
        CASES += [case(mode, t, r(m), r(m), r(2), **K), case(mode, t, r(m), r(m), r(3), **K)]
    if mode == "wide":
        CASES += [case(mode, t, r(m), r(m), r(dm), **K), case(mode, t, r(m), r(m), r(2**w), **K)]
    # Constants as each source, and as all three.
    for k in consts(w):
        CASES += [case(mode, t, r(big), c(k), r(cbig), **K), case(mode, t, c(k), r(odd), r(cbig), **K)]
    for k in consts(dw):
        CASES.append(case(mode, t, r(big), r(odd), c(k), **K))
    # The constant of the header of `MadInt.lean` as `c` of `.wide`: `0x100000001`, which
    # `mad.wide.u32` adds as `2^32 + 1` and `mad.wide.u16` cuts to 1.
    if mode == "wide":
        CASES.append(case(mode, t, r(big), r(odd), c(0x100000001), **K))
    for k in (-1, 3, 2**(w - 1)) + ((2**w + 5,) if w < 64 else ()):
        for k2 in (-1, 5, 2**(w - 1), 2**w - 1):
            for k3 in (-1, 7, 2**(dw - 1) - 1, 2**(dw - 1)):
                CASES.append(case(mode, t, c(k), c(k2), c(k3), **K))
    CASES += [case(mode, t, WARP, r(big), r(cbig), **K), case(mode, t, r(odd), WARP, r(cbig), **K),
              case(mode, t, r(odd), r(big), WARP, **K)]
    # Registers of the other integer and bit-size types of the size.
    q = dtype(mode, t)
    for o in same_size(w):
        for d in same_size(dw):
            if (d, o) != (q, t):
                CASES.append(case(mode, t, r(m), r(odd), r(cbig), regs=(d, o, o, d), **K))
        if o != t:
            CASES += [case(mode, t, r(m), r(odd), r(cbig), regs=(q, o, t, q), **K),
                      case(mode, t, r(odd), r(m), r(cbig), regs=(q, t, o, q), **K)]
    for d in same_size(dw):
        if d != q:
            CASES.append(case(mode, t, r(m), r(odd), r(cbig), regs=(q, t, t, d), **K))
    # A source that a floating-point instruction wrote, in a register of the bit-size type:
    # its bits are the value.
    fls = {16: ["add.f16"], 32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}
    vals = {16: [0x4200, 0xBC00, 0x3C00], 32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000],
            64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000]}
    for fl in fls[w]:
        for v in vals[w]:
            CASES += [case(mode, t, r(v), r(odd), r(cbig), regs=(q, f"b{w}", t, q), fl=("a", fl), **K),
                      case(mode, t, r(odd), r(v), r(cbig), regs=(q, t, f"b{w}", q), fl=("b", fl), **K)]
    for fl in fls[dw]:
        for v in vals[dw]:
            CASES.append(case(mode, t, r(big), r(odd), r(v), regs=(q, t, t, f"b{dw}"), fl=("c", fl), **K))
    # Guards, components of a vector register, the destination as a source.
    CASES += [case(mode, t, r(big), r(odd), r(cbig), guard=True, **K),
              case(mode, t, r(big), r(odd), r(cbig), guard=False, **K),
              case(mode, t, c(-3), c(7), c(5), guard=True, **K),
              case(mode, t, c(-3), c(7), c(5), guard=False, **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="comp", **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="first", **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="comp", guard=True, **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="comp", guard=False, **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="first", guard=True, **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="first", guard=False, **K),
              case(mode, t, cr(big), cr(odd), cr(cbig), **K),
              case(mode, t, cr(m), r(m), r(dm), **K),
              case(mode, t, r(big), "a", r(cbig), **K), case(mode, t, r(m), "a", r(dm), **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="same_c", **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="same_c", guard=True, **K),
              case(mode, t, r(big), r(odd), r(cbig), dst="same_c", guard=False, **K)]
    if mode != "wide":
        for dst in ("same_a", "same_b"):
            CASES += [case(mode, t, r(big), r(odd), r(cbig), dst=dst, **K),
                      case(mode, t, r(big), r(odd), r(cbig), dst=dst, guard=True, **K),
                      case(mode, t, r(big), r(odd), r(cbig), dst=dst, guard=False, **K)]
    if sat:
        # A component as destination where the sum is above the range, below it, and
        # within it.
        MIN, MAX = 0x80000000, 0x7FFFFFFF
        for x, y, z in [(MIN, MIN, MAX), (MIN, MAX, MIN), (0x10000, 0x10000, MAX),
                        (m, 1, MIN), (5, 7, 9), (big, odd, cbig)]:
            for dst in ("comp", "first"):
                CASES.append(case(mode, t, r(x), r(y), r(z), dst=dst, **K))
# The example of the section: `mad.lo.s32 r,p,q,r;`, and with a guard,
# `@p mad.lo.s32 d,a,b,c;`.
CASES += [case("lo", "s32", r(0x80000001), r(0x7FFFFFFF), r(0x12345678), dst="same_c"),
          case("lo", "s32", r(0x80000001), r(0x7FFFFFFF), r(0x12345678), guard=True)]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'mad.hi.u16 0xf00d by 0x8003 plus 0xcdef to a component under a false guard': (0x1111, "D1"),
    'mad.lo.u16 0xf00d by 0x8003 plus 0xcdef to a component under a false guard': (0x1111, "D1"),
    'mad.wide.u16 0xf00d by 0x8003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    'mad.hi.u32 0xcafef00d by 0x80000003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    'mad.lo.u32 0xcafef00d by 0x80000003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    'mad.wide.u32 0xcafef00d by 0x80000003 plus 0x123456789abcdef to a component under a false guard': (0x1111111111111111, "D1"),
    'mad.hi.u64 0xdeadbeefcafef00d by 0x8000000000000003 plus 0x123456789abcdef to a component under a false guard': (0x1111111111111111, "D1"),
    'mad.lo.u64 0xdeadbeefcafef00d by 0x8000000000000003 plus 0x123456789abcdef to a component under a false guard': (0x1111111111111111, "D1"),
    'mad.hi.s16 0xf00d by 0x8003 plus 0xcdef to a component under a false guard': (0x1111, "D1"),
    'mad.lo.s16 0xf00d by 0x8003 plus 0xcdef to a component under a false guard': (0x1111, "D1"),
    'mad.wide.s16 0xf00d by 0x8003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    'mad.hi.s32 0xcafef00d by 0x80000003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    'mad.lo.s32 0xcafef00d by 0x80000003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    'mad.wide.s32 0xcafef00d by 0x80000003 plus 0x123456789abcdef to a component under a false guard': (0x1111111111111111, "D1"),
    'mad.hi.s64 0xdeadbeefcafef00d by 0x8000000000000003 plus 0x123456789abcdef to a component under a false guard': (0x1111111111111111, "D1"),
    'mad.lo.s64 0xdeadbeefcafef00d by 0x8000000000000003 plus 0x123456789abcdef to a component under a false guard': (0x1111111111111111, "D1"),
    'mad.hi.sat.s32 0xcafef00d by 0x80000003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    # D2: `mad.hi.sat.s32` with a component of a vector register as destination, the first
    # or the second, does not limit the sum: the high half and `c` are added and cut to 32
    # bits, above the range and below it. Within the range the sum is written as it is.
    'mad.hi.sat.s32 0x80000000 by 0x80000000 plus 0x7fffffff to a component': (0xbfffffff, "D2"),
    'mad.hi.sat.s32 0x80000000 by 0x80000000 plus 0x7fffffff to the first component': (0xbfffffff, "D2"),
    'mad.hi.sat.s32 0x80000000 by 0x7fffffff plus 0x80000000 to a component': (0x40000000, "D2"),
    'mad.hi.sat.s32 0x80000000 by 0x7fffffff plus 0x80000000 to the first component': (0x40000000, "D2"),
    'mad.hi.sat.s32 0x10000 by 0x10000 plus 0x7fffffff to a component': (0x80000000, "D2"),
    'mad.hi.sat.s32 0x10000 by 0x10000 plus 0x7fffffff to the first component': (0x80000000, "D2"),
    'mad.hi.sat.s32 0xffffffff by 0x1 plus 0x80000000 to a component': (0x7fffffff, "D2"),
    'mad.hi.sat.s32 0xffffffff by 0x1 plus 0x80000000 to the first component': (0x7fffffff, "D2"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %c_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t}, %vc_{t};")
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
        w = width_of(k, which)
        if o[0] in ("int", "warp"):
            return text(o)
        reg = f"%{which}_{rt}"
        if o[0] == "creg":
            load(w, reg, bits(w, o))
            comp = "x" if which == "b" else "y"
            vec = f"%v{which}_{rt}"
            body.append(f" mov.b{w} {vec}.{comp}, {reg}; mov.b{w} {vec}.{'x' if comp == 'y' else 'y'}, 0x55;")
            return f"{vec}.{comp}"
        if k["fl"] and k["fl"][0] == which:
            fl = k["fl"][1]
            if fl == "add.f16":
                # `ld` has no `.f16`: the bits are loaded, and `-0.0` is added to them.
                load(w, reg, o[1])
                body.append(f" mov.b16 %o16, 0x8000; add.rn.f16 {reg}, {reg}, %o16;")
                return reg
            body.append(f" ld.global.{fl[-3:]} {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                zero = "0f00000000" if fl.endswith("f32") else "0d0000000000000000"
                body.append(f" add.{fl[-3:]} {reg}, {reg}, {zero};")
            return reg
        load(w, reg, bits(w, o))
        return reg

    for i, k in enumerate(cases):
        mode, t = k["mode"], k["t"]
        dw = dwidth(mode, t)
        rd, ra, rb, rc = k["regs"]
        a = source(k, k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k, k["b"], "b", rb)
        cc = source(k, k["c"], "c", rc)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same_a": a, "same_b": b, "same_c": cc}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %v_{rd}.{other}, {FIRST & (2**dw - 1)};")
        if not k["dst"].startswith("same_"):
            body.append(f" mov.b{dw} {dst}, {before(k)};")
        body.append(f" {guard}mad.{mods(k)} {dst}, {a}, {b}, {cc};")
        body.append(f" mov.b{dw} %o{dw}, {dst}; st.global.b{dw} [%buf+OUT+{16 * i}], %o{dw};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %o{dw}, %v_{rd}.{other}; st.global.b{dw} [%buf+OUT+{16 * i + 8}], %o{dw};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "mad.ptx"), os.path.join(TMP, "mad.o")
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
        mask = 2**dwidth(k["mode"], k["t"]) - 1
        d, other = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((d & mask, other & mask))
    return got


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
    fail, used, seen_names = 0, set(), set()
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        dw = dwidth(k["mode"], k["t"])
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
    return fail


if __name__ == "__main__":
    sys.exit(main())
