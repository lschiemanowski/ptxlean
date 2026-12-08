#!/usr/bin/env python3
"""`bfe` on the device (PTX ISA 9.7.1.20).

```
bfe.type  d, a, b, c;      .type = { .u32, .u64, .s32, .s64 }
```

"Extract bit field from a and place the zero or sign-extended result in d. Source b gives
the bit field starting bit position, and source c gives the bit field length in bits.
Operands a and d have the same type as the instruction type. Operands b and c are type
.u32, but are restricted to the 8-bit value range 0..255." The semantics block:

```
msb = (.type==.u32 || .type==.s32) ? 31 : 63;
pos = b & 0xff;  // pos restricted to 0..255 range
len = c & 0xff;  // len restricted to 0..255 range

if (.type==.u32 || .type==.u64 || len==0)
    sbit = 0;
else
    sbit = a[min(pos+len-1,msb)];

d = 0;
for (i=0; i<=msb; i++) {
    d[i] = (i<len && pos+i<=msb) ? a[pos+i] : sbit;
}
```

This runs `bfe` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the semantics block and not from the model (`spec`, which
follows the block line by line). What the device gives for the cases in which the
instruction is executed and whose form the model defines is written into
`Tests/Instructions/BfeVectors.lean` (`scripts/probes/bfe-vectors.py`), where the model's
value is checked against it; so the device is compared with the spec as read here, and for
those cases the model with the device. The cases under a guard that does not hold are
compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each of the four types, every start from 0 to two beyond the most significant bit and
  the starts 100, 127, 128, 200, 254 and 255, each with the lengths 0, 1, 2, 3, 5, 8, half
  the width less one, half the width, the width less one, the width, the width and one,
  100, 128 and 255, and the lengths that end the field one before the most significant bit,
  exactly at it and one beyond it; with a value `a` and with its complement, so that for
  the signed types and every start and length other than 0 the sign bit of the field is set
  in one and clear in the other (for the unsigned types, and for a length of 0, it is 0 for
  both);
  `b` and `c` from `.u32` registers, and as constants; and some starts and lengths with `a`
  all zeros, all ones, and only the most significant bit set;
* `b` and `c` in registers with bits above the low 8 set (`0x100`, `0x1200`, `0xffffff00`,
  `0x80000000` added), which the semantics drops (`b & 0xff`), as `b`, as `c` and as both:
  with the 64-bit types the device does not drop them (`docs/deviations.md`, D18): each such
  case is checked against the semantics block without its two masks too (`nomask`), and the
  model has no meaning for it;
* `b` and `c` in an `.s32` and a `.b32` register, and in a component of a `.v2 .u32`
  register; and as constants within 0..255, and `WARP_SZ` (constants outside 0..255 are
  refused by `ptxas`, `scripts/probes/instructions.sh`, so that the device never sees one);
* `b` or `c` in a `.b32` register that a floating-point instruction wrote
  (`ld.global.f32`, and `add.f32` of zero to that), beside a 64-bit `a`, where `shl.b64`
  converts such an amount as a float (`docs/deviations.md`, D17), and beside a 32-bit `a`:
  `bfe` reads the bits, with the 64-bit types all 32 of them (D18);
* `a` in a register of the bit-size type that a floating-point instruction wrote
  (`ld.global.f32` and `add.f32` for 32 bits, `ld.global.f64` and `add.f64` for 64);
* integer constants as `a`: within the type, negative ones and ones with bits above it,
  whose low bits are the value (4.5.1), and `WARP_SZ`;
* registers of the integer and bit-size types of the size as `d` and `a`;
* a guard that holds and one that does not, and a component of a vector register as
  destination, the first and the second, with a guard and without (D1 for a guard that does
  not hold); components of a vector register as `a`; each with `b` and `c` from registers
  and as constants;
* the destination as `a`, as `b` and as `c` (the last two with the 32-bit types, whose
  destination can be a `.u32` register), `b` and `c` one register, and `a` and `b` one
  register.

The example of the section, `bfe.b32 d,a,start,len;`, has a type the syntax does not have,
and `ptxas` refuses it; it is not run.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms (D1, D20), or has no meaning
for the instruction with those values (D18). Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined. `DEVIATES_O3` lists what differs with the optimizer of the
assembler on only (D19), which is outside the model; `-O3` compares with both lists.

  bfe.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  bfe.py --record   print what the device gives beside what the section says
  bfe.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["u32", "u64", "s32", "s64"]
WIDTH = {t: int(t[1:]) for t in TYPES}
# The types of a register that holds `b` or `c`: "type .u32".
FIELD_REGS = ["u32", "s32", "b32"]


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"u{w}", f"s{w}", f"b{w}"]


def r(v): return ("reg", v)
def cr(v): return ("creg", v)        # a component of a `.v2` register
def ck(v, comp, n): return ("cregk", v, comp, n)  # the component `comp` of a `.vn .u32` register
def c(v): return ("int", v)          # an integer constant, written in decimal
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, b, cc, dst="reg", guard=None, regs=None, fregs=("u32", "u32"), fl=None):
    """One instruction: `bfe.t dst, a, b, c`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), or the register
    of `a`, `b` or `c` (`same_a`, `same_b`, `same_c`). `a`, `b` and `cc` are registers,
    components (`cr`) or constants; `b` may be `"a"` (the register of `a`) and `cc` may be
    `"b"` (the register of `b`). `guard` is None, True (a guard that holds) or False (one
    that does not). `regs` are the types of the registers of `dst` and `a`, `fregs` those of
    `b` and `c`. `fl` is `(which, instruction)`: the floating-point instruction that writes
    the source `which` (a register of the bit-size type): `ld.f32`, `add.f32`, `ld.f64` or
    `add.f64`."""
    return {"t": t, "a": a, "b": b, "c": cc, "dst": dst, "guard": guard,
            "regs": regs or (t, t), "fregs": fregs, "fl": fl}


def width_of(k, which):
    """The width a source is read with: that of the type for `a`, 32 for `b` and `c`."""
    return WIDTH[k["t"]] if which == "a" else 32


def operand(k, which):
    """The operand `which`, with the registers it shares resolved."""
    o = k[which]
    if o == "a":
        return k["a"]
    if o == "b":
        return k["b"] if k["b"] != "a" else k["a"]
    return o


def bits(w, o):
    """A source as an instruction reads it with a type of width `w`, by the spec, as bits."""
    kind, v = o[0], o[1]
    assert kind in ("reg", "creg", "cregk", "int", "warp")
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**w - 1)


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def value_of(k, which):
    """The bits of a source as the instruction reads it."""
    return bits(width_of(k, which), operand(k, which))


def name(k):
    def op(which):
        o = k[which]
        if o == "a":
            return "a"
        if o == "b":
            return "b"
        kind = o[0]
        if kind == "reg":
            s = f"{bits(width_of(k, which), o):#x}"
            if which in ("b", "c"):
                rt = k["fregs"][0 if which == "b" else 1]
                if rt != "u32":
                    s += f" in a .{rt}"
            if k["fl"] and k["fl"][0] == which:
                s += f" written by {k['fl'][1]}"
            return s
        if kind == "creg":
            return f"{bits(width_of(k, which), o):#x} in a component"
        if kind == "cregk":
            return f"{bits(width_of(k, which), o):#x} in component .{o[2]} of a .v{o[3]}"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same_a": " to a", "same_b": " to b", "same_c": " to c"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (k["t"], k["t"]) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"bfe.{k['t']} {op('a')} from {op('b')} length {op('c')}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"].startswith("same_"):
        return value_of(k, k["dst"][-1])
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def spec(k, mask=0xFF):
    """The result the semantics block gives, as the bits of the destination, line by
    line. With `mask=None` the block without its two masks (`pos = b; len = c;`), which is
    what D18 says the device does with the 64-bit types (`nomask`)."""
    if k["guard"] is False:
        return before(k)
    t = k["t"]
    msb = 31 if t in ("u32", "s32") else 63
    a, b, cc = value_of(k, "a"), value_of(k, "b"), value_of(k, "c")
    pos = b & mask if mask is not None else b
    ln = cc & mask if mask is not None else cc
    if t in ("u32", "u64") or ln == 0:
        sbit = 0
    else:
        sbit = (a >> min(pos + ln - 1, msb)) & 1
    d = 0
    for i in range(msb + 1):
        bit = (a >> (pos + i)) & 1 if (i < ln and pos + i <= msb) else sbit
        d |= bit << i
    return d


def nomask(k):
    """The semantics block without `& 0xff` on `b` and `c`."""
    return spec(k, None)


def beyond(k):
    """A case of `.u64` or `.s64` that executes with `b` or `c` above 255: the model has no
    meaning for it (D18), and the device is to give `nomask`."""
    return (WIDTH[k["t"]] == 64 and k["guard"] is not False and
            (value_of(k, "b") > 255 or value_of(k, "c") > 255))


def starts(w):
    """Every start from 0 to two beyond the most significant bit, and some up to 255."""
    return list(range(w + 2)) + [100, 127, 128, 200, 254, 255]


def lengths(w, p):
    """The lengths run with the start `p`: the edges, and those that end the field one
    before the most significant bit, at it and one beyond it."""
    return sorted({0, 1, 2, 3, 5, 8, w // 2 - 1, w // 2, w - 1, w, w + 1, 100, 128, 255} |
                  {x for x in (w - p - 1, w - p, w - p + 1) if 0 <= x <= 255})


CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    x = 0xDEADBEEFCAFEF00D & m
    # Every start with its lengths, for a value and its complement: with a signed type and
    # a length other than 0 the sign bit of the field is set in one and clear in the other.
    # `b` and `c` from registers, and as constants.
    for p in starts(w):
        for n in lengths(w, p):
            CASES += [case(t, r(x), r(p), r(n)), case(t, r(x ^ m), r(p), r(n)),
                      case(t, r(x), c(p), c(n)), case(t, r(x ^ m), c(p), c(n))]
    # All zeros, all ones, and only the most significant bit.
    for v in (0, m, 1 << (w - 1)):
        for p, n in [(0, 0), (0, 1), (0, w), (w - 1, 1), (w - 1, 2), (w - 2, 255), (w, 1),
                     (255, 255), (3, w // 2), (1, w - 1)]:
            CASES += [case(t, r(v), r(p), r(n)), case(t, r(v), c(p), c(n))]
    # `b` and `c` with bits above the low 8, which the semantics drops.
    for p, n in [(0, 8), (4, 4), (w - 4, 8), (3, 0), (w - 1, 1)]:
        for hi in (0x100, 0x1200, 0xFFFFFF00, 0x80000000):
            CASES += [case(t, r(x), r(p | hi), r(n)), case(t, r(x), r(p), r(n | hi)),
                      case(t, r(x), r(p | hi), r(n | hi))]
    # `b` and `c` in other registers, and in components of a vector register.
    for p, n in [(4, 12), (w - 8, 16), (0x80000003, 0xFFFFFF05)]:
        for rt in ("s32", "b32"):
            CASES += [case(t, r(x), r(p), r(n), fregs=(rt, "u32")),
                      case(t, r(x), r(p), r(n), fregs=("u32", rt)),
                      case(t, r(x), r(p), r(n), fregs=(rt, rt))]
        CASES += [case(t, r(x), cr(p), r(n)), case(t, r(x), r(p), cr(n)),
                  case(t, r(x), cr(p), cr(n))]
    # `b` and `c` in each component of a `.v2` and a `.v4 .u32` register: in a component
    # other than the first, `b` is read as 0, and `c` with it (D20).
    for comp, vn in [("x", 2), ("y", 2), ("x", 4), ("y", 4), ("z", 4), ("w", 4)]:
        for p, n in [(3, 8), (0, 32), (8, 0x105), (w - 4, 8)]:
            CASES += [case(t, r(x), ck(p, comp, vn), r(n)), case(t, r(x), ck(p, comp, vn), c(n & 0xFF)),
                      case(t, r(x), r(p), ck(n, comp, vn)), case(t, r(x), c(p), ck(n, comp, vn))]
    # Constants as `b` and `c`, within 0..255, and `WARP_SZ`.
    for p in (0, 1, 7, w - 1, w, 100, 255):
        for n in (0, 1, 9, w - 1, w, 255):
            CASES.append(case(t, r(x), c(p), c(n)))
    CASES += [case(t, r(x), WARP, r(4)), case(t, r(x), r(4), WARP), case(t, r(x), WARP, WARP)]
    # `b` or `c` in a `.b32` register that a floating-point instruction wrote (D17 for
    # `shl.b64`). The bits of 1.0, 3.0, 5.0, 8.0, 31.0, 40.0, -1.0 and a value whose low
    # byte is 4, a NaN (not after `add.f32`, which does not keep its bits), and 3 and 5.
    fvals = [3, 5, 0x3F800000, 0x40400000, 0x40A00000, 0x41000000, 0x41F80000, 0x42200000,
             0xBF800000, 0x40A00004, 0x7FC00000]
    for fl in ("ld.f32", "add.f32"):
        for v in fvals:
            if fl == "add.f32" and v == 0x7FC00000:
                continue
            CASES += [case(t, r(x), r(v), r(9), fregs=("b32", "u32"), fl=("b", fl)),
                      case(t, r(x), r(2), r(v), fregs=("u32", "b32"), fl=("c", fl))]
    # `a` in a register of the bit-size type that a floating-point instruction wrote.
    avals = {32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000, 0x7F7FFFFF],
             64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000,
                  0x7FEFFFFFFFFFFFFF]}
    for fl in (["ld.f32", "add.f32"] if w == 32 else ["ld.f64", "add.f64"]):
        for v in avals[w]:
            for p, n in [(0, w), (4, 9), (w - 12, 12), (w - 1, 1)]:
                CASES += [case(t, r(v), r(p), r(n), regs=(t, f"b{w}"), fl=("a", fl)),
                          case(t, r(v), c(p), c(n), regs=(t, f"b{w}"), fl=("a", fl))]
    # Constants as `a`, with `b` and `c` in registers and as constants.
    for v in (x, 1, m, -1, -2, -2**(w - 1), 2**63 + 3, 0x7F00) + ((2**w + 5,) if w < 64 else ()):
        CASES += [case(t, c(v), r(4), r(9)), case(t, c(v), c(w - 3), c(5)),
                  case(t, c(v), r(0), r(w))]
    CASES += [case(t, WARP, r(1), r(5)), case(t, WARP, c(5), c(1))]
    # Registers of the other types of the size.
    for o in same_size(w):
        for d in same_size(w):
            if (d, o) != (t, t):
                CASES += [case(t, r(x), r(w // 2 - 3), r(w // 2), regs=(d, o)),
                          case(t, r(x), c(w // 2 - 3), c(w // 2), regs=(d, o))]
    # Guards, components of a vector register, the destination as a source.
    CASES += [case(t, r(x), r(5), r(11), guard=True), case(t, r(x), r(5), r(11), guard=False),
              case(t, c(-3), c(1), c(3), guard=True), case(t, c(-3), c(1), c(3), guard=False),
              case(t, r(x), r(5), r(11), dst="comp"), case(t, r(x), r(5), r(11), dst="first"),
              case(t, r(x), r(5), r(11), dst="comp", guard=True),
              case(t, r(x), r(5), r(11), dst="comp", guard=False),
              case(t, r(x), r(5), r(11), dst="first", guard=True),
              case(t, r(x), r(5), r(11), dst="first", guard=False),
              case(t, cr(x), r(w - 8), r(8)), case(t, cr(m), cr(3), cr(w)),
              case(t, r(x), r(5), r(11), dst="same_a"),
              case(t, r(x), r(5), r(11), dst="same_a", guard=True),
              case(t, r(x), r(5), r(11), dst="same_a", guard=False),
              case(t, r(x), r(6), "b"), case(t, r(x), r(w), "b"), case(t, r(x), r(0x101), "b")]
    # The same with constants as `b` and `c`.
    CASES += [case(t, r(x), c(5), c(11), guard=True), case(t, r(x), c(5), c(11), guard=False),
              case(t, r(x), c(5), c(11), dst="comp"), case(t, r(x), c(5), c(11), dst="first"),
              case(t, r(x), c(5), c(11), dst="comp", guard=True),
              case(t, r(x), c(5), c(11), dst="comp", guard=False),
              case(t, r(x), c(5), c(11), dst="first", guard=True),
              case(t, r(x), c(5), c(11), dst="first", guard=False),
              case(t, cr(x), c(w - 8), c(8)), case(t, cr(m), c(3), c(w)),
              case(t, r(x), c(5), c(11), dst="same_a"),
              case(t, r(x), c(5), c(11), dst="same_a", guard=True),
              case(t, r(x), c(5), c(11), dst="same_a", guard=False)]
    for dt in same_size(w):
        if dt != t:
            CASES += [case(t, r(x), r(5), r(11), dst="comp", regs=(dt, t)),
                      case(t, r(x), r(5), r(11), dst="comp", guard=False, regs=(dt, t))]
    if w == 32:
        # The destination as `b` or `c`, and `a` as `b`: a `.u32` register can be each.
        for p, n in [(5, 11), (28, 8), (0x80000004, 0x00000110)]:
            for dst in ("same_b", "same_c"):
                CASES += [case(t, r(x), r(p), r(n), dst=dst, regs=("u32", t)),
                          case(t, r(x), r(p), r(n), dst=dst, guard=True, regs=("u32", t)),
                          case(t, r(x), r(p), r(n), dst=dst, guard=False, regs=("u32", t))]
        for v in (3, 0x1F, 0x0810, 0x80000007):
            CASES.append(case(t, r(v), "a", r(9), regs=(t, "u32")))
            CASES.append(case(t, r(v), "a", "b", regs=(t, "u32")))

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D18: with `.u64` and `.s64`, `b` and `c` in a register are read as unsigned 32-bit
    # numbers, all of their bits: a start or a length above 255 is not reduced to its low 8
    # bits (`b & 0xff`, `c & 0xff`), and the result is that of the semantics block without
    # the two masks. `.u32` and `.s32` drop the bits above 8, as the section says.
    'bfe.u64 0xdeadbeefcafef00d from 0x100 length 0x8': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x0 length 0x108': (0xdeadbeefcafef00d, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x100 length 0x108': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x1200 length 0x8': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x0 length 0x1208': (0xdeadbeefcafef00d, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x1200 length 0x1208': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0xffffff00 length 0x8': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x0 length 0xffffff08': (0xdeadbeefcafef00d, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0xffffff00 length 0xffffff08': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000000 length 0x8': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x0 length 0x80000008': (0xdeadbeefcafef00d, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000000 length 0x80000008': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x4 length 0x104': (0xdeadbeefcafef00, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x4 length 0x1204': (0xdeadbeefcafef00, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x4 length 0xffffff04': (0xdeadbeefcafef00, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x4 length 0x80000004': (0xdeadbeefcafef00, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x13c length 0x8': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x13c length 0x108': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x123c length 0x8': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x123c length 0x1208': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0xffffff3c length 0x8': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0xffffff3c length 0xffffff08': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8000003c length 0x8': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8000003c length 0x80000008': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x3 length 0x100': (0x1bd5b7ddf95fde01, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x3 length 0x1200': (0x1bd5b7ddf95fde01, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x3 length 0xffffff00': (0x1bd5b7ddf95fde01, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x3 length 0x80000000': (0x1bd5b7ddf95fde01, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x13f length 0x1': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x13f length 0x101': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x123f length 0x1': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x123f length 0x1201': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0xffffff3f length 0x1': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0xffffff3f length 0xffffff01': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8000003f length 0x1': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8000003f length 0x80000001': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 in a .s32 length 0xffffff05': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 length 0xffffff05 in a .s32': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 in a .s32 length 0xffffff05 in a .s32': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 in a .b32 length 0xffffff05': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 length 0xffffff05 in a .b32': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 in a .b32 length 0xffffff05 in a .b32': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 in a component length 0xffffff05': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 length 0xffffff05 in a component': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x80000003 in a component length 0xffffff05 in a component': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x3f800000 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x3f800000 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x40400000 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x40400000 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x40a00000 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x40a00000 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x41000000 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x41000000 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x41f80000 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x41f80000 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x42200000 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x42200000 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0xbf800000 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0xbf800000 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x40a00004 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x40a00004 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x7fc00000 in a .b32 written by ld.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x7fc00000 in a .b32 written by ld.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x3f800000 in a .b32 written by add.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x3f800000 in a .b32 written by add.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x40400000 in a .b32 written by add.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x40400000 in a .b32 written by add.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x40a00000 in a .b32 written by add.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x40a00000 in a .b32 written by add.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x41000000 in a .b32 written by add.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x41000000 in a .b32 written by add.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x41f80000 in a .b32 written by add.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x41f80000 in a .b32 written by add.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x42200000 in a .b32 written by add.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x42200000 in a .b32 written by add.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0xbf800000 in a .b32 written by add.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0xbf800000 in a .b32 written by add.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x40a00004 in a .b32 written by add.f32 length 0x9': (0x0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x2 length 0x40a00004 in a .b32 written by add.f32': (0x37ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x100 length 0x8': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x0 length 0x108': (0xdeadbeefcafef00d, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x100 length 0x108': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x1200 length 0x8': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x0 length 0x1208': (0xdeadbeefcafef00d, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x1200 length 0x1208': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xffffff00 length 0x8': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x0 length 0xffffff08': (0xdeadbeefcafef00d, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xffffff00 length 0xffffff08': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000000 length 0x8': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x0 length 0x80000008': (0xdeadbeefcafef00d, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000000 length 0x80000008': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x104 length 0x4': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x4 length 0x104': (0xfdeadbeefcafef00, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x104 length 0x104': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x1204 length 0x4': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x4 length 0x1204': (0xfdeadbeefcafef00, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x1204 length 0x1204': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xffffff04 length 0x4': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x4 length 0xffffff04': (0xfdeadbeefcafef00, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xffffff04 length 0xffffff04': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000004 length 0x4': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x4 length 0x80000004': (0xfdeadbeefcafef00, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000004 length 0x80000004': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x13c length 0x8': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x13c length 0x108': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x123c length 0x8': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x123c length 0x1208': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xffffff3c length 0x8': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xffffff3c length 0xffffff08': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8000003c length 0x8': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8000003c length 0x80000008': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x3 length 0x100': (0xfbd5b7ddf95fde01, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x103 length 0x100': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x3 length 0x1200': (0xfbd5b7ddf95fde01, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x1203 length 0x1200': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x3 length 0xffffff00': (0xfbd5b7ddf95fde01, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xffffff03 length 0xffffff00': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x3 length 0x80000000': (0xfbd5b7ddf95fde01, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 length 0x80000000': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 in a .s32 length 0xffffff05': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 length 0xffffff05 in a .s32': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 in a .s32 length 0xffffff05 in a .s32': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 in a .b32 length 0xffffff05': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 length 0xffffff05 in a .b32': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 in a .b32 length 0xffffff05 in a .b32': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 in a component length 0xffffff05': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 length 0xffffff05 in a component': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x80000003 in a component length 0xffffff05 in a component': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x3f800000 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x3f800000 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x40400000 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x40400000 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x40a00000 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x40a00000 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x41000000 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x41000000 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x41f80000 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x41f80000 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x42200000 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x42200000 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xbf800000 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0xbf800000 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x40a00004 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x40a00004 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x7fc00000 in a .b32 written by ld.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x7fc00000 in a .b32 written by ld.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x3f800000 in a .b32 written by add.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x3f800000 in a .b32 written by add.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x40400000 in a .b32 written by add.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x40400000 in a .b32 written by add.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x40a00000 in a .b32 written by add.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x40a00000 in a .b32 written by add.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x41000000 in a .b32 written by add.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x41000000 in a .b32 written by add.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x41f80000 in a .b32 written by add.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x41f80000 in a .b32 written by add.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x42200000 in a .b32 written by add.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x42200000 in a .b32 written by add.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0xbf800000 in a .b32 written by add.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0xbf800000 in a .b32 written by add.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x40a00004 in a .b32 written by add.f32 length 0x9': (0xffffffffffffffff, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x2 length 0x40a00004 in a .b32 written by add.f32': (0xf7ab6fbbf2bfbc03, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x101 length b': (0xffffffffffffffff, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 in component .x of a .v2 length 0x105': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .x of a .v2': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from const 8 length 0x105 in component .x of a .v2': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 in component .y of a .v2 length 0x105': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .y of a .v2': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from const 8 length 0x105 in component .y of a .v2': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 in component .x of a .v4 length 0x105': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .x of a .v4': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from const 8 length 0x105 in component .x of a .v4': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 in component .y of a .v4 length 0x105': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .y of a .v4': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from const 8 length 0x105 in component .y of a .v4': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 in component .z of a .v4 length 0x105': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .z of a .v4': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from const 8 length 0x105 in component .z of a .v4': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 in component .w of a .v4 length 0x105': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .w of a .v4': (0xdeadbeefcafef0, "D18"),
    'bfe.u64 0xdeadbeefcafef00d from const 8 length 0x105 in component .w of a .v4': (0xdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 in component .x of a .v2 length 0x105': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .x of a .v2': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from const 8 length 0x105 in component .x of a .v2': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 in component .y of a .v2 length 0x105': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .y of a .v2': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from const 8 length 0x105 in component .y of a .v2': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 in component .x of a .v4 length 0x105': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .x of a .v4': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from const 8 length 0x105 in component .x of a .v4': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 in component .y of a .v4 length 0x105': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .y of a .v4': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from const 8 length 0x105 in component .y of a .v4': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 in component .z of a .v4 length 0x105': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .z of a .v4': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from const 8 length 0x105 in component .z of a .v4': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 in component .w of a .v4 length 0x105': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from 0x8 length 0x105 in component .w of a .v4': (0xffdeadbeefcafef0, "D18"),
    'bfe.s64 0xdeadbeefcafef00d from const 8 length 0x105 in component .w of a .v4': (0xffdeadbeefcafef0, "D18"),
    # D20: with `.u32` and `.s32`, `b` in a component of a vector register other than the
    # first is read as 0, and so is `c`: the result is 0.
    'bfe.u32 0xcafef00d from 0x3 in component .y of a .v2 length 0x8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x3 in component .y of a .v2 length const 8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x0 in component .y of a .v2 length 0x20': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x0 in component .y of a .v2 length const 32': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x8 in component .y of a .v2 length 0x105': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x8 in component .y of a .v2 length const 5': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x1c in component .y of a .v2 length 0x8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x1c in component .y of a .v2 length const 8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x3 in component .y of a .v4 length 0x8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x3 in component .y of a .v4 length const 8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x0 in component .y of a .v4 length 0x20': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x0 in component .y of a .v4 length const 32': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x8 in component .y of a .v4 length 0x105': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x8 in component .y of a .v4 length const 5': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x1c in component .y of a .v4 length 0x8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x1c in component .y of a .v4 length const 8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x3 in component .z of a .v4 length 0x8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x3 in component .z of a .v4 length const 8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x0 in component .z of a .v4 length 0x20': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x0 in component .z of a .v4 length const 32': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x8 in component .z of a .v4 length 0x105': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x8 in component .z of a .v4 length const 5': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x1c in component .z of a .v4 length 0x8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x1c in component .z of a .v4 length const 8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x3 in component .w of a .v4 length 0x8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x3 in component .w of a .v4 length const 8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x0 in component .w of a .v4 length 0x20': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x0 in component .w of a .v4 length const 32': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x8 in component .w of a .v4 length 0x105': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x8 in component .w of a .v4 length const 5': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x1c in component .w of a .v4 length 0x8': (0x0, "D20"),
    'bfe.u32 0xcafef00d from 0x1c in component .w of a .v4 length const 8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x3 in component .y of a .v2 length 0x8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x3 in component .y of a .v2 length const 8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x0 in component .y of a .v2 length 0x20': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x0 in component .y of a .v2 length const 32': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x8 in component .y of a .v2 length 0x105': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x8 in component .y of a .v2 length const 5': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x1c in component .y of a .v2 length 0x8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x1c in component .y of a .v2 length const 8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x3 in component .y of a .v4 length 0x8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x3 in component .y of a .v4 length const 8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x0 in component .y of a .v4 length 0x20': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x0 in component .y of a .v4 length const 32': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x8 in component .y of a .v4 length 0x105': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x8 in component .y of a .v4 length const 5': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x1c in component .y of a .v4 length 0x8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x1c in component .y of a .v4 length const 8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x3 in component .z of a .v4 length 0x8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x3 in component .z of a .v4 length const 8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x0 in component .z of a .v4 length 0x20': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x0 in component .z of a .v4 length const 32': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x8 in component .z of a .v4 length 0x105': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x8 in component .z of a .v4 length const 5': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x1c in component .z of a .v4 length 0x8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x1c in component .z of a .v4 length const 8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x3 in component .w of a .v4 length 0x8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x3 in component .w of a .v4 length const 8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x0 in component .w of a .v4 length 0x20': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x0 in component .w of a .v4 length const 32': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x8 in component .w of a .v4 length 0x105': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x8 in component .w of a .v4 length const 5': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x1c in component .w of a .v4 length 0x8': (0x0, "D20"),
    'bfe.s32 0xcafef00d from 0x1c in component .w of a .v4 length const 8': (0x0, "D20"),
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'bfe.u32 0xcafef00d from const 5 length const 11 to a component under a false guard': (0x11111111, "D1"),
    'bfe.u64 0xdeadbeefcafef00d from const 5 length const 11 to a component under a false guard': (0x1111111111111111, "D1"),
    'bfe.s32 0xcafef00d from const 5 length const 11 to a component under a false guard': (0x11111111, "D1"),
    'bfe.s64 0xdeadbeefcafef00d from const 5 length const 11 to a component under a false guard': (0x1111111111111111, "D1"),
    'bfe.u32 0xcafef00d from 0x5 length 0xb to a component under a false guard': (0x11111111, "D1"),
    'bfe.u32 0xcafef00d from 0x5 length 0xb to a component under a false guard with registers .s32, .u32': (0x11111111, "D1"),
    'bfe.u32 0xcafef00d from 0x5 length 0xb to a component under a false guard with registers .b32, .u32': (0x11111111, "D1"),
    'bfe.u64 0xdeadbeefcafef00d from 0x5 length 0xb to a component under a false guard': (0x1111111111111111, "D1"),
    'bfe.u64 0xdeadbeefcafef00d from 0x5 length 0xb to a component under a false guard with registers .s64, .u64': (0x1111111111111111, "D1"),
    'bfe.u64 0xdeadbeefcafef00d from 0x5 length 0xb to a component under a false guard with registers .b64, .u64': (0x1111111111111111, "D1"),
    'bfe.s32 0xcafef00d from 0x5 length 0xb to a component under a false guard': (0x11111111, "D1"),
    'bfe.s32 0xcafef00d from 0x5 length 0xb to a component under a false guard with registers .u32, .s32': (0x11111111, "D1"),
    'bfe.s32 0xcafef00d from 0x5 length 0xb to a component under a false guard with registers .b32, .s32': (0x11111111, "D1"),
    'bfe.s64 0xdeadbeefcafef00d from 0x5 length 0xb to a component under a false guard': (0x1111111111111111, "D1"),
    'bfe.s64 0xdeadbeefcafef00d from 0x5 length 0xb to a component under a false guard with registers .u64, .s64': (0x1111111111111111, "D1"),
    'bfe.s64 0xdeadbeefcafef00d from 0x5 length 0xb to a component under a false guard with registers .b64, .s64': (0x1111111111111111, "D1"),
}


# name -> (what the device gives, the entry of docs/deviations.md), with the optimizer of the
# assembler on only (`bfe.py -O3`): outside the model, which is of a module assembled with
# `ptxas -O0`, where these cases give the section's result.
DEVIATES_O3 = {
    # D19: `bfe.s32` with a constant start beyond the most significant bit and a constant
    # length other than 0 is replaced by the constant -1, whatever `a` is; the section gives
    # the sign of `a` in every bit.
    'bfe.s32 0x35010ff2 from const 32 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 2': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 3': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 5': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 8': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 15': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 16': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 31': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 32': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 33': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 100': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 128': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 32 length const 255': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 2': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 3': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 5': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 8': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 15': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 16': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 31': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 32': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 33': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 100': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 128': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 33 length const 255': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 2': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 3': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 5': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 8': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 15': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 16': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 31': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 32': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 33': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 100': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 128': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 100 length const 255': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 2': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 3': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 5': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 8': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 15': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 16': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 31': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 32': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 33': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 100': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 128': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 127 length const 255': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 2': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 3': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 5': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 8': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 15': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 16': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 31': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 32': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 33': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 100': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 128': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 128 length const 255': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 2': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 3': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 5': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 8': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 15': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 16': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 31': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 32': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 33': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 100': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 128': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 200 length const 255': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 2': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 3': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 5': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 8': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 15': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 16': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 31': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 32': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 33': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 100': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 128': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 254 length const 255': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 2': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 3': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 5': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 8': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 15': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 16': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 31': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 32': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 33': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 100': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 128': (0xffffffff, "D19"),
    'bfe.s32 0x35010ff2 from const 255 length const 255': (0xffffffff, "D19"),
    'bfe.s32 0x0 from const 32 length const 1': (0xffffffff, "D19"),
    'bfe.s32 0x0 from const 255 length const 255': (0xffffffff, "D19"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
    for t in FIELD_REGS:
        lines.append(f" .reg .{t} %b_{t}, %c_{t};")
    lines.append(" .reg .v2 .u32 %vb_u32, %vc_u32, %k2b, %k2c;")
    lines.append(" .reg .v4 .u32 %k4b, %k4c;")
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

    def source(k, which, rt):
        """The operand text of a source, and the lines that load it."""
        o = k[which]
        w = width_of(k, which)
        if o[0] in ("int", "warp"):
            return text(o)
        reg = f"%{which}_{rt}"
        if o[0] == "cregk":
            # The other components are written first, then the one that is read.
            _, v, comp, n = o
            load(w, reg, bits(w, o))
            vec = f"%k{n}{which}"
            others = [x for x in "xyzw"[:n] if x != comp]
            body.append(" " + " ".join(f"mov.b32 {vec}.{x}, 0x55;" for x in others) +
                        f" mov.b32 {vec}.{comp}, {reg};")
            return f"{vec}.{comp}"
        if o[0] == "creg":
            load(w, reg, bits(w, o))
            comp = "x" if which == "b" else "y"
            vec = f"%v{which}_{rt}"
            body.append(f" mov.b{w} {vec}.{comp}, {reg}; mov.b{w} {vec}.{'x' if comp == 'y' else 'y'}, 0x55;")
            return f"{vec}.{comp}"
        if k["fl"] and k["fl"][0] == which:
            fl = k["fl"][1]
            body.append(f" ld.global.{fl[-3:]} {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                zero = "0f00000000" if fl.endswith("f32") else "0d0000000000000000"
                body.append(f" add.{fl[-3:]} {reg}, {reg}, {zero};")
            return reg
        load(w, reg, bits(w, o))
        return reg

    for i, k in enumerate(cases):
        t = k["t"]
        w = WIDTH[t]
        rd, ra = k["regs"]
        rb, rc = k["fregs"]
        a = source(k, "a", ra)
        b = a if k["b"] == "a" else source(k, "b", rb)
        cc = a if k["c"] == "a" else b if k["c"] == "b" else source(k, "c", rc)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same_a": a, "same_b": b, "same_c": cc}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %v_{rd}.{other}, {FIRST & (2**w - 1)};")
        if not k["dst"].startswith("same_"):
            body.append(f" mov.b{w} {dst}, {before(k)};")
        body.append(f" {guard}bfe.{t} {dst}, {a}, {b}, {cc};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{16 * i}], %o{w};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %o{w}, %v_{rd}.{other}; st.global.b{w} [%buf+OUT+{16 * i + 8}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "bfe.ptx"), os.path.join(TMP, "bfe.o")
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
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
    fail, used, seen_names, unmasked = 0, set(), set(), 0
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if beyond(k) and "--record" not in sys.argv:
            # D18: the device gives the block without its two masks, for every such case.
            if d == nomask(k):
                unmasked += 1
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, the block without the masks {nomask(k):#x} (D18)")
                fail = 1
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
        print(f"ok    D18: {unmasked} cases of .u64 and .s64 with b or c above 255 give the block without its two masks")
    return fail


if __name__ == "__main__":
    sys.exit(main())
