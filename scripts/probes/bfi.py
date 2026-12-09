#!/usr/bin/env python3
"""`bfi` on the device (PTX ISA 9.7.1.21).

```
bfi.type  f, a, b, c, d;      .type = { .b32, .b64 }
```

"Align and insert a bit field from a into b, and place the result in f. Source c gives the
starting bit position for the insertion, and source d gives the bit field length in bits.
Operands a, b, and f have the same type as the instruction type. Operands c and d are type
.u32, but are restricted to the 8-bit value range 0..255. If the bit field length is zero,
the result is b. If the start position is beyond the msb of the input, the result is b."
The semantics block:

```
msb = (.type==.b32) ? 31 : 63;
pos = c & 0xff;  // pos restricted to 0..255 range
len = d & 0xff;  // len restricted to 0..255 range

f = b;
for (i=0; i<len && pos+i<=msb; i++) {
    f[pos+i] = a[i];
}
```

This runs `bfi` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the semantics block and not from the model (`spec`, which
runs the loop of the block as it is written). What the device gives for the cases in which
the instruction is executed and whose form the model defines is written into
`Tests/Instructions/BfiVectors.lean` (`scripts/probes/bfi-vectors.py`), where the model's
value is checked against it; so the device is compared with the spec as read here, and for
those cases the model with the device. The cases under a guard that does not hold are
compared with the spec only.

The grid, for each of the two types (`w` is the width, 32 or 64; `X` is
`0xdeadbeefcafef00d` and `Y` is `0x0123456789abcdef`, each cut to the width):

* the full grid: every start and every length from 0 to 70, `c` and `d` in `.u32`
  registers, with three pairs of `a` and `b`: all ones into all zeros (the result is the
  mask of the bits that were written), all zeros into all ones (its complement), and `X`
  into `Y`; and the same grid with `c` and `d` constants, with `X` into `Y`: 4 x 71 x 71 =
  20,164 cases;
* starts and lengths above 70: each of the starts and lengths 100, 127, 128, 200, 254 and 255
  with every length or start from 0 to 70, and with each other, `X` into `Y`, registers:
  2 x 6 x 71 + 36 = 888 cases;
* walking bits: `a` with one bit set, at each bit, into all zeros, and all ones into `b`
  with one bit clear, at each bit, with the starts and lengths (0, w), (5, 8) and
  (w - 3, 8): 2 x w x 3 cases;
* `c` and `d` above 255 in registers: the values 256, 257, `0x11f`, `0x13f`, `0x140`,
  `0xffffffff`, `0x80000000`, `0x80000003`, `0x1204` and `0xffffff05` as `c` with the lengths
  0, 4, 8 and 255, as `d` with the starts 0, 3, w - 4 and w + 2, and the first five as both:
  105 cases; with `.b64` the device does not drop the bits above the low 8 (DWIDE), and
  each such case is checked against the block without its two masks too (`nomask`);
* random operands, from a fixed seed: 300 cases with `a` and `b` of the width and `c` and `d`
  in 0..255, and 100 with `c` and `d` any 32-bit value;
* `c` and `d` in `.s32` and `.b32` registers, and in each component of a `.v2` and a `.v4`
  register of `.u32`, `.s32` and `.b32` (`.x`, `.y`; `.x`, `.y`, `.z`, `.w`), with four starts
  and lengths, the other operand a register and a constant; with `.b32` `c` in a component
  other than the first gives `b` (DCOMP), and each such case is checked to give `b`; `c` and
  `d` in two components of one vector register;
* `c` or `d` in a `.b32` register that `ld.global.f32` wrote, or `add.f32` of zero to that,
  with the bits of 3, 5, 1.0, 3.0, 5.0, 8.0, 31.0, 40.0, -1.0, a value whose low byte is 4,
  and a NaN (not after `add.f32`): `bfi` reads the bits (with `.b64` all 32 of them, DWIDE);
* `a` or `b` in a register of the bit-size type that `ld.global.f32` and `add.f32` (32 bits)
  or `ld.global.f64` and `add.f64` (64 bits) wrote;
* constants as `a` and as `b`: integers within the type, negative ones and ones with bits
  above it, `WARP_SZ`, and floating-point constants of the size (`0f...`, `0d...`, and
  `1.5` with `.b64`);
* registers of every fundamental type of the size as `f`, `a` and `b` (`.b32`, `.u32`, `.s32`,
  `.f32`, `.f16x2`; `.b64`, `.u64`, `.s64`, `.f64`);
* a guard that holds and one that does not, and a component of a vector register as
  destination, the first and the second, with a guard and without (D1 for a guard that does
  not hold); components of a vector register as `a` and `b`; with `c` and `d` from
  registers and as constants;
* the destination as `a` and as `b`, and with `.b32` as `c` and as `d`; `c` and `d` one
  register; `a` and `b` one register; `a` and `c` one register (`.b32`).

How many cases there are is printed at the end (`cases`); the counts above are what the
lists give before a case that is there twice is taken once.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-09, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms (D1, DCOMP), or has no meaning
for the instruction with those values (DWIDE). Such a case is `ok` as long as the device
gives what was recorded, and fails when a later toolkit changes it, so that the form can
then be defined. `DEVIATES_O3` lists what differs with the optimizer of the assembler on
only (DO3), which is outside the model; `-O3` compares with both lists.

  bfi.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  bfi.py --record   print what the device gives beside what the section says
  bfi.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["b32", "b64"]
WIDTH = {"b32": 32, "b64": 64}
# The types of a register that holds `c` or `d`: "type .u32".
FIELD_REGS = ["u32", "s32", "b32"]


def same_size(w):
    """The fundamental types of the width `w` (5.2.1), and with 32 bits `.f16x2`."""
    return {32: ["b32", "u32", "s32", "f32", "f16x2"], 64: ["b64", "u64", "s64", "f64"]}[w]


def r(v): return ("reg", v)
def cr(v): return ("creg", v)         # a component of a `.v2` register of the type
def ck(v, comp, n, vt="u32"): return ("cregk", v, comp, n, vt)  # `comp` of a `.vn .vt` register
def c(v): return ("int", v)           # an integer constant, written in decimal
def f32(bits): return ("f32", bits)   # a single-precision constant, `0fXXXXXXXX`
def f64(bits): return ("f64", bits)   # a double-precision constant, `0dXXXXXXXXXXXXXXXX`
DEC15 = ("dec", 0x3FF8000000000000)   # the constant `1.5`, with `.b64`
WARP = ("warp", 32)                   # the predefined constant `WARP_SZ`

SOURCES = ("a", "b", "c", "d")


def case(t, a, b, cc, d, dst="reg", guard=None, regs=None, fregs=("u32", "u32"), fl=None):
    """One instruction: `bfi.t f, a, b, c, d`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), or the register
    of a source (`same_a`, `same_b`, `same_c`, `same_d`). A source is a register, a
    component or a constant; it may also name an earlier source (`"a"`, `"b"`, `"c"`), whose
    register it is. `guard` is None, True (a guard that holds) or False (one that does not).
    `regs` are the types of the registers of `f`, `a` and `b`, `fregs` those of `c` and `d`.
    `fl` is `(which, instruction)`: the floating-point instruction that writes the source
    `which` (a register of the bit-size type): `ld.f32`, `add.f32`, `ld.f64` or `add.f64`."""
    return {"t": t, "a": a, "b": b, "c": cc, "d": d, "dst": dst, "guard": guard,
            "regs": regs or (t, t, t), "fregs": fregs, "fl": fl}


def width_of(k, which):
    """The width a source is read with: that of the type for `a` and `b`, 32 for `c` and `d`."""
    return WIDTH[k["t"]] if which in ("a", "b") else 32


def resolve(k, which):
    """The source that holds the value of `which`: itself, or the one it names."""
    while isinstance(k[which], str):
        which = k[which]
    return which


def bits(w, o):
    """A source as an instruction reads it with a width `w`, by the spec, as bits."""
    kind, v = o[0], o[1]
    assert kind in ("reg", "creg", "cregk", "int", "warp", "f32", "f64", "dec")
    # 4.5.1: an integer constant is "converted to the appropriate size"; a floating-point
    # constant of the size is its bits.
    return v & (2**w - 1)


def text(o):
    kind, v = o[0], o[1]
    if kind == "int":
        return str(v)
    if kind == "warp":
        return "WARP_SZ"
    if kind == "f32":
        return f"0f{v:08X}"
    if kind == "f64":
        return f"0d{v:016X}"
    assert kind == "dec"
    return "1.5"


def value_of(k, which):
    """The bits of a source as the instruction reads it: a register shared with another
    source holds the value it was loaded with for that one, read with this width."""
    home = resolve(k, which)
    return bits(width_of(k, which), k[home]) & (2**width_of(k, home) - 1)


def name(k):
    def op(which):
        o = k[which]
        if isinstance(o, str):
            return o
        kind = o[0]
        if kind == "reg":
            s = f"{bits(width_of(k, which), o):#x}"
            rt = (k["regs"][1:] + k["fregs"])[SOURCES.index(which)]
            if rt not in (k["t"], "u32"):
                s += f" in a .{rt}"
            if k["fl"] and k["fl"][0] == which:
                s += f" written by {k['fl'][1]}"
            return s
        if kind == "creg":
            return f"{bits(width_of(k, which), o):#x} in a component"
        if kind == "cregk":
            return f"{bits(width_of(k, which), o):#x} in component .{o[2]} of a .v{o[3]} .{o[4]}"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same_a": " to a", "same_b": " to b", "same_c": " to c", "same_d": " to d"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (k["t"],) * 3 else " with registers " + ", ".join("." + x for x in k["regs"])
    pair = " (one vector register)" if k.get("pair") else ""
    return f"bfi.{k['t']} {op('a')} into {op('b')} at {op('c')} length {op('d')}{pair}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"].startswith("same_"):
        return value_of(k, k["dst"][-1])
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def insert(w, a, b, pos, ln):
    """`f = b; for (i=0; i<len && pos+i<=msb; i++) f[pos+i] = a[i];`"""
    msb = w - 1
    f = b
    i = 0
    while i < ln and pos + i <= msb:
        f = (f & ~(1 << (pos + i))) | (((a >> i) & 1) << (pos + i))
        i += 1
    return f


def spec(k, mask=0xFF):
    """The result the semantics block gives, as the bits of the destination, line by
    line. With `mask=None` the block without its two masks (`pos = c; len = d;`), which is
    what DWIDE says the device does with `.b64` (`nomask`)."""
    if k["guard"] is False:
        return before(k)
    w = WIDTH[k["t"]]
    a, b, cc, d = (value_of(k, x) for x in SOURCES)
    pos = cc & mask if mask is not None else cc
    ln = d & mask if mask is not None else d
    # Past the msb the loop stops; a length beyond the width changes nothing more.
    return insert(w, a, b, pos, min(ln, w + 1))


def nomask(k):
    """The semantics block without `& 0xff` on `c` and `d`."""
    return spec(k, None)


def beyond(k):
    """A case of `.b64` that executes with `c` or `d` above 255: the model has no meaning
    for it (DWIDE), and the device is to give `nomask`."""
    return (WIDTH[k["t"]] == 64 and k["guard"] is not False and
            (value_of(k, "c") > 255 or value_of(k, "d") > 255))


def later(k):
    """`c` in a component of a vector register other than the first, with `.b32`: the rule
    of the decoder (`Bfi.laterComponent`). The device gives `b` there (DCOMP)."""
    o = k[resolve(k, "c")]
    return WIDTH[k["t"]] == 32 and o[0] == "cregk" and o[2] != "x"


def defined(k):
    """The model defines the form and has a meaning for the values: not D1, DWIDE or DCOMP."""
    comp = k["dst"] in ("comp", "first")
    return not ((comp and k["guard"] is not None) or beyond(k) or later(k))


GRID = range(71)
FAR = [100, 127, 128, 200, 254, 255]
ABOVE = [0x100, 0x101, 0x11F, 0x13F, 0x140, 0xFFFFFFFF, 0x80000000, 0x80000003, 0x1204, 0xFFFFFF05]

CASES = []
rng = random.Random(9721)
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    X, Y = 0xDEADBEEFCAFEF00D & m, 0x0123456789ABCDEF & m
    # The full grid.
    for p in GRID:
        for n in GRID:
            CASES += [case(t, r(m), r(0), r(p), r(n)), case(t, r(0), r(m), r(p), r(n)),
                      case(t, r(X), r(Y), r(p), r(n)), case(t, r(X), r(Y), c(p), c(n))]
    # Starts and lengths above 70.
    for f_ in FAR:
        for g_ in GRID:
            CASES += [case(t, r(X), r(Y), r(f_), r(g_)), case(t, r(X), r(Y), r(g_), r(f_))]
        for g_ in FAR:
            CASES.append(case(t, r(X), r(Y), r(f_), r(g_)))
    # Walking bits.
    for i in range(w):
        for p, n in [(0, w), (5, 8), (w - 3, 8)]:
            CASES += [case(t, r(1 << i), r(0), r(p), r(n)), case(t, r(m), r(m ^ (1 << i)), r(p), r(n))]
    # `c` and `d` above 255.
    for v in ABOVE:
        for n in (0, 4, 8, 255):
            CASES.append(case(t, r(X), r(Y), r(v), r(n)))
        for p in (0, 3, w - 4, w + 2):
            CASES.append(case(t, r(X), r(Y), r(p), r(v)))
    for v in ABOVE[:5]:
        for u in ABOVE[:5]:
            CASES.append(case(t, r(X), r(Y), r(v), r(u)))
    # Random operands.
    for _ in range(300):
        CASES.append(case(t, r(rng.getrandbits(w)), r(rng.getrandbits(w)), r(rng.randrange(256)),
                          r(rng.randrange(256))))
    for _ in range(100):
        CASES.append(case(t, r(rng.getrandbits(w)), r(rng.getrandbits(w)), r(rng.getrandbits(32)),
                          r(rng.getrandbits(32))))
    # `c` and `d` in other registers, and in components of vector registers.
    for p, n in [(4, 12), (w - 8, 16), (0x80000003, 0xFFFFFF05)]:
        for rt in ("s32", "b32"):
            CASES += [case(t, r(X), r(Y), r(p), r(n), fregs=(rt, "u32")),
                      case(t, r(X), r(Y), r(p), r(n), fregs=("u32", rt)),
                      case(t, r(X), r(Y), r(p), r(n), fregs=(rt, rt))]
    for vt in FIELD_REGS:
        for comp, vn in [("x", 2), ("y", 2), ("x", 4), ("y", 4), ("z", 4), ("w", 4)]:
            for p, n in [(3, 8), (0, 32), (8, 0x105), (w - 4, 8)]:
                CASES += [case(t, r(X), r(Y), ck(p, comp, vn, vt), r(n)),
                          case(t, r(X), r(Y), ck(p, comp, vn, vt), c(n & 0xFF)),
                          case(t, r(X), r(Y), r(p), ck(n, comp, vn, vt)),
                          case(t, r(X), r(Y), c(p), ck(n, comp, vn, vt))]
    # `c` and `d` in two components of one vector register (`d` in the component after `c`).
    for comp in "xyz":
        for p, n in [(3, 8), (0, w)]:
            CASES.append(case(t, r(X), r(Y), ck(p, comp, 4), ("pair", n)))
    # `c` or `d` in a `.b32` register that a floating-point instruction wrote: the bits of
    # 3, 5, 1.0, 3.0, 5.0, 8.0, 31.0, 40.0, -1.0, a value whose low byte is 4, and a NaN
    # (not after `add.f32`, which does not keep its bits).
    fvals = [3, 5, 0x3F800000, 0x40400000, 0x40A00000, 0x41000000, 0x41F80000, 0x42200000,
             0xBF800000, 0x40A00004, 0x7FC00000]
    for fl in ("ld.f32", "add.f32"):
        for v in fvals:
            if fl == "add.f32" and v == 0x7FC00000:
                continue
            CASES += [case(t, r(X), r(Y), r(v), r(9), fregs=("b32", "u32"), fl=("c", fl)),
                      case(t, r(X), r(Y), r(2), r(v), fregs=("u32", "b32"), fl=("d", fl))]
    # `a` or `b` in a register of the bit-size type that a floating-point instruction wrote.
    avals = {32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000, 0x7F7FFFFF],
             64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000,
                  0x7FEFFFFFFFFFFFFF]}
    for fl in (["ld.f32", "add.f32"] if w == 32 else ["ld.f64", "add.f64"]):
        for v in avals[w]:
            for p, n in [(0, w), (4, 9), (w - 12, 12), (w - 1, 1)]:
                CASES += [case(t, r(v), r(Y), r(p), r(n), fl=("a", fl)),
                          case(t, r(X), r(v), c(p), c(n), fl=("b", fl))]
    # Constants as `a` and `b`, with `c` and `d` in registers and as constants.
    ints = (X, 1, m, -1, -2, -2**(w - 1), 2**63 + 3, 0x7F00) + ((2**w + 5,) if w < 64 else ())
    floats = ([f32(0x3F800000), f32(0xBF800000), f32(0x7FC00001)] if w == 32 else
              [f64(0x3FF0000000000000), f64(0xFFF0000000000001), DEC15])
    for v in [c(i) for i in ints] + floats + [WARP]:
        CASES += [case(t, v, r(Y), r(4), r(9)), case(t, v, r(Y), c(w - 3), c(5)),
                  case(t, r(X), v, r(4), r(9)), case(t, r(X), v, r(0), r(w)),
                  case(t, v, v, c(8), c(8))]
    # Registers of the other types of the size.
    for o in same_size(w):
        for d in same_size(w):
            if (d, o) != (t, t):
                CASES += [case(t, r(X), r(Y), r(w // 2 - 3), r(w // 2), regs=(d, o, t)),
                          case(t, r(X), r(Y), c(w // 2 - 3), c(w // 2), regs=(d, t, o))]
    # Guards, components of a vector register, the destination as a source.
    for p, n in [(r(5), r(11)), (c(5), c(11))]:
        CASES += [case(t, r(X), r(Y), p, n, guard=True), case(t, r(X), r(Y), p, n, guard=False),
                  case(t, r(X), r(Y), p, n, dst="comp"), case(t, r(X), r(Y), p, n, dst="first"),
                  case(t, r(X), r(Y), p, n, dst="comp", guard=True),
                  case(t, r(X), r(Y), p, n, dst="comp", guard=False),
                  case(t, r(X), r(Y), p, n, dst="first", guard=True),
                  case(t, r(X), r(Y), p, n, dst="first", guard=False),
                  case(t, cr(X), r(Y), p, n), case(t, r(X), cr(Y), p, n),
                  case(t, r(X), r(Y), p, n, dst="same_a"),
                  case(t, r(X), r(Y), p, n, dst="same_a", guard=True),
                  case(t, r(X), r(Y), p, n, dst="same_a", guard=False),
                  case(t, r(X), r(Y), p, n, dst="same_b"),
                  case(t, r(X), r(Y), p, n, dst="same_b", guard=False)]
    CASES += [case(t, c(-3), c(0x55), c(1), c(3), guard=True),
              case(t, c(-3), c(0x55), c(1), c(3), guard=False),
              case(t, r(X), "a", r(4), r(8)), case(t, r(X), "a", r(w - 8), r(255)),
              case(t, r(X), r(Y), r(6), "c"), case(t, r(X), r(Y), r(w - 6), "c"),
              case(t, r(X), r(Y), r(0x101), "c")]
    for dt in same_size(w):
        if dt not in (t, "f16x2"):
            CASES += [case(t, r(X), r(Y), r(5), r(11), dst="comp", regs=(dt, t, t)),
                      case(t, r(X), r(Y), r(5), r(11), dst="comp", guard=False, regs=(dt, t, t))]
    if w == 32:
        # The destination as `c` or `d`, and `a` as `c`: a `.u32` register can be each.
        for p, n in [(5, 11), (28, 8), (0x80000004, 0x00000110)]:
            for dst in ("same_c", "same_d"):
                CASES += [case(t, r(X), r(Y), r(p), r(n), dst=dst, regs=("u32", t, t)),
                          case(t, r(X), r(Y), r(p), r(n), dst=dst, guard=True, regs=("u32", t, t)),
                          case(t, r(X), r(Y), r(p), r(n), dst=dst, guard=False, regs=("u32", t, t))]
        for v in (3, 0x1F, 0x0810, 0x80000007):
            CASES.append(case(t, r(v), r(Y), "a", r(9), regs=(t, "u32", t)))
            CASES.append(case(t, r(v), r(Y), "a", "a", regs=(t, "u32", t)))


def expand(k):
    """A `pair` as `d`: the component after that of `c`, in the same vector register."""
    if isinstance(k["d"], tuple) and k["d"][0] == "pair":
        o = k["c"]
        nxt = "xyzw"["xyzw".index(o[2]) + 1]
        k = dict(k, d=ck(k["d"][1], nxt, o[3], o[4]), pair=True)
    return k


CASES = [expand(k) for k in CASES]
# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # DWIDE: with `.b64`, `c` and `d` in a register are read as unsigned 32-bit numbers, all
    # of their bits; listed where that differs from the section.
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x100 length 0x4': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x100 length 0x8': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x100 length 0xff': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x0 length 0x100': (0xdeadbeefcafef00d, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3 length 0x100': (0xf56df77e57f7806f, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3c length 0x100': (0xd123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x101 length 0x4': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x101 length 0x8': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x101 length 0xff': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x0 length 0x101': (0xdeadbeefcafef00d, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3 length 0x101': (0xf56df77e57f7806f, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3c length 0x101': (0xd123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x11f length 0x4': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x11f length 0x8': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x11f length 0xff': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x0 length 0x11f': (0xdeadbeefcafef00d, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3 length 0x11f': (0xf56df77e57f7806f, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x13f length 0x4': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x13f length 0x8': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x13f length 0xff': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x0 length 0x13f': (0xdeadbeefcafef00d, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000000 length 0x4': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000000 length 0x8': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000000 length 0xff': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x0 length 0x80000000': (0xdeadbeefcafef00d, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3 length 0x80000000': (0xf56df77e57f7806f, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3c length 0x80000000': (0xd123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000003 length 0x8': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000003 length 0xff': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x0 length 0x80000003': (0xdeadbeefcafef00d, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3 length 0x80000003': (0xf56df77e57f7806f, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3c length 0x80000003': (0xd123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x1204 length 0x4': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x1204 length 0x8': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x1204 length 0xff': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x0 length 0x1204': (0xdeadbeefcafef00d, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3 length 0x1204': (0xf56df77e57f7806f, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0xffffff05 length 0x4': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0xffffff05 length 0x8': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0xffffff05 length 0xff': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x0 length 0xffffff05': (0xdeadbeefcafef00d, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3 length 0xffffff05': (0xf56df77e57f7806f, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x100 length 0x11f': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x100 length 0x13f': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x100 length 0x140': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x101 length 0x11f': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x101 length 0x13f': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x101 length 0x140': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x11f length 0x11f': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x11f length 0x13f': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x11f length 0x140': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x13f length 0x101': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x13f length 0x11f': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x13f length 0x13f': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x13f length 0x140': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0x6737927a9242d946 into 0x5b788b51d93ab3a at 0x3231d920 length 0x417532cb': (0x5b788b51d93ab3a, "DWIDE"),
    'bfi.b64 0x269d883b822ac64a into 0x2e1fdc0fefe9ce4c at 0x358ebe14 length 0xd7aaecd6': (0x2e1fdc0fefe9ce4c, "DWIDE"),
    'bfi.b64 0x6bcddee4eefcc789 into 0x7ed8dce7366d1907 at 0x7df919 length 0x8b37f18e': (0x7ed8dce7366d1907, "DWIDE"),
    'bfi.b64 0x541cbf743281996e into 0x913e565ac120bbac at 0x45a14132 length 0x2b430439': (0x913e565ac120bbac, "DWIDE"),
    'bfi.b64 0x6bbc9fa76962642e into 0xf0359c70d4049101 at 0x1732723d length 0x3e085097': (0xf0359c70d4049101, "DWIDE"),
    'bfi.b64 0x329f73a0ea28ef4a into 0x9124c1164c190afc at 0x34f8be1a length 0x1de8aefd': (0x9124c1164c190afc, "DWIDE"),
    'bfi.b64 0x8df509bd62043398 into 0xd531a642839c995e at 0x74535a07 length 0x47a6789e': (0xd531a642839c995e, "DWIDE"),
    'bfi.b64 0x81cbe8afebc09c24 into 0x5bd286dc66d9504c at 0xdced8624 length 0x90c49fb0': (0x5bd286dc66d9504c, "DWIDE"),
    'bfi.b64 0x278c4d2453d94f88 into 0xd07da7b3e020c4f8 at 0x83723930 length 0xecfb5683': (0xd07da7b3e020c4f8, "DWIDE"),
    'bfi.b64 0xb46d8de9a40cc4d4 into 0x802b68ea8e26eeaa at 0xdff6d119 length 0x665bde9c': (0x802b68ea8e26eeaa, "DWIDE"),
    'bfi.b64 0x8692fda0085905b5 into 0x80c5ffd133d24586 at 0x4dc47b23 length 0xcc56610f': (0x80c5ffd133d24586, "DWIDE"),
    'bfi.b64 0x4ba213592669d18b into 0x1f141bccbf22d9b8 at 0x2c107617 length 0x4ae52b25': (0x1f141bccbf22d9b8, "DWIDE"),
    'bfi.b64 0x5f820e06a2a9fa84 into 0xfd079914ae13a927 at 0x8da2f016 length 0xfc57b621': (0xfd079914ae13a927, "DWIDE"),
    'bfi.b64 0xef3721b6a2c30269 into 0xd3f21c503c1f1972 at 0x665f5607 length 0x88cd1a8c': (0xd3f21c503c1f1972, "DWIDE"),
    'bfi.b64 0xb0ad69e50af2c4dd into 0xbf6afcaad114228a at 0x7522f020 length 0x504ec948': (0xbf6afcaad114228a, "DWIDE"),
    'bfi.b64 0xb14f7c72a733709c into 0x6599c2259be1ad83 at 0xf954250d length 0x31297172': (0x6599c2259be1ad83, "DWIDE"),
    'bfi.b64 0xce35e756184d9fb2 into 0x789048bfc10654e7 at 0x3d121d16 length 0xbff2633e': (0x789048bfc10654e7, "DWIDE"),
    'bfi.b64 0xf5f8e648773a20e7 into 0xb6804b10f169a883 at 0x38313901 length 0x2d25e6fa': (0xb6804b10f169a883, "DWIDE"),
    'bfi.b64 0x9a7362643f96fd20 into 0x440c2d149c8a6af9 at 0x6313020c length 0xf09a5312': (0x440c2d149c8a6af9, "DWIDE"),
    'bfi.b64 0xc4763784f4512631 into 0x75d5aeeaeb7bb698 at 0x4dacb12e length 0xc1d35ae2': (0x75d5aeeaeb7bb698, "DWIDE"),
    'bfi.b64 0x661741f4a64d85b4 into 0x9b016440d648ab45 at 0x6f263917 length 0x3e0204be': (0x9b016440d648ab45, "DWIDE"),
    'bfi.b64 0xc2a96ae6b4224819 into 0x451e22370335d05c at 0x9abace31 length 0x35df058a': (0x451e22370335d05c, "DWIDE"),
    'bfi.b64 0xb62187681fc9ed27 into 0xe00220f2d33cc886 at 0xa719cf00 length 0xc7402d6e': (0xe00220f2d33cc886, "DWIDE"),
    'bfi.b64 0xe0fa84bf918d6825 into 0x1bf61630c8eb0df8 at 0xde727c2b length 0xb6f2a0ed': (0x1bf61630c8eb0df8, "DWIDE"),
    'bfi.b64 0x2e7e1e71ed93757e into 0xb37993db844b8a72 at 0xe49131a length 0x86b5520c': (0xb37993db844b8a72, "DWIDE"),
    'bfi.b64 0x22a57dcb5d46c25b into 0x74d2087a448af57e at 0x3f26f026 length 0xe1ca1a37': (0x74d2087a448af57e, "DWIDE"),
    'bfi.b64 0x8e832c56dd16ab63 into 0x796f3f5e7c5f7d3a at 0x8d3fb607 length 0x56263c02': (0x796f3f5e7c5f7d3a, "DWIDE"),
    'bfi.b64 0x9e2a32f925c82bfc into 0x5f524907fabd1779 at 0xd2b04e3c length 0x727fc816': (0x5f524907fabd1779, "DWIDE"),
    'bfi.b64 0x4200698b85d66e85 into 0xd32a429bb6e57c6f at 0xbff8703a length 0x15bfdf65': (0xd32a429bb6e57c6f, "DWIDE"),
    'bfi.b64 0x11bfa5024433d0e3 into 0x4f2d62d803b3f6c9 at 0x420bfb12 length 0x2cfbaa04': (0x4f2d62d803b3f6c9, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000003 in a .s32 length 0xffffff05': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000003 length 0xffffff05 in a .s32': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000003 in a .s32 length 0xffffff05 in a .s32': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000003 in a .b32 length 0xffffff05': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000003 length 0xffffff05 in a .b32': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x80000003 in a .b32 length 0xffffff05 in a .b32': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .x of a .v2 .u32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .x of a .v2 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .x of a .v2 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .y of a .v2 .u32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .y of a .v2 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .y of a .v2 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .x of a .v4 .u32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .x of a .v4 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .x of a .v4 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .y of a .v4 .u32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .y of a .v4 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .y of a .v4 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .z of a .v4 .u32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .z of a .v4 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .z of a .v4 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .w of a .v4 .u32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .w of a .v4 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .w of a .v4 .u32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .x of a .v2 .s32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .x of a .v2 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .x of a .v2 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .y of a .v2 .s32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .y of a .v2 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .y of a .v2 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .x of a .v4 .s32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .x of a .v4 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .x of a .v4 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .y of a .v4 .s32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .y of a .v4 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .y of a .v4 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .z of a .v4 .s32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .z of a .v4 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .z of a .v4 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .w of a .v4 .s32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .w of a .v4 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .w of a .v4 .s32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .x of a .v2 .b32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .x of a .v2 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .x of a .v2 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .y of a .v2 .b32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .y of a .v2 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .y of a .v2 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .x of a .v4 .b32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .x of a .v4 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .x of a .v4 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .y of a .v4 .b32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .y of a .v4 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .y of a .v4 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .z of a .v4 .b32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .z of a .v4 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .z of a .v4 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 in component .w of a .v4 .b32 length 0x105': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x8 length 0x105 in component .w of a .v4 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 8 length 0x105 in component .w of a .v4 .b32': (0xadbeefcafef00def, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3f800000 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x3f800000 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x40400000 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x40400000 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x40a00000 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x40a00000 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x41000000 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x41000000 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x41f80000 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x41f80000 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x42200000 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x42200000 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0xbf800000 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0xbf800000 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x40a00004 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x40a00004 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x7fc00000 in a .b32 written by ld.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x7fc00000 in a .b32 written by ld.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x3f800000 in a .b32 written by add.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x3f800000 in a .b32 written by add.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x40400000 in a .b32 written by add.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x40400000 in a .b32 written by add.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x40a00000 in a .b32 written by add.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x40a00000 in a .b32 written by add.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x41000000 in a .b32 written by add.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x41000000 in a .b32 written by add.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x41f80000 in a .b32 written by add.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x41f80000 in a .b32 written by add.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x42200000 in a .b32 written by add.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x42200000 in a .b32 written by add.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0xbf800000 in a .b32 written by add.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0xbf800000 in a .b32 written by add.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x40a00004 in a .b32 written by add.f32 length 0x9': (0x123456789abcdef, "DWIDE"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x2 length 0x40a00004 in a .b32 written by add.f32': (0x7ab6fbbf2bfbc037, "DWIDE"),
    # DCOMP: with `.b32`, `c` in a component other than the first gives `b`; listed where
    # that differs from the section.
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v2 .u32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v2 .u32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v2 .u32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v2 .u32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v2 .u32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v2 .u32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v4 .u32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v4 .u32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v4 .u32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v4 .u32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v4 .u32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v4 .u32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .z of a .v4 .u32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .z of a .v4 .u32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .z of a .v4 .u32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .z of a .v4 .u32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .z of a .v4 .u32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .z of a .v4 .u32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .w of a .v4 .u32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .w of a .v4 .u32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .w of a .v4 .u32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .w of a .v4 .u32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .w of a .v4 .u32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .w of a .v4 .u32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v2 .s32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v2 .s32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v2 .s32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v2 .s32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v2 .s32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v2 .s32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v4 .s32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v4 .s32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v4 .s32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v4 .s32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v4 .s32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v4 .s32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .z of a .v4 .s32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .z of a .v4 .s32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .z of a .v4 .s32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .z of a .v4 .s32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .z of a .v4 .s32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .z of a .v4 .s32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .w of a .v4 .s32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .w of a .v4 .s32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .w of a .v4 .s32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .w of a .v4 .s32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .w of a .v4 .s32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .w of a .v4 .s32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v2 .b32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v2 .b32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v2 .b32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v2 .b32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v2 .b32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v2 .b32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v4 .b32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v4 .b32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v4 .b32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v4 .b32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v4 .b32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .y of a .v4 .b32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .z of a .v4 .b32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .z of a .v4 .b32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .z of a .v4 .b32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .z of a .v4 .b32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .z of a .v4 .b32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .z of a .v4 .b32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .w of a .v4 .b32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .w of a .v4 .b32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .w of a .v4 .b32 length 0x20': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .w of a .v4 .b32 length const 32': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .w of a .v4 .b32 length 0x8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x1c in component .w of a .v4 .b32 length const 8': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .y of a .v4 .u32 length 0x8 in component .z of a .v4 .u32 (one vector register)': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .y of a .v4 .u32 length 0x20 in component .z of a .v4 .u32 (one vector register)': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x3 in component .z of a .v4 .u32 length 0x8 in component .w of a .v4 .u32 (one vector register)': (0x89abcdef, "DCOMP"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x0 in component .z of a .v4 .u32 length 0x20 in component .w of a .v4 .u32 (one vector register)': (0x89abcdef, "DCOMP"),
    # D1: under a guard that does not hold, the second component of a `.v2` register gets
    # the value of the first.
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x5 length 0xb to a component under a false guard': (0x11111111, "D1"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 11 to a component under a false guard': (0x11111111, "D1"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x5 length 0xb to a component under a false guard with registers .u32, .b32, .b32': (0x11111111, "D1"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x5 length 0xb to a component under a false guard with registers .s32, .b32, .b32': (0x11111111, "D1"),
    'bfi.b32 0xcafef00d into 0x89abcdef at 0x5 length 0xb to a component under a false guard with registers .f32, .b32, .b32': (0x11111111, "D1"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x5 length 0xb to a component under a false guard': (0x1111111111111111, "D1"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at const 5 length const 11 to a component under a false guard': (0x1111111111111111, "D1"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x5 length 0xb to a component under a false guard with registers .u64, .b64, .b64': (0x1111111111111111, "D1"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x5 length 0xb to a component under a false guard with registers .s64, .b64, .b64': (0x1111111111111111, "D1"),
    'bfi.b64 0xdeadbeefcafef00d into 0x123456789abcdef at 0x5 length 0xb to a component under a false guard with registers .f64, .b64, .b64': (0x1111111111111111, "D1"),
}

# name -> (what the device gives, the entry of docs/deviations.md), with the optimizer of the
# assembler on only (`bfi.py -O3`).
DEVIATES_O3 = {
    # DO3: `bfi.b32` with a constant start from 1 to 30 other than 8, 16 and 24, and a
    # constant length of 32 or more, inserts as many bits as the length modulo 32; the
    # section inserts every bit from the start to the msb.
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 34': (0x89abcdeb, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 35': (0x89abcdeb, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 36': (0x89abcdfb, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 37': (0x89abcddb, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 38': (0x89abcd9b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 39': (0x89abcd1b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 40': (0x89abcc1b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 41': (0x89abcc1b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 42': (0x89abc81b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 43': (0x89abc01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 44': (0x89abc01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 45': (0x89abe01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 46': (0x89abe01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 47': (0x89abe01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 48': (0x89abe01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 49': (0x89a9e01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 50': (0x89ade01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 51': (0x89ade01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 52': (0x89bde01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 53': (0x89bde01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 54': (0x89fde01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 55': (0x89fde01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 56': (0x89fde01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 57': (0x89fde01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 58': (0x8dfde01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 59': (0x85fde01b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 66': (0x89abcdeb, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 67': (0x89abcdeb, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 68': (0x89abcdfb, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 69': (0x89abcddb, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 1 length const 70': (0x89abcd9b, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 34': (0x89abcde7, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 35': (0x89abcdf7, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 36': (0x89abcdf7, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 37': (0x89abcdb7, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 38': (0x89abcd37, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 39': (0x89abcc37, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 40': (0x89abcc37, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 41': (0x89abc837, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 42': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 43': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 44': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 45': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 46': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 47': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 48': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 49': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 50': (0x89abc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 51': (0x89bbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 52': (0x89bbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 53': (0x89fbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 54': (0x89fbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 55': (0x89fbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 56': (0x8bfbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 57': (0x8bfbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 58': (0x8bfbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 59': (0x8bfbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 60': (0xabfbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 61': (0xabfbc037, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 66': (0x89abcde7, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 67': (0x89abcdf7, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 68': (0x89abcdf7, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 69': (0x89abcdb7, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 2 length const 70': (0x89abcd37, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 34': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 35': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 36': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 37': (0x89abcd6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 38': (0x89abcc6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 39': (0x89abcc6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 40': (0x89abc86f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 41': (0x89abc06f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 42': (0x89abc06f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 43': (0x89abc06f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 44': (0x89ab806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 45': (0x89ab806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 46': (0x89ab806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 47': (0x89ab806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 48': (0x89af806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 49': (0x89a7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 50': (0x89b7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 51': (0x89b7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 52': (0x89f7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 53': (0x89f7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 54': (0x89f7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 55': (0x8bf7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 56': (0x8ff7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 57': (0x87f7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 58': (0x97f7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 59': (0x97f7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 60': (0xd7f7806f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 66': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 67': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 68': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 69': (0x89abcd6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 3 length const 70': (0x89abcc6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 33': (0x89abcdff, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 34': (0x89abcddf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 35': (0x89abcddf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 36': (0x89abcddf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 37': (0x89abccdf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 38': (0x89abccdf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 39': (0x89abc8df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 40': (0x89abc0df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 41': (0x89abc0df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 42': (0x89abc0df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 43': (0x89ab80df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 44': (0x89ab00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 45': (0x89ab00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 46': (0x89ab00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 47': (0x89af00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 48': (0x89af00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 49': (0x89af00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 50': (0x89af00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 51': (0x89ef00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 52': (0x89ef00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 53': (0x89ef00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 54': (0x8bef00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 55': (0x8fef00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 56': (0x8fef00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 57': (0x8fef00df, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 65': (0x89abcdff, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 66': (0x89abcddf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 67': (0x89abcddf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 68': (0x89abcddf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 69': (0x89abccdf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 4 length const 70': (0x89abccdf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 34': (0x89abcdaf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 35': (0x89abcdaf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 36': (0x89abcdaf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 37': (0x89abcdaf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 38': (0x89abc9af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 39': (0x89abc1af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 40': (0x89abc1af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 41': (0x89abc1af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 42': (0x89ab81af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 43': (0x89ab01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 44': (0x89aa01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 45': (0x89aa01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 46': (0x89ae01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 47': (0x89ae01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 48': (0x89be01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 49': (0x899e01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 50': (0x89de01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 51': (0x89de01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 52': (0x89de01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 53': (0x8bde01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 54': (0x8fde01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 55': (0x8fde01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 56': (0x9fde01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 57': (0x9fde01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 58': (0xdfde01af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 66': (0x89abcdaf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 67': (0x89abcdaf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 68': (0x89abcdaf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 69': (0x89abcdaf, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 5 length const 70': (0x89abc9af, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 34': (0x89abcd6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 35': (0x89abcd6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 36': (0x89abcf6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 37': (0x89abcb6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 38': (0x89abc36f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 39': (0x89abc36f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 40': (0x89abc36f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 41': (0x89ab836f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 42': (0x89ab036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 43': (0x89aa036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 44': (0x89a8036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 45': (0x89ac036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 46': (0x89ac036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 47': (0x89bc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 48': (0x89bc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 49': (0x89bc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 50': (0x89bc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 51': (0x89bc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 52': (0x8bbc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 53': (0x8fbc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 54': (0x8fbc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 55': (0x9fbc036f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 66': (0x89abcd6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 67': (0x89abcd6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 68': (0x89abcf6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 69': (0x89abcb6f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 6 length const 70': (0x89abc36f, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 34': (0x89abccef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 35': (0x89abceef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 36': (0x89abceef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 37': (0x89abc6ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 38': (0x89abc6ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 39': (0x89abc6ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 40': (0x89ab86ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 41': (0x89ab06ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 42': (0x89aa06ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 43': (0x89a806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 44': (0x89a806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 45': (0x89a806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 46': (0x89b806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 47': (0x89b806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 48': (0x89f806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 49': (0x897806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 50': (0x897806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 51': (0x8b7806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 52': (0x8f7806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 53': (0x8f7806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 54': (0x9f7806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 55': (0xbf7806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 56': (0xff7806ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 66': (0x89abccef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 67': (0x89abceef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 68': (0x89abceef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 69': (0x89abc6ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 7 length const 70': (0x89abc6ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 33': (0x89abcfef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 34': (0x89abcbef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 35': (0x89abcbef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 36': (0x89abdbef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 37': (0x89abdbef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 38': (0x89ab9bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 39': (0x89ab1bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 40': (0x89aa1bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 41': (0x89a81bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 42': (0x89a81bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 43': (0x89a01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 44': (0x89a01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 45': (0x89a01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 46': (0x89e01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 47': (0x89e01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 48': (0x89e01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 49': (0x89e01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 50': (0x8de01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 51': (0x8de01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 52': (0x9de01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 53': (0xbde01bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 65': (0x89abcfef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 66': (0x89abcbef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 67': (0x89abcbef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 68': (0x89abdbef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 69': (0x89abdbef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 9 length const 70': (0x89ab9bef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 34': (0x89abc5ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 35': (0x89abd5ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 36': (0x89abf5ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 37': (0x89abb5ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 38': (0x89ab35ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 39': (0x89aa35ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 40': (0x89a835ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 41': (0x89a835ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 42': (0x89a035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 43': (0x89a035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 44': (0x898035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 45': (0x89c035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 46': (0x89c035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 47': (0x89c035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 48': (0x8bc035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 49': (0x8bc035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 50': (0x8bc035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 51': (0x9bc035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 52': (0xbbc035ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 66': (0x89abc5ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 67': (0x89abd5ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 68': (0x89abf5ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 69': (0x89abb5ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 10 length const 70': (0x89ab35ef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 34': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 35': (0x89abedef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 36': (0x89abedef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 37': (0x89ab6def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 38': (0x89aa6def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 39': (0x89a86def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 40': (0x89a86def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 41': (0x89a06def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 42': (0x89a06def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 43': (0x89806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 44': (0x89806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 45': (0x89806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 46': (0x89806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 47': (0x8b806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 48': (0x8f806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 49': (0x87806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 50': (0x97806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 51': (0xb7806def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 66': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 67': (0x89abedef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 68': (0x89abedef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 69': (0x89ab6def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 11 length const 70': (0x89aa6def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 33': (0x89abddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 34': (0x89abddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 35': (0x89abddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 36': (0x89abddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 37': (0x89aaddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 38': (0x89a8ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 39': (0x89a8ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 40': (0x89a0ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 41': (0x89a0ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 42': (0x8980ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 43': (0x8980ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 44': (0x8900ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 45': (0x8900ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 46': (0x8b00ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 47': (0x8f00ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 48': (0x8f00ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 49': (0x8f00ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 50': (0xaf00ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 65': (0x89abddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 66': (0x89abddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 67': (0x89abddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 68': (0x89abddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 69': (0x89aaddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 12 length const 70': (0x89a8ddef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 33': (0x89abedef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 34': (0x89abadef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 35': (0x89abadef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 36': (0x89abadef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 37': (0x89a9adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 38': (0x89a9adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 39': (0x89a1adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 40': (0x89a1adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 41': (0x8981adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 42': (0x8981adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 43': (0x8901adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 44': (0x8801adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 45': (0x8a01adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 46': (0x8e01adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 47': (0x8e01adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 48': (0x9e01adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 49': (0x9e01adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 65': (0x89abedef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 66': (0x89abadef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 67': (0x89abadef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 68': (0x89abadef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 69': (0x89a9adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 13 length const 70': (0x89a9adef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 34': (0x89ab4def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 35': (0x89ab4def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 36': (0x89ab4def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 37': (0x89ab4def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 38': (0x89a34def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 39': (0x89a34def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 40': (0x89834def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 41': (0x89834def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 42': (0x89034def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 43': (0x88034def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 44': (0x88034def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 45': (0x8c034def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 46': (0x8c034def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 47': (0x9c034def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 66': (0x89ab4def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 67': (0x89ab4def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 68': (0x89ab4def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 69': (0x89ab4def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 14 length const 70': (0x89a34def, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 34': (0x89aacdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 35': (0x89aacdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 36': (0x89aecdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 37': (0x89a6cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 38': (0x89a6cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 39': (0x8986cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 40': (0x8986cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 41': (0x8906cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 42': (0x8806cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 43': (0x8806cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 44': (0x8806cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 45': (0x8806cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 46': (0x9806cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 47': (0xb806cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 48': (0xf806cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 66': (0x89aacdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 67': (0x89aacdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 68': (0x89aecdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 69': (0x89a6cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 15 length const 70': (0x89a6cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 34': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 35': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 36': (0x89bbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 37': (0x899bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 38': (0x899bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 39': (0x891bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 40': (0x881bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 41': (0x881bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 42': (0x881bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 43': (0x801bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 44': (0x801bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 45': (0xa01bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 66': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 67': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 68': (0x89bbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 69': (0x899bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 17 length const 70': (0x899bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 33': (0x89afcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 34': (0x89a7cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 35': (0x89b7cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 36': (0x89b7cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 37': (0x89b7cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 38': (0x8937cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 39': (0x8837cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 40': (0x8837cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 41': (0x8837cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 42': (0x8037cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 43': (0x8037cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 44': (0x8037cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 65': (0x89afcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 66': (0x89a7cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 67': (0x89b7cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 68': (0x89b7cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 69': (0x89b7cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 18 length const 70': (0x8937cdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 34': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 35': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 36': (0x89ebcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 37': (0x896bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 38': (0x886bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 39': (0x886bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 40': (0x886bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 66': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 67': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 68': (0x89ebcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 69': (0x896bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 19 length const 70': (0x886bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 33': (0x89bbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 34': (0x899bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 35': (0x89dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 36': (0x89dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 37': (0x88dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 38': (0x88dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 39': (0x88dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 40': (0x80dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 41': (0x80dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 42': (0x80dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 43': (0x80dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 65': (0x89bbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 66': (0x899bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 67': (0x89dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 68': (0x89dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 69': (0x88dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 20 length const 70': (0x88dbcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 34': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 35': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 36': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 37': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 38': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 39': (0x81abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 40': (0x81abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 41': (0x81abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 42': (0x81abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 66': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 67': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 68': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 69': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 21 length const 70': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 33': (0x89ebcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 34': (0x896bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 35': (0x896bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 36': (0x8b6bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 37': (0x8b6bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 38': (0x836bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 39': (0x836bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 40': (0x836bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 41': (0x836bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 65': (0x89ebcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 66': (0x896bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 67': (0x896bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 68': (0x8b6bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 69': (0x8b6bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 22 length const 70': (0x836bcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 34': (0x88abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 35': (0x8aabcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 36': (0x8eabcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 37': (0x86abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 38': (0x86abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 39': (0x86abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 40': (0x86abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 66': (0x88abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 67': (0x8aabcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 68': (0x8eabcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 69': (0x86abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 23 length const 70': (0x86abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 33': (0x8babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 34': (0x8babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 35': (0x8babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 36': (0x9babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 37': (0x9babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 38': (0x9babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 65': (0x8babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 66': (0x8babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 67': (0x8babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 68': (0x9babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 69': (0x9babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 25 length const 70': (0x9babcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 33': (0x8dabcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 34': (0x85abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 35': (0x95abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 36': (0xb5abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 37': (0xb5abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 65': (0x8dabcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 66': (0x85abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 67': (0x95abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 68': (0xb5abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 26 length const 69': (0xb5abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 33': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 34': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 35': (0xa9abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 36': (0xe9abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 65': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 66': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 67': (0xa9abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 27 length const 68': (0xe9abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 28 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 28 length const 33': (0x99abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 28 length const 34': (0x99abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 28 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 28 length const 65': (0x99abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 28 length const 66': (0x99abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 29 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 29 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 30 length const 32': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 30 length const 33': (0xc9abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 30 length const 64': (0x89abcdef, "DO3"),
    'bfi.b32 0xcafef00d into 0x89abcdef at const 30 length const 65': (0xc9abcdef, "DO3"),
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
        lines.append(f" .reg .{t} %f_{t}, %a_{t}, %b_{t};")
        if t != "f16x2":
            lines.append(f" .reg .v2 .{t} %vf_{t}, %va_{t}, %vb_{t};")
    for t in FIELD_REGS:
        lines.append(f" .reg .{t} %c_{t}, %d_{t};")
        lines.append(f" .reg .v2 .{t} %k2c_{t}, %k2d_{t};")
        lines.append(f" .reg .v4 .{t} %k4c_{t}, %k4d_{t};")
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

    def source(k, which, rt, vec_written):
        """The operand text of a source, and the lines that load it."""
        o = k[which]
        w = width_of(k, which)
        if o[0] in ("int", "warp", "f32", "f64", "dec"):
            return text(o)
        reg = f"%{which}_{rt}"
        if o[0] == "cregk":
            # The other components are written first, then the one that is read; for `d`
            # in the vector register of `c`, only its own component.
            _, v, comp, n, vt = o
            reg = f"%{which}_{vt}"
            load(w, reg, bits(w, o))
            vec = f"%k{n}c_{vt}" if k.get("pair") else f"%k{n}{which}_{vt}"
            others = [x for x in "xyzw"[:n] if x != comp] if vec not in vec_written else []
            vec_written.add(vec)
            body.append(" " + " ".join(f"mov.b32 {vec}.{x}, 0x55;" for x in others) +
                        f" mov.b32 {vec}.{comp}, {reg};")
            return f"{vec}.{comp}"
        if o[0] == "creg":
            load(w, reg, bits(w, o))
            comp = "x" if which == "a" else "y"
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
        rd, ra, rb = k["regs"]
        rc, rdd = k["fregs"]
        written = set()
        ops = {}
        for which, rt in zip(SOURCES, (ra, rb, rc, rdd)):
            ops[which] = ops[k[which]] if isinstance(k[which], str) else source(k, which, rt, written)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        put, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        if k["dst"].startswith("same_"):
            dst = ops[k["dst"][-1]]
        elif k["dst"] == "reg":
            dst = f"%f_{rd}"
        else:
            dst = f"%vf_{rd}.{put}"
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %vf_{rd}.{other}, {FIRST & (2**w - 1)};")
        if not k["dst"].startswith("same_"):
            body.append(f" mov.b{w} {dst}, {before(k)};")
        body.append(f" {guard}bfi.{t} {dst}, {ops['a']}, {ops['b']}, {ops['c']}, {ops['d']};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{16 * i}], %o{w};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %o{w}, %vf_{rd}.{other}; st.global.b{w} [%buf+OUT+{16 * i + 8}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "bfi.ptx"), os.path.join(TMP, "bfi.o")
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
    record = "--record" in sys.argv
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
    fail, used, seen_names, unmasked, gives_b = 0, set(), set(), 0, 0
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if beyond(k) and not record:
            # DWIDE: the device gives the block without its two masks, for every such case.
            if d == nomask(k):
                unmasked += 1
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, the block without the masks {nomask(k):#x} (DWIDE)")
                fail = 1
        if later(k) and k["guard"] is not False and not record:
            # DCOMP: the device gives `b`, for every such case.
            if d == value_of(k, "b"):
                gives_b += 1
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, b is {value_of(k, 'b'):#x} (DCOMP)")
                fail = 1
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        w = WIDTH[k["t"]]
        kept = k["dst"] not in ("comp", "first") or other == FIRST & (2**w - 1)
        if record:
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
    if not record:
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
        print(f"ok    DWIDE: {unmasked} cases of .b64 with c or d above 255 give the block without its two masks")
        print(f"ok    DCOMP: {gives_b} cases of .b32 with c in a component other than the first give b")
        print(f"ok    cases: {len(CASES)}, {sum(1 for k in CASES if k['t'] == 'b32')} of .b32 and "
              f"{sum(1 for k in CASES if k['t'] == 'b64')} of .b64")
    return fail


if __name__ == "__main__":
    sys.exit(main())
