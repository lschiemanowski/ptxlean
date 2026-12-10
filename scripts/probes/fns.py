#!/usr/bin/env python3
"""`fns` on the device (PTX ISA 9.7.1.18).

```
fns.b32 d, mask, base, offset;
```

"Given a 32-bit value mask and an integer value base (between 0 and 31), find the n-th
(given by offset) set bit in mask from the base bit, and store the bit position in d. If
not found, store 0xffffffff in d." "Operand base must be <= 31, otherwise behavior is
undefined." The semantics block:

```
d = 0xffffffff;
if (offset == 0) {
    if (mask[base] == 1) {
        d = base;
    }
} else {
    pos = base;
    count = |offset| - 1;
    inc = (offset > 0) ? 1 : -1;

    while ((pos >= 0) && (pos < 32)) {
        if (mask[pos] == 1) {
            if (count == 0) {
              d = pos;
              break;
           } else {
               count = count - 1;
           }
        }
        pos = pos + inc;
    }
}
```

This runs `fns` on the local GPU and compares every result with what the section says.
The reference is computed here, from the semantics block line by line (`block`), not from
the model. `base` is read as an unsigned 32-bit number, as `PTXLean/Instructions/Fns.lean`
reads it, and `offset` as a signed one; a `base` above 31 (so also a negative number in an
`.s32` register) has no defined behaviour, and what the device gives there is printed as
an observation and compared with nothing. What the device gives for the cases in which the
instruction is executed and whose form the model defines is written into
`Tests/Instructions/FnsVectors.lean` (`scripts/probes/fns-vectors.py`), where the model's
value is checked against it.

How a run is made: `fns.py` assembles each module with `ptxas -O0 -arch=sm_120`, the
toolchain the model is of (`docs/design.md`, 9.1); `fns.py -O3` assembles the same modules
with `ptxas -O3`. Both load the image with the driver (`kernelrun.c`) and launch one thread.
The gate runs `fns.py` (`units/9.7.1.18.unit`, `probes`); the `-O3` run is made by hand
(`scripts/gpu.sh python3 scripts/probes/fns.py -O3`). A difference that only `-O3` shows is
listed in `DEVIATES_O3` and is outside the model.

The grid (`M` is a mask, `B` a base, `O` an offset):

* the full grid: the masks 0, `0xffffffff`, the single bits 0, 15 and 31, `0xaaaaaaaa`,
  `0x55555555` and three random words of a fixed seed (10 masks), every `B` from 0 to 31 and
  every `O` from -33 to 33, all three in registers (`.b32`, `.u32`, `.s32`): 21,440 cases;
* the edges of `offset`: -2147483648, -2147483647, -65, -64, -63, 63, 64, 65, 100,
  2147483646 and 2147483647, with the ten masks and the bases 0, 1, 16, 30 and 31: 550 cases;
* constants: each of the seven combinations of constants among the three sources, with the
  four examples of the section (`0xaaaaaaaa` with the bases 3 and 2 and the offsets 1 and
  -1) and four more, so that the examples themselves run as the section writes them, every
  source a constant; constants outside the types: an `offset` of `0x80000000`,
  `0xffffffff`, `0x100000001` and `-2147483649` (whose low 32 bits are read), and
  -2147483648 also written `-2147483648` and `2147483648`, a `mask` of `0x1aaaaaaaa`, `-1`,
  `0f3F800000` (the bits of 1.0), `-6` and `WARP_SZ`, and a `base` of `0x100000003` and
  `WARP_SZ - 1`; and `fns.b32 d, 0f3F800000, 23, 0`, every source a constant;
* registers of the types each source takes, those the core's check for its type takes:
  `mask` and `base` in `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2` registers, `offset` in
  `.s32`, `.u32` and `.b32` registers (`0xffffffff` among them, -1), with six triples each;
  the destination in a `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2` register; `mask`
  written by `ld.global.f32` and by `add.f32` of zero to that;
* components of vector registers: `mask` in each component of a `.v4 .b32` register, `base`
  and `offset` in each component of `.v4` registers of `.u32`, `.s32` and `.b32`, and the
  three in components of one `.v4 .s32` register;
* the destination as `mask`, as `base` and as `offset` (each a `.b32` register);
* a guard that holds and one that does not, with a register as destination, and a component
  of a `.v2 .b32` register as destination, the first and the second, with a guard and
  without (D1 for a guard that does not hold);
* `base` above 31, as observations: 32, 33, 63, 255, `0x7fffffff`, `0x80000000` and
  `0xffffffff` in `.u32` and `.s32` registers, and 32, 33 and -1 as constants, with masks
  and offsets around them.

How many cases there are is printed at the end (`cases`).

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says** (observed 2026-12-10, RTX 5090,
CUDA 13.2): with `offset` -2147483648 and `base` in 0..31 the device gives 0, where the
block gives `0xffffffff` (`docs/deviations.md`, D35): every such case is checked to give 0
(`smallest`), 62 of them, with `ptxas -O0` and `-O3` alike. Under a guard that does not
hold, a component of a vector register as destination gets the first component (D1); those
cases are listed in `DEVIATES`. Such a case is `ok` as long as the device gives what was
recorded, and fails when a later toolkit changes it, so that the form can then be defined.
With `-O3` the device gave the same as with `-O0` for every case, so `DEVIATES_O3` is
empty.

  fns.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  fns.py --record   print what the device gives beside what the section says
  fns.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

SOURCES = ("mask", "base", "offset")
# The register types each source takes: those the core's check for the operand's type takes
# (`Sem.canRead`): `mask` and `base` read as `.b32`, any type of 32 bits; `offset` read as
# `.s32`, `.s32`, `.u32` and `.b32`. The destination, written as `.b32`, any type of 32 bits.
TAKES = {"mask": ["b32", "u32", "s32", "f32", "f16x2"],
         "base": ["b32", "u32", "s32", "f32", "f16x2"], "offset": ["s32", "u32", "b32"]}
DTYPES = ["b32", "u32", "s32", "f32", "f16x2"]
# The vector registers of each source's components: integer and bit-size types.
VTYPES = {"mask": ["b32"], "base": ["b32", "u32", "s32"], "offset": ["s32", "u32", "b32"]}


def r(v, rt=None): return ("reg", v, rt)            # a register of the type `rt`
def k(v, comp, rt): return ("comp", v, comp, rt)     # component `comp` of a `.v4 .rt` register
def c(v): return ("int", v)                         # an integer constant, written in decimal
def hx(v): return ("hex", v)                        # an integer constant, written in hex
def f32(bits): return ("f32", bits)                 # `0fXXXXXXXX`
WARP = ("warp", 32)                                 # `WARP_SZ`
WARP1 = ("warp1", 31)                               # `WARP_SZ-1`

DEFAULT = {"mask": "b32", "base": "u32", "offset": "s32"}


def case(m, b, o, dst="reg", guard=None, fl=None, pair=False, dt="b32"):
    """One instruction: `fns.b32 d, m, b, o`. `dst` is a `.b32` register (`reg`), the second
    component of a `.v2 .b32` register (`comp`), its first component (`first`), or the
    register of `mask`, of `base` or of `offset` (`same_mask`, `same_base`, `same_offset`).
    `guard` is None, True or False. `fl` is the floating-point instruction that writes `mask` (`ld.f32`, `add.f32`).
    With `pair` the three sources are components of one `.v4 .s32` register. `dt` is the
    type of the destination register where `dst` is `reg`."""
    return {"mask": m, "base": b, "offset": o, "dst": dst, "guard": guard, "fl": fl,
            "pair": pair, "dt": dt}


def bits(o):
    """The 32 bits a source is read as: a register holds them; an integer constant is
    "converted to the appropriate size" (4.5.1), its low bits; a single-precision constant
    is its bits."""
    return o[1] & 0xFFFFFFFF


def signed(v):
    return v - (1 << 32) if v & 0x80000000 else v


def text(o):
    kind, v = o[0], o[1]
    if kind == "int":
        return str(v)
    if kind == "hex":
        return f"{v:#x}" if v >= 0 else f"-{-v:#x}"
    if kind == "f32":
        return f"0f{v:08X}"
    if kind == "warp":
        return "WARP_SZ"
    assert kind == "warp1"
    return "WARP_SZ-1"


def block(mask, base, offset):
    """The semantics block, line by line, for `base` in 0..31 and `offset` a signed number."""
    d = 0xFFFFFFFF
    if offset == 0:
        if (mask >> base) & 1 == 1:
            d = base
    else:
        pos = base
        count = abs(offset) - 1
        inc = 1 if offset > 0 else -1
        while pos >= 0 and pos < 32:
            if (mask >> pos) & 1 == 1:
                if count == 0:
                    d = pos
                    break
                else:
                    count = count - 1
            pos = pos + inc
    return d


def undefined(kc):
    """`base`, read as an unsigned 32-bit number, is above 31: "otherwise behavior is
    undefined"."""
    return bits(kc["base"]) > 31


BEFORE, FIRST = 0x0D0C0B0A, 0x11111111


def before(kc):
    if kc["dst"] == "same_mask":
        return bits(kc["mask"])
    if kc["dst"] == "same_base":
        return bits(kc["base"])
    if kc["dst"] == "same_offset":
        return bits(kc["offset"])
    return BEFORE


def spec(kc):
    """What the section gives; None where it gives nothing (`base` above 31)."""
    if kc["guard"] is False:
        return before(kc)
    if undefined(kc):
        return None
    return block(bits(kc["mask"]), bits(kc["base"]), signed(bits(kc["offset"])))


def smallest(kc):
    """An executed case with `offset` -2147483648 and `base` in 0..31: the device gives 0,
    where the block gives `0xffffffff` (`docs/deviations.md`, D35). The model refuses a
    constant with that `.s32` value in the decoder (`Fns.smallestConstant`), and stops as
    unsupported where a register holds it (`Fns.smallest`)."""
    return kc["guard"] is not False and not undefined(kc) and bits(kc["offset"]) == 0x80000000


def defined(kc):
    """The model defines the form: not a component as destination under a guard (D1)."""
    return not (kc["dst"] in ("comp", "first") and kc["guard"] is not None)


def name(kc):
    def op(which):
        o = kc[which]
        if o[0] == "reg":
            rt = o[2] or DEFAULT[which]
            s = f"{bits(o):#x}"
            if rt != DEFAULT[which]:
                s += f" in a .{rt}"
            if which == "mask" and kc["fl"]:
                s += f" written by {kc['fl']}"
            return s
        if o[0] == "comp":
            return f"{bits(o):#x} in component .{o[2]} of a .v4 .{o[3]}"
        return f"const {text(o)}"
    where = {"reg": "" if kc["dt"] == "b32" else f" to a .{kc['dt']}", "comp": " to a component", "first": " to the first component",
             "same_mask": " to mask", "same_base": " to base", "same_offset": " to offset"}[kc["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[kc["guard"]]
    pair = " (one vector register)" if kc["pair"] else ""
    return f"fns.b32 mask {op('mask')} base {op('base')} offset {op('offset')}{pair}{where}{g}"


# ---------------------------------------------------------------------------------------
# The grid

rng = random.Random(918)
MASKS = [0, 0xFFFFFFFF, 1 << 0, 1 << 15, 1 << 31, 0xAAAAAAAA, 0x55555555] + \
        [rng.getrandbits(32) for _ in range(3)]
OFFSET_EDGES = [-2147483648, -2147483647, -65, -64, -63, 63, 64, 65, 100, 2147483646, 2147483647]

CASES = []
# The full grid.
for m in MASKS:
    for b in range(32):
        for o in range(-33, 34):
            CASES.append(case(r(m), r(b), r(o & 0xFFFFFFFF)))
# The edges of `offset`.
for m in MASKS:
    for b in (0, 1, 16, 30, 31):
        for o in OFFSET_EDGES:
            CASES.append(case(r(m), r(b), r(o & 0xFFFFFFFF)))
# Constants in each combination of positions: the examples of the section and four more.
TRIPLES = [(0xAAAAAAAA, 3, 1), (0xAAAAAAAA, 3, -1), (0xAAAAAAAA, 2, 1), (0xAAAAAAAA, 2, -1),
           (0xF0F0F0F0, 31, -5), (0x80000001, 0, 2), (0x12345678, 17, 0), (0x00010000, 16, 0)]
for m, b, o in TRIPLES:
    for combo in range(1, 8):
        ops = []
        for i, (which, v) in enumerate(zip(SOURCES, (m, b, o))):
            if combo >> i & 1:
                ops.append(hx(v) if which == "mask" else c(v))
            else:
                ops.append(r(v & 0xFFFFFFFF))
        CASES.append(case(*ops))
# Constants outside the types: the low 32 bits are read.
for o in (2147483648, 0xFFFFFFFF, 0x100000001, -2147483649):
    for m in (0xAAAAAAAA, 0xFFFFFFFF):
        CASES.append(case(r(m), r(5), hx(o)))
        CASES.append(case(hx(m), c(5), hx(o)))
# The smallest offset also as `ptxas` takes it in decimal: `-2147483648`, and `2147483648`
# outside `.s32` (D35).
for o in (-2147483648, 2147483648):
    for m in (0xAAAAAAAA, 0xFFFFFFFF):
        CASES.append(case(r(m), r(5), c(o)))
        CASES.append(case(hx(m), c(5), c(o)))
for m in (hx(0x1AAAAAAAA), hx(-1), f32(0x3F800000), c(-6), WARP):
    for b, o in ((0, 1), (5, 1), (23, 0), (29, -2), (31, -3)):
        CASES.append(case(m, r(b), r(o & 0xFFFFFFFF)))
# `0f3F800000` as `mask`, its bits: bit 23 is set.
CASES.append(case(f32(0x3F800000), c(23), c(0)))
for b in (hx(0x100000003), WARP1):
    for m, o in ((0xAAAAAAAA, 1), (0xAAAAAAAA, -2), (0x80000000, 0), (0x0000F000, -1)):
        CASES.append(case(r(m), b, r(o & 0xFFFFFFFF)))
# Registers of the types each source takes.
for which, types in TAKES.items():
    for rt in types:
        if rt == DEFAULT[which]:
            continue
        for m, b, o in ((0xAAAAAAAA, 3, 2), (0x0F0F0F0F, 20, -3), (0x80000000, 31, 0),
                        (0xFFFF0000, 10, 7), (0x00000010, 0, 1), (0x00F0F000, 18, -1)):
            ops = {"mask": r(m), "base": r(b), "offset": r(o & 0xFFFFFFFF)}
            ops[which] = r(bits(ops[which]), rt)
            CASES.append(case(ops["mask"], ops["base"], ops["offset"]))
for fl in ("ld.f32", "add.f32"):
    for m, b, o in ((0x3F800000, 23, 1), (0x3F800000, 31, -1), (0xBF800000, 0, 3),
                    (0x7FC00000, 22, 2), (0x00000001, 0, 0)):
        if fl == "add.f32" and m == 0x7FC00000:
            continue
        CASES.append(case(r(m, "b32"), r(b), r(o & 0xFFFFFFFF), fl=fl))
# Components.
for comp in "xyzw":
    for m, b, o in ((0xAAAAAAAA, 3, 2), (0x0F0F0F0F, 20, -3), (0x80000000, 31, 0)):
        CASES.append(case(k(m, comp, "b32"), r(b), r(o & 0xFFFFFFFF)))
        for rt in VTYPES["base"]:
            CASES.append(case(r(m), k(b, comp, rt), r(o & 0xFFFFFFFF)))
        for rt in VTYPES["offset"]:
            CASES.append(case(r(m), r(b), k(o & 0xFFFFFFFF, comp, rt)))
# The destination in a register of each type of 32 bits.
for dt in DTYPES[1:]:
    for m, b, o in ((0xAAAAAAAA, 3, 2), (0x0F0F0F0F, 20, -3), (0x80000000, 31, 0), (0x00000006, 1, 0)):
        CASES.append(case(r(m), r(b), r(o & 0xFFFFFFFF), dt=dt))
for m, b, o in ((0xAAAAAAAA, 3, 2), (0x0F0F0F0F, 20, -3), (0x80000000, 31, 0), (0x00F00000, 4, 4)):
    CASES.append(case(k(m, "y", "s32"), k(b, "w", "s32"), k(o & 0xFFFFFFFF, "x", "s32"), pair=True))
# The destination as a source.
for m, b, o in ((0xAAAAAAAA, 3, 2), (0x0F0F0F0F, 20, -3), (0x80000000, 31, 0), (0x00000006, 1, 0)):
    CASES.append(case(r(m), r(b), r(o & 0xFFFFFFFF), dst="same_mask"))
    CASES.append(case(r(m), r(b, "b32"), r(o & 0xFFFFFFFF), dst="same_base"))
    CASES.append(case(r(m), r(b), r(o & 0xFFFFFFFF, "b32"), dst="same_offset"))
# Guards and components as destination.
for m, b, o in ((0xAAAAAAAA, 3, 2), (0x0F0F0F0F, 20, -3)):
    for g in (True, False):
        CASES.append(case(r(m), r(b), r(o & 0xFFFFFFFF), guard=g))
    for dst in ("comp", "first"):
        for g in (None, True, False):
            CASES.append(case(r(m), r(b), r(o & 0xFFFFFFFF), dst=dst, guard=g))
# `base` above 31: observations.
for b in (32, 33, 63, 255, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
    for rt in ("u32", "s32"):
        for m, o in ((0xAAAAAAAA, 0), (0xAAAAAAAA, 1), (0xAAAAAAAA, -1), (0xFFFFFFFF, 0),
                     (0xFFFFFFFF, 1), (0xFFFFFFFF, -1), (0xFFFFFFFF, -3), (0x00000001, -1),
                     (0x80000000, 1)):
            CASES.append(case(r(m), r(b, rt), r(o & 0xFFFFFFFF)))
for b in (c(32), c(33), c(-1)):
    for m, o in ((0xFFFFFFFF, 0), (0xFFFFFFFF, 1), (0xFFFFFFFF, -1), (0x00000001, -1)):
        CASES.append(case(r(m), b, r(o & 0xFFFFFFFF)))

# Where the device does not do what the section says, with `ptxas -O0`: what it gives, and
# the entry of `docs/deviations.md`.
DEVIATES = {
    'fns.b32 mask 0xaaaaaaaa base 0x3 offset 0x2 to a component under a false guard': (0x11111111, "D1"),
    'fns.b32 mask 0xf0f0f0f base 0x14 offset 0xfffffffd to a component under a false guard': (0x11111111, "D1"),
}

# What the device gives where `base` is above 31, which the section leaves undefined: an
# observation (2026-12-10, RTX 5090, CUDA 13.2), not the definition, compared in each run.
OBSERVED = 0xFFFFFFFF

# What differs with `ptxas -O3` only (outside the model).
DEVIATES_O3 = {
}


# ---------------------------------------------------------------------------------------
# The module

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register."""
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o, %d;",
             " .reg .v2 .b32 %vd; .reg .v4 .s32 %kp;"]
    for which, types in TAKES.items():
        for rt in types:
            lines.append(f" .reg .{rt} %{which}_{rt};")
            if rt in VTYPES[which]:
                lines.append(f" .reg .v4 .{rt} %k{which}_{rt};")
    for dt in DTYPES[1:]:
        lines.append(f" .reg .{dt} %d_{dt};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(kc, which):
        o = kc[which]
        if o[0] in ("int", "hex", "f32", "warp", "warp1"):
            return text(o)
        if o[0] == "comp":
            _, v, comp, rt = o
            if kc["pair"]:
                vec, reg = "%kp", "%o"
            else:
                vec, reg = f"%k{which}_{rt}", f"%{which}_{rt}"
            body.append(f" ld.global.b32 {reg}, [%buf+{slot(v)}];")
            others = [x for x in "xyzw" if x != comp]
            if not kc["pair"]:
                body.append(" " + " ".join(f"mov.b32 {vec}.{x}, 0x55;" for x in others))
            body.append(f" mov.b32 {vec}.{comp}, {reg};")
            return f"{vec}.{comp}"
        rt = o[2] or DEFAULT[which]
        reg = f"%{which}_{rt}"
        if which == "mask" and kc["fl"]:
            body.append(f" ld.global.f32 {reg}, [%buf+{slot(o[1])}];")
            if kc["fl"] == "add.f32":
                body.append(f" add.f32 {reg}, {reg}, 0f00000000;")
            return reg
        body.append(f" ld.global.b32 {reg}, [%buf+{slot(o[1])}];")
        return reg

    for i, kc in enumerate(cases):
        if kc["pair"]:
            body.append(" mov.b32 %kp.z, 0x55;")
        ops = {w: source(kc, w) for w in SOURCES}
        guard = {None: "", True: "@%p ", False: "@%q "}[kc["guard"]]
        put, other = ("x", "y") if kc["dst"] == "first" else ("y", "x")
        if kc["dst"] == "same_mask":
            dst = ops["mask"]
        elif kc["dst"] == "same_base":
            dst = ops["base"]
        elif kc["dst"] == "same_offset":
            dst = ops["offset"]
        elif kc["dst"] == "reg":
            dst = "%d" if kc["dt"] == "b32" else f"%d_{kc['dt']}"
        else:
            dst = f"%vd.{put}"
            body.append(f" mov.b32 %vd.{other}, {FIRST};")
        if not kc["dst"].startswith("same_"):
            body.append(f" mov.b32 {dst}, {BEFORE};")
        body.append(f" {guard}fns.b32 {dst}, {ops['mask']}, {ops['base']}, {ops['offset']};")
        body.append(f" mov.b32 %o, {dst}; st.global.b32 [%buf+OUT+{16 * i}], %o;")
        if kc["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %o, %vd.{other}; st.global.b32 [%buf+OUT+{16 * i + 8}], %o;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda mm: f"[%buf+{int(mm.group(1)) + int(mm.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    src, image = os.path.join(TMP, "fns.ptx"), os.path.join(TMP, "fns.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i in range(len(cases)):
        d, other = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((d & 0xFFFFFFFF, other & 0xFFFFFFFF))
    return got


def observe(opt="-O0"):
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
    fail, used, seen_names, observed, smallest_zero = 0, set(), set(), 0, 0
    for kc, (d, other) in observe(opt):
        n, want = name(kc), spec(kc)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        kept = kc["dst"] not in ("comp", "first") or other == FIRST
        if want is None:
            # `base` above 31: no defined behaviour; what the device gives is an observation,
            # compared with what was recorded (`OBSERVED`), so that each run checks it.
            observed += 1
            if d == OBSERVED:
                print(f"ok    {n}   (undefined by the section; the device gives {d:#x}, as recorded)")
            else:
                print(f"FAIL  {n}: undefined by the section; the device gives {d:#x}, recorded was {OBSERVED:#x}")
                fail = 1
            continue
        if smallest(kc) and not record:
            # D35: the device gives 0, for every such case.
            if d == 0 and d != want and kept:
                smallest_zero += 1
                print(f"ok    {n}   (the device gives 0, the section {want:#x}: D35)")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was 0 (D35), the section gives {want:#x}")
                fail = 1
            continue
        if record:
            mark = "" if d == want and kept else "   <-- differs"
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") + mark)
        elif n in deviates:
            used.add(n)
            seen, entry = deviates[n]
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
        print(f"ok    D35: {smallest_zero} cases with offset -2147483648 give 0")
        print(f"ok    cases: {len(CASES)}, of which {observed} with base above 31 (observations, as recorded)")
    return fail


if __name__ == "__main__":
    sys.exit(main())
