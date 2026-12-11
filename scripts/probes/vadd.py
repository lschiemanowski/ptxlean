#!/usr/bin/env python3
"""`vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax` on the device (PTX ISA 9.7.20.1.1).

```
vop.dtype.atype.btype{.sat}       d, a{.asel}, b{.bsel};
vop.dtype.atype.btype{.sat}.op2   d, a{.asel}, b{.bsel}, c;
vop.dtype.atype.btype{.sat}  d.dsel, a{.asel}, b{.bsel}, c;
 vop   = { vadd, vsub, vabsdiff, vmin, vmax };
.dtype = .atype = .btype = { .u32, .s32 };
.op2   = { .add, .min, .max };
```

```
ta = partSelectSignExtend( a, atype, asel );
tb = partSelectSignExtend( b, btype, bsel );
switch ( vop ) {
    case vadd:     tmp = ta + tb;
    case vsub:     tmp = ta - tb;
    case vabsdiff: tmp = | ta - tb |;
    case vmin:     tmp = MIN( ta, tb );
    case vmax:     tmp = MAX( ta, tb );
}
tmp = optSaturate( tmp, sat, isSigned(dtype), dsel );
d = optSecondaryOp( op2, tmp, c );
d = optMerge( dsel, tmp, c );
```

This runs the instructions on the local GPU and compares every result with the section,
read here in Python and not from the model: without a selector, `a` and `b` are the whole
words, sign-extended for `.s32` and zero-extended for `.u32`; `tmp` is the exact number;
with `.sat` it is clamped to the range of `.dtype` (`optSaturate`, 9.7.20.1); the secondary
operation takes `c` extended by `.dtype` ("The sign of the third operand is based on
dtype"); and the low 32 bits are written. The forms with a selector are outside the model
and are not run.

**Where the device does not give the section's result** (`docs/deviations.md`, D39), the
model stops as unsupported at run time, exactly there: `Vadd.outsideOf` holds where what the
device computes (`Vadd.deviceOf`) differs from the section's result. What the device
computes was read by hand from the code `ptxas -O0` makes for these instructions
(`cuobjdump -sass`; the listing is not saved), and this probe has it too (`device` below)
and checks it against the device in every case:

* `a` and `b` extended to 64 bits by their types, the primary operation in 64 bits: `tmp`;
* with `.sat` and `.dtype = .s32`, `tmp` clamped to the range of `.s32`; with `.sat` and
  `.dtype = .u32`, a negative `tmp` set to 0, and no upper bound (A);
* for `vadd` and `vsub`, the low 32 bits of `tmp` sign-extended to 64 bits (B);
* `c` extended by `.dtype`; `.add` the sum; `.min` and `.max` a comparison of 64 bits,
  unsigned with `.dtype = .u32` (a negative value is above every `c`) and signed with
  `.s32` (B);
* the low 32 bits.

**Where the section gives no value** the model stops too (`Video.openWidth`): with `.min`
or `.max` and without `.sat`, where `tmp` is outside 33 bits (below `-2^32` or above
`2^32 - 1`), the section passes a 34-bit value through a 33-bit type without saying how.
There the device is not compared with a value of the section (`open_width` below); what it
gives is still checked against `device`.

For every case the probe checks that the device gives what `device` says; where the section
gives a value, that the model stops (D39) where the device differs from it and nowhere else,
and that where the model defines the result the device gives the section's. The cases of `BOUNDARY` are on
each side of each edge of the two parts, each with what the device gave (RTX 5090,
CUDA 13.2), which must come again.

The grid, for each of the 320 forms (five instructions, eight triples of types, with and
without `.sat`, with no secondary operation and with each of the three):

* **every pair** of the eight values of `VALUES` (zero, one, the edges of `.s32` and `.u32`,
  and one more) as `a` and `b`, with `c` one of the eleven values of `CS` in turn;
* **eight random cases**, `random.Random(2020)`, each source drawn from all 32-bit words,
  31-bit ones, words near `2^32`, near `2^31` and small ones.

And for some forms: registers of `.s32` and `.b32` (5.2.1) as each operand and as all of
them; a guard that holds and one that does not; the destination the same register as `a`,
as `b` and as `c`; one register as all operands; and the example of the section without a
selector, `vmin.s32.s32.s32.sat.add r1, r2, r3, c`. A register operand is loaded from
memory, so that the assembler does not know its value. The module is assembled by
`ptxas -O0`, the toolchain the model is of, and then by `ptxas -O3`: a difference there
fails as well, unless listed in `DEVIATES_O3`.

After the device, `ptxas` alone is asked whether it takes the five instructions under
versions from PTX 7.0 and targets from `sm_75`: the section has them from PTX 2.0 on
`sm_20`.

  vadd.py            -O0 and -O3: compare with the spec; exit status 1 on a difference
  vadd.py --record   also print what the device gives for every case
  vadd.py --dump F   write every case with what the device gives at -O0 to F, as JSON
"""
import itertools, os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
M32 = 2**32 - 1

OPS = ["vadd", "vsub", "vabsdiff", "vmin", "vmax"]
TYPES = ["u32", "s32"]
SECS = [None, "add", "min", "max"]
FORMS = [(op, dt, at, bt, sat, sec) for op in OPS for dt in TYPES for at in TYPES
         for bt in TYPES for sat in (False, True) for sec in SECS]
VALUES = [0x00000000, 0x00000001, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF,
          0xFFFFFFFE, 0x12345678]
CS = [0x00000000, 0x00000001, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xFFFFFFF0, 0x40000000,
      0x80000005, 0xC0000000, 0x0000FFFF, 0x7FFFFFF0]
REGS = ["u32", "s32", "b32"]
RNG = random.Random(2020)


def draw():
    k = RNG.randrange(5)
    if k == 0:
        return RNG.getrandbits(32)
    if k == 1:
        return RNG.getrandbits(31)
    if k == 2:
        return M32 - RNG.getrandbits(16)
    if k == 3:
        return (2**31 + RNG.getrandbits(16) - 2**15) & M32
    return RNG.getrandbits(16)


def ext(t, x):
    """`partSelectSignExtend(x, t)` without a selector: the whole word as a number."""
    x &= M32
    return x - 2**32 if t == "s32" and x >= 2**31 else x


def lo(t): return -2**31 if t == "s32" else 0
def hi(t): return 2**31 - 1 if t == "s32" else M32


def primary(op, a, b):
    return {"vadd": a + b, "vsub": a - b, "vabsdiff": abs(a - b), "vmin": min(a, b),
            "vmax": max(a, b)}[op]


def tmp_of(kk):
    a, b, c = ops(kk)
    raw = primary(kk["op"], ext(kk["at"], a), ext(kk["bt"], b))
    t = max(lo(kk["dt"]), min(hi(kk["dt"]), raw)) if kk["sat"] else raw
    return raw, t


def section(kk):
    """The destination after the instruction, as the section gives it."""
    if kk["guard"] is False:
        return before(kk)
    _, t = tmp_of(kk)
    c = ext(kk["dt"], ops(kk)[2])
    v = {None: t, "add": t + c, "min": min(t, c), "max": max(t, c)}[kk["sec"]]
    return v & M32


def sext32(v):
    v &= M32
    return v - 2**32 if v >= 2**31 else v


def device(kk):
    """What the device computes, as the code of `ptxas -O0` has it (D39)."""
    if kk["guard"] is False:
        return before(kk)
    a, b, c = ops(kk)
    t = primary(kk["op"], ext(kk["at"], a), ext(kk["bt"], b))
    if kk["sat"]:
        t = max(t, 0) if kk["dt"] == "u32" else max(-2**31, min(2**31 - 1, t))
    if kk["op"] in ("vadd", "vsub"):
        t = sext32(t)
    c = ext(kk["dt"], c)
    key = (lambda v: v % 2**64) if kk["dt"] == "u32" else (lambda v: v)
    if kk["sec"] == "add":
        t = t + c
    elif kk["sec"] == "min":
        t = c if key(c) < key(t) else t
    elif kk["sec"] == "max":
        t = c if key(t) < key(c) else t
    return t & M32


def open_width(kk):
    """The rule of `Video.openWidth`: `.min` or `.max` without `.sat`, and `tmp` outside 33
    bits. The section gives no value there, and the device is not compared with one."""
    if kk["guard"] is False or kk["sat"] or kk["sec"] not in ("min", "max"):
        return False
    raw, _ = tmp_of(kk)
    return not -2**32 <= raw <= 2**32 - 1


def outside(kk):
    """The rule of `Vadd.outsideOf`: where the section gives a value, the model stops where
    the device differs from it (D39)."""
    return not open_width(kk) and device(kk) != section(kk)


def case(form, a, b, c, dst="reg", guard=None, regs=("u32",) * 4):
    """One instruction. `a`, `b`, `c` the values of the registers (`c` unused without a
    secondary operation). `dst`: a register of its own (`reg`), the register of `a`, `b` or
    `c`, or `all` (one register as every operand, holding `a`). `regs`: the types of the
    registers of `d`, `a`, `b`, `c`. `guard`: None, True or False."""
    op, dt, at, bt, sat, sec = form
    return {"op": op, "dt": dt, "at": at, "bt": bt, "sat": sat, "sec": sec, "a": a & M32,
            "b": b & M32, "c": (c & M32) if sec else 0, "dst": dst, "guard": guard,
            "regs": regs}


def ops(kk):
    a, b, c = kk["a"], kk["b"], kk["c"]
    if kk["dst"] == "all":
        b = c = a
    return a, b, c


def spelling(kk):
    return ".".join([kk["op"], kk["dt"], kk["at"], kk["bt"]] + (["sat"] if kk["sat"] else [])
                    + ([kk["sec"]] if kk["sec"] else []))


def name(kk):
    a, b, c = ops(kk)
    srcs = f"{a:#x}, {b:#x}" + (f", {c:#x}" if kk["sec"] else "")
    dst = kk["dst"]
    where = {"reg": "", "all": " all one register"}.get(dst, f" to the register of {dst}")
    g = {None: "", True: " under a true guard", False: " under a false guard"}[kk["guard"]]
    types = "" if kk["regs"] == ("u32",) * 4 else " with registers " + ", ".join("." + x for x in kk["regs"])
    return f"{spelling(kk)} {srcs}{where}{g}{types}"


BEFORE = 0x0D0C0B0A


def before(kk):
    a, b, c = ops(kk)
    return {"a": a, "b": b, "c": c, "all": a}.get(kk["dst"], BEFORE)


CASES = []
for form in FORMS:
    n = 0
    for x in VALUES:
        for y in VALUES:
            CASES.append(case(form, x, y, CS[n % len(CS)]))
            n += 1
    for _ in range(8):
        CASES.append(case(form, draw(), draw(), draw()))
# Registers of every 32-bit integer type, guards, the destination as a source, one register
# as all operands: for each instruction, with and without .sat, and with each secondary
# operation, on mixed types.
for op in OPS:
    for sat in (False, True):
        for sec in SECS:
            form = (op, "s32", "u32", "s32", sat, sec)
            for pos in range(4 if sec else 3):
                for rt in ("s32", "b32"):
                    regs = ["u32"] * 4
                    regs[pos] = rt
                    CASES.append(case(form, 0x80FF017F, 0xFE7F8002, 0x7FFFFF00, regs=tuple(regs)))
            for rt in ("s32", "b32"):
                CASES.append(case(form, 0x80FF017F, 0xFE7F8002, 0x7FFFFF00, regs=(rt,) * 4))
            for g in (True, False):
                CASES.append(case(form, 0x80FF017F, 0x7E7F8002, 0x00FFFF00, guard=g))
            for dst in (["a", "b", "c"] if sec else ["a", "b"]):
                for g in (None, True, False):
                    CASES.append(case(form, 0x80FF017F, 0x7E7F8002, 0x00FFFF00, dst=dst, guard=g))
            CASES.append(case(form, 0x80FF017F, 0, 0, dst="all"))
            CASES.append(case((op, "u32", "u32", "u32", sat, sec), 0x7FFF0000, 0x00FF00FF, 0x00001234, dst="all"))
# The example of the section that has no selector.
CASES.append(case(("vmin", "s32", "s32", "s32", True, "add"), 0x12345678, 0xFEDCBA98, 0x00000064))
# Each side of each edge of D39: (form, a, b, c, what the device gives). Where the device
# gives the section's result the model defines the case; elsewhere it stops.
BOUNDARY = [
    # (A) .sat with .u32: the exact result 0xffffffff, and one above it; a negative one
    (("vadd", "u32", "u32", "u32", True, None), 0x7FFFFFFF, 0x80000000, 0, 0xFFFFFFFF),
    (("vadd", "u32", "u32", "u32", True, None), 0x80000000, 0x80000000, 0, 0x00000000),
    (("vadd", "u32", "u32", "u32", True, None), 0xFFFFFFFF, 0xFFFFFFFE, 0, 0xFFFFFFFD),
    (("vsub", "u32", "u32", "s32", True, None), 0xFFFFFFFF, 0xFFFFFFFF, 0, 0x00000000),
    (("vabsdiff", "u32", "u32", "s32", True, None), 0x7FFFFFFF, 0x80000000, 0, 0xFFFFFFFF),
    (("vabsdiff", "u32", "u32", "s32", True, None), 0x80000000, 0x80000000, 0, 0x00000000),
    (("vsub", "u32", "u32", "u32", True, None), 0x00000000, 0x00000001, 0, 0x00000000),
    (("vsub", "u32", "s32", "u32", True, "add"), 0x80000000, 0x00000001, 7, 0x00000007),
    (("vadd", "u32", "u32", "u32", True, "add"), 0x80000000, 0x7FFFFFFF, 1, 0x00000000),
    (("vadd", "u32", "u32", "u32", True, "add"), 0x80000000, 0x80000000, 1, 0x00000001),
    (("vadd", "s32", "u32", "u32", True, None), 0xFFFFFFFF, 0xFFFFFFFF, 0, 0x7FFFFFFF),
    # (B) vadd, vsub with .s32: tmp at S32_MAX, and above it with its low 32 bits as .s32
    # below c, equal to c, above c; tmp below S32_MIN the same way
    (("vadd", "s32", "s32", "s32", False, "min"), 0x7FFFFFFF, 0x00000000, 0, 0x00000000),
    (("vadd", "s32", "s32", "s32", False, "min"), 0x7FFFFFFF, 0x00000001, 0, 0x80000000),
    (("vadd", "s32", "s32", "s32", False, "max"), 0x7FFFFFFF, 0x00000001, 0, 0x00000000),
    (("vadd", "s32", "s32", "s32", False, "min"), 0x7FFFFFFF, 0x00000001, 0x80000000, 0x80000000),
    (("vadd", "s32", "s32", "s32", False, "min"), 0x7FFFFFFF, 0x00000001, 0x80000001, 0x80000000),
    (("vsub", "s32", "s32", "s32", False, "max"), 0x80000000, 0x00000000, 0, 0x00000000),
    (("vsub", "s32", "s32", "s32", False, "max"), 0x80000000, 0x00000001, 0, 0x7FFFFFFF),
    (("vsub", "s32", "s32", "s32", False, "max"), 0x80000000, 0x00000001, 0x7FFFFFFF, 0x7FFFFFFF),
    (("vsub", "s32", "s32", "s32", False, "min"), 0x80000000, 0x00000001, 0x7FFFFFFE, 0x7FFFFFFE),
    (("vadd", "s32", "s32", "s32", True, "min"), 0x7FFFFFFF, 0x00000001, 0, 0x00000000),
    # (B) vmin, vmax with .u32: tmp 0 and -1, with c the low 32 bits of tmp and another
    (("vmin", "u32", "s32", "s32", False, "min"), 0x00000000, 0x00000001, 5, 0x00000000),
    (("vmin", "u32", "s32", "s32", False, "min"), 0xFFFFFFFF, 0x00000000, 5, 0x00000005),
    (("vmin", "u32", "s32", "s32", False, "min"), 0xFFFFFFFF, 0x00000000, 0xFFFFFFFF, 0xFFFFFFFF),
    (("vmax", "u32", "s32", "s32", False, "max"), 0xFFFFFFFF, 0xFFFFFFFE, 5, 0xFFFFFFFF),
    (("vmax", "u32", "s32", "s32", False, "max"), 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFF),
    (("vmin", "u32", "s32", "s32", True, "min"), 0xFFFFFFFF, 0x00000000, 5, 0x00000000),
    (("vmin", "s32", "u32", "u32", False, "max"), 0xFFFFFFFF, 0xFFFFFFFF, 5, 0xFFFFFFFF),
    # (B) vadd, vsub with .u32: tmp below 2^31 and at it, with c above, equal and below;
    # tmp 2^32 and above with its low 32 bits below and not below c; tmp -1 and below -2^31
    (("vadd", "u32", "u32", "u32", False, "min"), 0x7FFFFFFF, 0x00000000, 0xFFFFFFFF, 0x7FFFFFFF),
    (("vadd", "u32", "u32", "u32", False, "min"), 0x80000000, 0x00000000, 0x80000001, 0x80000001),
    (("vadd", "u32", "u32", "u32", False, "min"), 0x80000000, 0x00000000, 0x80000000, 0x80000000),
    (("vadd", "u32", "u32", "u32", False, "min"), 0x80000000, 0x00000000, 0x7FFFFFFF, 0x7FFFFFFF),
    (("vadd", "u32", "u32", "u32", False, "max"), 0x80000000, 0x00000000, 0x80000001, 0x80000000),
    (("vadd", "u32", "u32", "u32", False, "min"), 0xFFFFFFFF, 0x00000001, 0x00000001, 0x00000000),
    (("vadd", "u32", "u32", "u32", False, "min"), 0xFFFFFFFF, 0x00000001, 0x00000000, 0x00000000),
    (("vadd", "u32", "u32", "u32", False, "max"), 0xFFFFFFFF, 0x80000001, 0x00000001, 0x80000000),
    (("vsub", "u32", "u32", "u32", False, "max"), 0x00000000, 0x00000001, 5, 0xFFFFFFFF),
    (("vsub", "u32", "u32", "u32", False, "max"), 0x00000000, 0x00000001, 0xFFFFFFFF, 0xFFFFFFFF),
    (("vsub", "u32", "s32", "u32", False, "min"), 0x80000000, 0x00000001, 0x7FFFFFFE, 0x7FFFFFFE),
    (("vsub", "u32", "s32", "u32", False, "min"), 0x80000000, 0x00000001, 0x80000000, 0x7FFFFFFF),
    (("vadd", "u32", "u32", "u32", True, "max"), 0x7FFFFFFF, 0x00000001, 0x80000001, 0x80000000),
    # vabsdiff with .min and .max: the device gives the section's result
    (("vabsdiff", "u32", "u32", "s32", False, "min"), 0x7FFFFFFF, 0x80000000, 0xFFFFFFF0, 0xFFFFFFF0),
    (("vabsdiff", "s32", "u32", "s32", False, "max"), 0xFFFFFFFF, 0x00000001, 0x7FFFFFFF, 0xFFFFFFFE),
    # The section gives no value: .min and .max without .sat, tmp outside 33 bits. Each side
    # of 2^32 - 1 and of -2^32, and the case of the review
    (("vadd", "u32", "u32", "u32", False, "max"), 0xFFFFFFFF, 0x00000000, 0x00000005, 0xFFFFFFFF),
    (("vadd", "u32", "u32", "u32", False, "max"), 0xFFFFFFFF, 0x00000001, 0x00000005, 0x00000005),
    (("vadd", "s32", "u32", "u32", False, "min"), 0xFFFFFFFF, 0xFFFFFFFF, 0x00000001, 0xFFFFFFFE),
    (("vsub", "s32", "s32", "u32", False, "max"), 0x80000000, 0x80000000, 0x00000005, 0x00000005),
    (("vsub", "s32", "s32", "u32", False, "max"), 0x80000000, 0x80000001, 0x00000005, 0x00000005),
    (("vabsdiff", "u32", "s32", "u32", False, "min"), 0x80000000, 0x7FFFFFFF, 0xFFFFFFF0, 0xFFFFFFF0),
    (("vabsdiff", "u32", "s32", "u32", False, "min"), 0x80000000, 0x80000000, 0xFFFFFFF0, 0xFFFFFFF0),
    (("vabsdiff", "s32", "u32", "s32", False, "min"), 0xFFFFFFFF, 0x80000000, 0x7FFFFFF0, 0x7FFFFFF0),
    (("vabsdiff", "s32", "u32", "s32", True, "min"), 0xFFFFFFFF, 0x80000000, 0x7FFFFFF0, 0x7FFFFFF0),
    (("vadd", "u32", "u32", "u32", False, "add"), 0xFFFFFFFF, 0xFFFFFFFF, 0x00000005, 0x00000003),
]
for _f, _a, _b, _c, _ in BOUNDARY:
    CASES.append(case(_f, _a, _b, _c))

# A case is there once.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> what the device gave for the cases of BOUNDARY (2026-12-11, at -O0 and -O3).
RECORDED = {name(case(f, a, b, c)): d for f, a, b, c, d in BOUNDARY}

GATE_FORMS = [f"{op}.u32.u32.u32 %x, %x, %x;" for op in OPS] + \
             [f"{op}.s32.s32.s32.sat.max %x, %x, %x, %x;" for op in OPS]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]


# The forms with an operand selector, outside the model (the syntax tree has no place for a
# selector): what `ptxas` takes of them, under PTX 9.2 for sm_120. A selector on `a` and `b`,
# and on `d` with `c` and no secondary operation (the data merge), as the syntax has them;
# not `.dsel` with a secondary operation or without `c`, and no selector that is not in
# `.dsel = .asel = .bsel = { .b0, .b1, .b2, .b3, .h0, .h1 }`.
SELECTOR_FORMS = [
    ("vadd.s32.u32.s32.sat %x, %x.b0, %x.h0;", True),     # the examples of the section
    ("vsub.s32.s32.u32.sat %x, %x.h1, %x.h1;", True),
    ("vabsdiff.s32.s32.s32.sat %x.h0, %x.b0, %x.b2, %x;", True),
    ("vmin.u32.u32.u32 %x.b3, %x.b1, %x, %x;", True),
    ("vmax.u32.u32.u32.add %x, %x.b3, %x.h1, %x;", True),
    ("vadd.u32.u32.u32.sat.add %x.h0, %x, %x, %x;", False),
    ("vadd.u32.u32.u32 %x.h0, %x, %x;", False),
    ("vadd.u32.u32.u32 %x, %x.b4, %x;", False),
    ("vadd.u32.u32.u32 %x, %x, %x.b7654;", False),
]


def takes(form, version, tgt):
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; " + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def kernel(cases):
    """The module for the cases, the 8-byte words its registers are loaded from, and where
    the results begin."""
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o;"]
    for rt in REGS:
        lines.append(f" .reg .{rt} %d_{rt}, %a_{rt}, %b_{rt}, %c_{rt};")
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    mem = [1]

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    body = []
    for i, kk in enumerate(cases):
        rd, ra, rb, rc = kk["regs"]
        a, b, c = ops(kk)
        ar, br, cr = f"%a_{ra}", f"%b_{rb}", f"%c_{rc}"
        if kk["dst"] == "all":
            br = cr = ar
        body.append(f" ld.global.b32 {ar}, [%buf+{slot(a)}];")
        if kk["dst"] != "all":
            body.append(f" ld.global.b32 {br}, [%buf+{slot(b)}];")
            if kk["sec"] or kk["dst"] == "c":
                body.append(f" ld.global.b32 {cr}, [%buf+{slot(c)}];")
        if kk["dst"] == "reg":
            d = f"%d_{rd}"
            body.append(f" ld.global.b32 {d}, [%buf+{slot(BEFORE)}];")
        else:
            d = {"a": ar, "b": br, "c": cr, "all": ar}[kk["dst"]]
        guard = {None: "", True: "@%p ", False: "@%q "}[kk["guard"]]
        cop = f", {cr}" if kk["sec"] else ""
        body.append(f" {guard}{spelling(kk)} {d}, {ar}, {br}{cop};")
        body.append(f" mov.b32 %o, {d}; st.global.b32 [%buf+OUT{8 * i}], %o;")
    out = 8 * len(mem)
    lines += [re.sub(r"OUT(\d+)", lambda m: str(out + int(m.group(1))), l) for l in body]
    lines += [" ret;", "}"]
    return "\n".join(lines) + "\n", mem, out


def runner():
    path = os.path.join(TMP, "kernelrun")
    if not os.path.exists(path):
        subprocess.run(["gcc", "-O1", "-o", path, os.path.join(HERE, "kernelrun.c"),
                        f"-I{CUDA}/include", "-lcuda"], check=True)
    return path


def run(cases, opt):
    src, image = os.path.join(TMP, f"vadd{opt}.ptx"), os.path.join(TMP, f"vadd{opt}.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 8 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner(), image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return [struct.unpack_from("<Q", data, out + 8 * i)[0] & M32 for i in range(len(cases))]


def observe(opt="-O0"):
    """Every case with what the device gives (in modules of 2,000 cases)."""
    got = []
    for i in range(0, len(CASES), 2000):
        got += run(CASES[i:i + 2000], opt)
    return list(zip(CASES, got))


def compare(opt, record):
    tag = "" if opt == "-O0" else f"{opt}: "
    fail, stops, opens, seen = 0, 0, 0, set()
    for kk, d in observe(opt):
        n, want, model, out, op = name(kk), section(kk), device(kk), outside(kk), open_width(kk)
        if record:
            print(f"    {tag}{n!r}: {d:#x}" + ("   (the section gives no value)" if op else
                  f",   the section gives {want:#x}" + ("   (the model stops)" if out else "")))
        if d != model:
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, the rule of D39 {model:#x}")
            fail = 1
        stops += out
        opens += op
        if not op:
            if out and d == want:
                print(f"FAIL  {tag}{n}: the model stops, and the device gives the section's result {d:#x}")
                fail = 1
            if not out and d != want:
                print(f"FAIL  {tag}{n}: the device gives {d:#x}, the section gives {want:#x}, and the model defines it")
                fail = 1
        if n in RECORDED:
            seen.add(n)
            side = ("the section gives no value, the device was not compared with one" if op else
                    f"the section {want:#x}: " + ("the model stops (D39)" if out else "the model defines it"))
            if d == RECORDED[n]:
                print(f"ok    {tag}{n}: the device gives {d:#x}; {side}")
            else:
                print(f"FAIL  {tag}{n}: the device gives {d:#x}, recorded was {RECORDED[n]:#x}")
                fail = 1
    for n in sorted(set(RECORDED) - seen):
        print(f"FAIL  {tag}{n}: recorded, and not a case")
        fail = 1
    print(f"ok    {tag}{len(CASES)} cases: the device gives what the rule of D39 says in each; "
          f"in {opens} the section gives no value (.min or .max, tmp outside 33 bits) and the "
          f"device was not compared with one; of the other {len(CASES) - opens}, the device "
          f"gives the section's result in the {len(CASES) - opens - stops} the model defines, "
          f"and differs in the {stops} where the model stops (D39)")
    return fail


def main():
    record = "--record" in sys.argv
    if "--dump" in sys.argv:
        import json
        path = sys.argv[sys.argv.index("--dump") + 1]
        json.dump([[kk, d] for kk, d in observe("-O0")], open(path, "w"))
        return 0
    fail = compare("-O0", record) | compare("-O3", record)
    for form, want in SELECTOR_FORMS:
        got = takes(form, "9.2", "120")
        verdict = "takes it" if got else "rejects it"
        if got == want:
            print(f"ok    ptxas, a selector: {form} {verdict}")
        else:
            print(f"FAIL  ptxas, a selector: {form} {verdict}, which was recorded the other way")
            fail = 1
    for form in GATE_FORMS:
        for v, tgt in GATE_AT:
            spelling_ = form.split(" ")[0]
            if takes(form, v, tgt):
                print(f"ok    ptxas, PTX {v}, sm_{tgt}: {spelling_}: takes it")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {spelling_}: rejects it, and the section has it from PTX 2.0 on sm_20")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
