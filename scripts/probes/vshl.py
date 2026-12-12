#!/usr/bin/env python3
"""`vshl`, `vshr` on the device (PTX ISA 9.7.20.1.2).

```
vop.dtype.atype.u32{.sat}.mode       d, a{.asel}, b{.bsel};
vop.dtype.atype.u32{.sat}.mode.op2   d, a{.asel}, b{.bsel}, c;
vop.dtype.atype.u32{.sat}.mode  d.dsel, a{.asel}, b{.bsel}, c;
 vop   = { vshl, vshr };
.dtype = .atype = { .u32, .s32 };
.mode  = { .clamp, .wrap };
.op2   = { .add, .min, .max };
```

```
ta = partSelectSignExtend( a,atype, asel );
tb = partSelectSignExtend( b, .u32, bsel );
if ( mode == .clamp  && tb > 32 )  tb = 32;
if ( mode == .wrap )                       tb = tb & 0x1f;
switch ( vop ){
   case vshl:  tmp = ta << tb;
   case vshr:  tmp = ta >> tb;
}
tmp = optSaturate( tmp, sat, isSigned(dtype), dsel );
d = optSecondaryOp( op2, tmp, c );
d = optMerge( dsel, tmp, c );
```

This runs the instructions on the local GPU and compares every result with the section,
read here in Python and not from the model: without a selector, `a` is the whole word,
sign-extended for `.s32` and zero-extended for `.u32`, and `b` the whole word zero-extended
(`.u32`); with `.clamp` a shift amount above 32 is 32, with `.wrap` it is taken modulo 32;
`tmp` is the exact number `ta * 2^tb` for `vshl` ("Left shift fills with zero") and
`floor(ta / 2^tb)` for `vshr` ("Signed shift fills with the sign bit, unsigned shift fills
with zero"); with `.sat` it is clamped to the range of `.dtype` (`optSaturate`, 9.7.20.1);
the secondary operation takes `c` extended by `.dtype` ("The sign of the third operand is
based on dtype"); and the low 32 bits are written. The forms with a selector are outside
the model and are not run.

**Where the section gives no value** the model stops (`Vshl.openOf`), and the device is not
compared with a value of the section there (`open_width` below):

* with `.min` or `.max` and without `.sat`, where `tmp` is outside 33 bits (below `-2^32`
  or above `2^32 - 1`): the section passes a 34-bit value through a 33-bit type without
  saying how (`Video.openWidth`, as for `vadd`);
* with `.sat`, or with `.min` or `.max`, where `tmp` is outside the 34 bits of `.s34`
  (below `-2^33` or above `2^33 - 1`): the section says the primary operation produces an
  `.s34` result, and a left shift of a 33-bit value by up to 32 places does not fit in it;
  the section does not say how it is made to fit, and the clamp and the comparison see the
  bits above the low 32. Without `.sat` and with no secondary operation or `.add`, only the
  low 32 bits of `tmp` are used, which every reading that keeps them gives alike.

**Where the device does not give the section's result**, the model stops too
(`Vshl.outsideOf`, `docs/deviations.md`, D43). A rule that fits what the device gives was
inferred from the values (no code was read; it says nothing of how the device computes),
and this probe has it (`device` below) and checks it against the device in every case:

* `a` extended to 64 bits by `.atype`, the shift amount as the section has it, the shift in
  64 bits (the low 64 bits of the number, signed): `tmp`;
* with `.sat`, the low 34 bits of `tmp`, signed, clamped to the range of `.dtype`, and the
  low 32 bits of that sign-extended (with `.u32` a `tmp` above `U32_MAX` within 34 bits is
  clamped, unlike D39 (A));
* `c` extended by `.dtype`; `.add` the sum; `.min` and `.max` a comparison of 64 bits,
  unsigned with `.dtype = .u32` (a negative value is above every `c`) and signed with
  `.s32`;
* the low 32 bits.

Where the section gives a value, the two differ only with `.dtype = .u32` and `.min` or
`.max`: without `.sat` where `tmp` is negative, and with `.sat` where the clamped `tmp` is
from `2^31` to `U32_MAX - 1` and below `c` (D43, the behaviour of D39 (B), not of (A)).

For every case the probe checks that the device gives what `device` says; where the section
gives a value, that the model stops where the device differs from it and nowhere else, and
that where the model defines the result the device gives the section's. The cases of
`BOUNDARY` are on each side of each edge, each with what the device gave (RTX 5090,
CUDA 13.2, 2026-12-12), which must come again.

The grid, for each of the 128 forms (two instructions, four pairs of `.dtype` and
`.atype`, with and without `.sat`, `.clamp` and `.wrap`, with no secondary operation and
with each of the three):

* **every pair** of the eight values of `VALUES` as `a` and the ten shift amounts of
  `SHIFTS` (0, 1, 31, 32, 33, 63, 64, 255, 256, all ones) as `b`, with `c` one of the
  eleven values of `CS` in turn;
* **eight random cases**, `random.Random(2021)`.

And for some forms: registers of `.s32` and `.b32` (5.2.1) as each operand and as all of
them; a guard that holds and one that does not; the destination the same register as `a`,
as `b` and as `c`; one register as all operands; the first example of the section
(`vshl.s32.u32.u32.clamp r1, r2, r3`) and the second without its selector; and the cases of
`BOUNDARY`. A register operand is loaded from memory, so that the assembler does not know
its value. The module is assembled by `ptxas -O0`, the toolchain the model is of, and then
by `ptxas -O3`.

After the device, `ptxas` alone is asked whether it takes the two instructions under
versions from PTX 7.0 and targets from `sm_75`: the section has them from PTX 2.0 on
`sm_20`.

  vshl.py            -O0 and -O3: compare with the spec; exit status 1 on a difference
  vshl.py --record   also print what the device gives for every case
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
M32 = 2**32 - 1

OPS = ["vshl", "vshr"]
TYPES = ["u32", "s32"]
MODES = ["clamp", "wrap"]
SECS = [None, "add", "min", "max"]
FORMS = [(op, dt, at, sat, mode, sec) for op in OPS for dt in TYPES for at in TYPES
         for sat in (False, True) for mode in MODES for sec in SECS]
VALUES = [0x00000000, 0x00000001, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF,
          0xFFFFFFFE, 0x12345678]
SHIFTS = [0, 1, 31, 32, 33, 63, 64, 255, 256, 0xFFFFFFFF]
CS = [0x00000000, 0x00000001, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xFFFFFFF0, 0x40000000,
      0x80000005, 0xC0000000, 0x0000FFFF, 0x7FFFFFF0]
REGS = ["u32", "s32", "b32"]
RNG = random.Random(2021)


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


def draw_shift():
    k = RNG.randrange(3)
    return RNG.getrandbits(32) if k == 0 else RNG.randrange(34) if k == 1 else RNG.randrange(256)


def ext(t, x):
    """`partSelectSignExtend(x, t)` without a selector: the whole word as a number."""
    x &= M32
    return x - 2**32 if t == "s32" and x >= 2**31 else x


def lo(t): return -2**31 if t == "s32" else 0
def hi(t): return 2**31 - 1 if t == "s32" else M32


def amount(mode, b):
    """`tb`: with `.clamp` at most 32, with `.wrap` modulo 32."""
    b &= M32
    return min(b, 32) if mode == "clamp" else b & 0x1F


def tmp_of(kk):
    a, b, c = ops(kk)
    ta, tb = ext(kk["at"], a), amount(kk["mode"], b)
    raw = ta << tb if kk["op"] == "vshl" else ta >> tb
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


def sext(v, n):
    v &= 2**n - 1
    return v - 2**n if v >= 2**(n - 1) else v


def device(kk):
    """A rule that fits what the device gives (`Vshl.deviceOf`), inferred from the values."""
    if kk["guard"] is False:
        return before(kk)
    a, b, c = ops(kk)
    ta, tb = ext(kk["at"], a), amount(kk["mode"], b)
    t = sext(ta << tb, 64) if kk["op"] == "vshl" else ta >> tb
    if kk["sat"]:
        t = sext(max(lo(kk["dt"]), min(hi(kk["dt"]), sext(t, 34))), 32)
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
    """The rule of `Vshl.openOf`: the section gives no value there, and the device is not
    compared with one. `.min` or `.max` without `.sat` and `tmp` outside 33 bits
    (`Video.openWidth`); `.sat`, `.min` or `.max` and `tmp` outside 34 bits."""
    if kk["guard"] is False:
        return False
    raw, _ = tmp_of(kk)
    minmax = kk["sec"] in ("min", "max")
    w33 = minmax and not kk["sat"] and not -2**32 <= raw <= 2**32 - 1
    w34 = (kk["sat"] or minmax) and not -2**33 <= raw <= 2**33 - 1
    return w33 or w34


def outside(kk):
    """The rule of `Vshl.outsideOf`: where the section gives a value, the model stops where
    the device differs from it."""
    return not open_width(kk) and device(kk) != section(kk)


def case(form, a, b, c, dst="reg", guard=None, regs=("u32",) * 4):
    """One instruction. `a`, `b`, `c` the values of the registers (`c` unused without a
    secondary operation). `dst`: a register of its own (`reg`), the register of `a`, `b` or
    `c`, or `all` (one register as every operand, holding `a`). `regs`: the types of the
    registers of `d`, `a`, `b`, `c`. `guard`: None, True or False."""
    op, dt, at, sat, mode, sec = form
    return {"op": op, "dt": dt, "at": at, "sat": sat, "mode": mode, "sec": sec, "a": a & M32,
            "b": b & M32, "c": (c & M32) if sec else 0, "dst": dst, "guard": guard,
            "regs": regs}


def ops(kk):
    a, b, c = kk["a"], kk["b"], kk["c"]
    if kk["dst"] == "all":
        b = c = a
    return a, b, c


def spelling(kk):
    return ".".join([kk["op"], kk["dt"], kk["at"], "u32"] + (["sat"] if kk["sat"] else [])
                    + [kk["mode"]] + ([kk["sec"]] if kk["sec"] else []))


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
        for y in SHIFTS:
            CASES.append(case(form, x, y, CS[n % len(CS)]))
            n += 1
    for _ in range(8):
        CASES.append(case(form, draw(), draw_shift(), draw()))
# Registers of every 32-bit integer type, guards, the destination as a source, one register
# as all operands: for each instruction, with and without .sat, each mode, and each
# secondary operation, on mixed types.
for op in OPS:
    for sat in (False, True):
        for mode in MODES:
            for sec in SECS:
                form = (op, "s32", "u32", sat, mode, sec)
                for pos in range(4 if sec else 3):
                    for rt in ("s32", "b32"):
                        regs = ["u32"] * 4
                        regs[pos] = rt
                        CASES.append(case(form, 0x80FF017F, 0x00000003, 0x7FFFFF00, regs=tuple(regs)))
                for rt in ("s32", "b32"):
                    CASES.append(case(form, 0x80FF017F, 0x00000003, 0x7FFFFF00, regs=(rt,) * 4))
                for g in (True, False):
                    CASES.append(case(form, 0x00FF017F, 0x00000004, 0x00FFFF00, guard=g))
                for dst in (["a", "b", "c"] if sec else ["a", "b"]):
                    for g in (None, True, False):
                        CASES.append(case(form, 0x00FF017F, 0x00000004, 0x00FFFF00, dst=dst, guard=g))
                CASES.append(case(form, 0x00000005, 0, 0, dst="all"))
                CASES.append(case((op, "u32", "s32", sat, mode, sec), 0xFFFFFF21, 0, 0, dst="all"))
# The examples of the section, the second without its selector.
CASES.append(case(("vshl", "s32", "u32", False, "clamp", None), 0x00012345, 0x00000007, 0))
CASES.append(case(("vshr", "u32", "u32", False, "wrap", None), 0x89ABCDEF, 0x00000024, 0))
# Each side of each edge: (form, a, b, c, what the device gives).
BOUNDARY = [
    # The shift amount: .clamp at 31, 32 and above; .wrap at 31, 32, 33; vshr of a negative
    # .s32 and of the same word as .u32 by all ones
    (("vshl", "u32", "u32", False, "clamp", None), 0x00000001, 0x0000001F, 0, 0x80000000),
    (("vshl", "u32", "u32", False, "clamp", None), 0x00000001, 0x00000020, 0, 0x00000000),
    (("vshl", "u32", "u32", False, "clamp", None), 0x00000003, 0xFFFFFFFF, 0, 0x00000000),
    (("vshl", "u32", "u32", False, "wrap", None), 0x00000001, 0x0000001F, 0, 0x80000000),
    (("vshl", "u32", "u32", False, "wrap", None), 0x00000001, 0x00000020, 0, 0x00000001),
    (("vshl", "u32", "u32", False, "wrap", None), 0x00000001, 0x00000021, 0, 0x00000002),
    (("vshr", "s32", "s32", False, "clamp", None), 0x80000000, 0xFFFFFFFF, 0, 0xFFFFFFFF),
    (("vshr", "u32", "u32", False, "clamp", None), 0x80000000, 0xFFFFFFFF, 0, 0x00000000),
    (("vshr", "s32", "s32", False, "wrap", None), 0x80000000, 0x0000003F, 0, 0xFFFFFFFF),
    (("vshr", "s32", "s32", False, "wrap", None), 0x80000000, 0x00000040, 0, 0x80000000),
    # .sat: tmp within 34 bits and just outside, above and below
    (("vshl", "u32", "u32", True, "clamp", None), 0x00000001, 0x00000020, 0, 0xFFFFFFFF),
    (("vshl", "u32", "u32", True, "clamp", None), 0x00000002, 0x00000020, 0, 0x00000000),
    (("vshl", "u32", "u32", True, "clamp", None), 0x00000003, 0x0000001F, 0, 0xFFFFFFFF),
    (("vshl", "u32", "u32", True, "clamp", None), 0x00000004, 0x0000001F, 0, 0x00000000),
    (("vshl", "s32", "s32", True, "clamp", None), 0xFFFFFFFE, 0x00000020, 0, 0x80000000),
    (("vshl", "s32", "s32", True, "clamp", None), 0xFFFFFFFD, 0x00000020, 0, 0x7FFFFFFF),
    (("vshl", "s32", "u32", True, "wrap", None), 0x00000001, 0x0000001F, 0, 0x7FFFFFFF),
    (("vshl", "s32", "u32", True, "wrap", "add"), 0x00000003, 0x0000001F, 1, 0x80000000),
    (("vshl", "s32", "u32", True, "wrap", "add"), 0x00000004, 0x0000001F, 1, 0x80000001),
    # .min and .max without .sat: tmp within 33 bits and just outside, above and below
    (("vshl", "u32", "u32", False, "clamp", "max"), 0xFFFFFFFF, 0x00000000, 5, 0xFFFFFFFF),
    (("vshl", "u32", "u32", False, "clamp", "max"), 0x00000001, 0x00000020, 5, 0x00000000),
    (("vshl", "s32", "s32", False, "wrap", "min"), 0xFFFFFFFE, 0x0000001F, 5, 0x00000000),
    (("vshl", "s32", "s32", False, "wrap", "min"), 0xFFFFFFFD, 0x0000001F, 5, 0x80000000),
    (("vshl", "u32", "u32", False, "clamp", "add"), 0x00000001, 0x00000020, 5, 0x00000005),
    # The device: .u32 with .min and .max, no .sat, tmp negative; with c its low 32 bits
    (("vshr", "u32", "s32", False, "clamp", "min"), 0x00000000, 0x00000000, 5, 0x00000000),
    (("vshr", "u32", "s32", False, "clamp", "min"), 0xFFFFFFFF, 0x00000000, 5, 0x00000005),
    (("vshr", "u32", "s32", False, "clamp", "min"), 0xFFFFFFFF, 0x00000000, 0xFFFFFFFF, 0xFFFFFFFF),
    (("vshl", "u32", "s32", False, "wrap", "max"), 0xFFFFFFFF, 0x00000001, 5, 0xFFFFFFFE),
    (("vshl", "u32", "s32", False, "wrap", "max"), 0xFFFFFFFF, 0x00000001, 0xFFFFFFFE, 0xFFFFFFFE),
    # The device: .u32 with .sat and .min or .max, the clamped tmp below 2^31, at it, at
    # U32_MAX; c above, equal, below
    (("vshl", "u32", "u32", True, "clamp", "min"), 0x7FFFFFFF, 0x00000000, 0xC0000000, 0x7FFFFFFF),
    (("vshl", "u32", "u32", True, "clamp", "min"), 0x80000000, 0x00000000, 0xC0000000, 0xC0000000),
    (("vshl", "u32", "u32", True, "clamp", "min"), 0x80000000, 0x00000000, 0x80000000, 0x80000000),
    (("vshl", "u32", "u32", True, "clamp", "min"), 0x80000000, 0x00000000, 0x7FFFFFFF, 0x7FFFFFFF),
    (("vshl", "u32", "u32", True, "wrap", "max"), 0x80000001, 0x00000000, 0x80000005, 0x80000001),
    (("vshl", "u32", "u32", True, "clamp", "min"), 0x00000001, 0x00000020, 5, 0x00000005),
    (("vshl", "u32", "u32", True, "clamp", "max"), 0x00000001, 0x00000020, 5, 0xFFFFFFFF),
    (("vshr", "u32", "u32", True, "wrap", "max"), 0x80000000, 0x00000020, 0xFFFFFFF0, 0x80000000),
    (("vshl", "u32", "u32", True, "clamp", "add"), 0x00000001, 0x00000020, 1, 0x00000000),
    # .s32 with .min and .max: the device gives the section's result
    (("vshr", "s32", "s32", False, "clamp", "min"), 0xFFFFFFFF, 0x00000000, 5, 0xFFFFFFFF),
    (("vshl", "s32", "s32", True, "wrap", "max"), 0x7FFFFFFF, 0x00000001, 5, 0x7FFFFFFF),
    (("vshl", "s32", "u32", True, "clamp", "min"), 0x80000000, 0x00000001, 0x80000000, 0x80000000),
]
for _f, _a, _b, _c, _ in BOUNDARY:
    CASES.append(case(_f, _a, _b, _c))

# A case is there once.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> what the device gave for the cases of BOUNDARY (at -O0 and -O3).
RECORDED = {name(case(f, a, b, c)): d for f, a, b, c, d in BOUNDARY}

GATE_FORMS = [f"{op}.u32.u32.u32.clamp %x, %x, %x;" for op in OPS] + \
             [f"{op}.s32.s32.u32.sat.wrap.max %x, %x, %x, %x;" for op in OPS]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]

# The forms with an operand selector, outside the model (the syntax tree has no place for a
# selector): what `ptxas` takes of them, under PTX 9.2 for sm_120.
SELECTOR_FORMS = [
    ("vshr.u32.u32.u32.wrap %x, %x, %x.h1;", True),     # the example of the section
    ("vshl.s32.s32.u32.clamp %x, %x.b2, %x;", True),
    ("vshl.u32.u32.u32.sat.clamp %x.h0, %x, %x, %x;", True),
    ("vshr.s32.s32.u32.wrap.max %x, %x.b3, %x.b0, %x;", True),
    ("vshl.u32.u32.u32.clamp.add %x.h0, %x, %x, %x;", False),
    ("vshl.u32.u32.u32.clamp %x.h0, %x, %x;", False),
    ("vshl.u32.u32.u32.clamp %x, %x.b4, %x;", False),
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
    index = {1: 0}

    def slot(v):
        if v not in index:
            index[v] = len(mem)
            mem.append(v)
        return 8 * index[v]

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
    src, image = os.path.join(TMP, f"vshl{opt}.ptx"), os.path.join(TMP, f"vshl{opt}.o")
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
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, the rule of the device {model:#x}")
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
                    f"the section {want:#x}: " + ("the model stops" if out else "the model defines it"))
            if d == RECORDED[n]:
                print(f"ok    {tag}{n}: the device gives {d:#x}; {side}")
            else:
                print(f"FAIL  {tag}{n}: the device gives {d:#x}, recorded was {RECORDED[n]:#x}")
                fail = 1
    for n in sorted(set(RECORDED) - seen):
        print(f"FAIL  {tag}{n}: recorded, and not a case")
        fail = 1
    print(f"ok    {tag}{len(CASES)} cases: the device gives what the rule of the device says "
          f"in each; in {opens} the section gives no value and the device was not compared "
          f"with one; of the other {len(CASES) - opens}, the device gives the section's "
          f"result in the {len(CASES) - opens - stops} the model defines, and differs in the "
          f"{stops} where the model stops")
    return fail


def main():
    record = "--record" in sys.argv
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
