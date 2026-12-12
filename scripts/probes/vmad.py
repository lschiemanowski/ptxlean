#!/usr/bin/env python3
"""`vmad` on the device (PTX ISA 9.7.20.1.3).

```
vmad.dtype.atype.btype{.sat}{.scale}     d, {-}a{.asel}, {-}b{.bsel}, {-}c;
vmad.dtype.atype.btype.po{.sat}{.scale}  d, a{.asel}, b{.bsel}, c;
.dtype = .atype = .btype = { .u32, .s32 };
.scale = { .shr7, .shr15 };
```

```
signedFinal = isSigned(atype) || isSigned(btype) || (a.negate ^ b.negate) || c.negate;
tmp[127:0] = ta * tb;
lsb = 0;
if ( .po )                  {              lsb = 1; } else
if ( a.negate ^ b.negate )  { tmp = ~tmp;  lsb = 1; } else
if ( c.negate )             { c   = ~c;    lsb = 1; }
c128[127:0] = (signedFinal) sext32( c ) : zext ( c );
tmp = tmp + c128 + lsb;
switch( scale ) {
   case .shr7:   result = (tmp >>  7) & 0xffffffffffffffff;
   case .shr15:  result = (tmp >> 15) & 0xffffffffffffffff;
}
if ( .sat ) {
     if (signedFinal) result = CLAMP(result, S32_MAX, S32_MIN);
     else             result = CLAMP(result, U32_MAX, U32_MIN);
}
```

This runs the instruction on the local GPU and compares every result with the section, read
here in Python and not from the model (`section` below). For the forms without a negated
operand, the forms the model has (a negate cannot be written in its syntax):

* `a` and `b` the whole words, sign-extended for `.s32` and zero-extended for `.u32`, and
  their product as a number; `signedFinal` when `.atype` or `.btype` is `.s32`;
* `c` sign-extended when `signedFinal` and zero-extended otherwise ("Input c has the same
  sign as the intermediate result"), added, and 1 more with `.po`;
* with `.shr7` or `.shr15` the sum shifted right (towards minus infinity), and without
  `.scale` not shifted (the pseudocode has no case for it); the low 64 bits, read as
  signed when `signedFinal` ("sign-extended if the final result is signed, and
  zero-extended otherwise"); for these forms the number fits, so the 64 bits are exact;
* with `.sat` the clamp to the range of `.s32` when `signedFinal` and of `.u32` otherwise
  ("based on the type (signed or unsigned) of the final result"), whatever `.dtype` is;
* the low 32 bits.

The forms with a negated operand are run as well, so that the record shows what the
device does: for each pair of source types, `-a`, `-b`, `-c`, `-a, -b` and `-a, -b, -c`,
with each `.dtype`, with and without `.sat`, and each `.scale`. Their result is compared
with the text (`text_neg`) and with the pseudocode (`pseudo_neg`), which differ, and with
the rule the device follows (`device`); the probe fails where the device does not follow
that rule. They are not the model's.

**Where the device differs** (`docs/deviations.md`, the entry of `vmad`): it sign-extends `a`,
`b` and `c` from 32 bits whatever the types, and does the rest as the pseudocode says
(`device`). This is the one rule found to fit every case, not read from code; the probe
checks it in each. The model stops (`Vmad.outsideOf`) exactly where it differs from the
section, which is only with `.sat` or `.scale`. The cases of `BOUNDARY` are on each side of
the top bit of a `.u32` source and of `c`, at the clamps and at the edges of 64 bits, each with
what the device gave, which must come again.

For every case the probe checks that the device gives what `device` says, and for the forms
without a negate that the model stops (`outside`) exactly where the device differs from the
section. `ptxas` is asked which spellings with negates it takes (the section: "Source
operands may not be negated in .po mode", "PTX allows negation of either (a*b) or c"), and
which selectors; and whether it takes `vmad` under versions from PTX 7.0 and targets from
`sm_75`.

The grid, for each of the 96 forms without a negate (eight triples of types, with and
without `.po`, with and without `.sat`, no `.scale`, `.shr7`, `.shr15`): every pair of the
eight values of `VALUES` as `a` and `b`, with each of the five values of `CS` as `c`; and
eight random cases (`random.Random(2030)`). For each of the 240 forms with a negate: every
pair of `VALUES`, with `c` one of `CS` in turn, and four random cases. And for some forms:
registers of `.s32` and `.b32` in each place, a guard that holds and one that does not, the
destination the same register as `a`, `b` and `c`, one register as all operands; the two
examples of the section without their selector; and the cases of `BOUNDARY`. A register is
loaded from memory, so that the assembler does not know its value. The module is assembled by `ptxas -O0` and again by
`ptxas -O3`.

  vmad.py            -O0 and -O3: compare; exit status 1 on a difference
  vmad.py --record   also print what the device gives for every case
  vmad.py --dump F   write every case with what the device gives at -O0 to F, as JSON
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
M32 = 2**32 - 1
M64 = 2**64 - 1

TYPES = ["u32", "s32"]
SCALES = [0, 7, 15]
NEGS = [(False, False, False), (True, False, False), (False, True, False),
        (False, False, True), (True, True, False), (True, True, True)]
FORMS = [(dt, at, bt, po, sat, sc, NEGS[0]) for dt in TYPES for at in TYPES for bt in TYPES
         for po in (False, True) for sat in (False, True) for sc in SCALES]
NEG_FORMS = [(dt, at, bt, False, sat, sc, ng) for dt in TYPES for at in TYPES for bt in TYPES
             for sat in (False, True) for sc in SCALES for ng in NEGS[1:]]
VALUES = [0x00000000, 0x00000001, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF,
          0xFFFFFFFE, 0x12345678]
CS = [0x00000000, 0x00000001, 0xFFFFFFFF, 0x7FFFFFFF, 0x80000000]
REGS = ["u32", "s32", "b32"]
RNG = random.Random(2030)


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


def ext(signed, x):
    """The word as a number, sign-extended or zero-extended."""
    x &= M32
    return x - 2**32 if signed and x >= 2**31 else x


def sx(t): return t == "s32"


def signed_final(kk):
    na, nb, nc = kk["neg"]
    return sx(kk["at"]) or sx(kk["bt"]) or (na != nb) or nc


def clamp(signed, v):
    return max(-2**31, min(2**31 - 1, v)) if signed else max(0, min(M32, v))


def to64(signed, v):
    """The low 64 bits, read as signed or unsigned."""
    v &= M64
    return v - 2**64 if signed and v >= 2**63 else v


def section(kk):
    """The destination as the section gives it, for a form without a negate."""
    if kk["guard"] is False:
        return before(kk)
    a, b, c = ops(kk)
    sf = signed_final(kk)
    t = ext(sx(kk["at"]), a) * ext(sx(kk["bt"]), b) + ext(sf, c) + (1 if kk["po"] else 0)
    r = to64(sf, t >> kk["scale"])
    if kk["sat"]:
        r = clamp(sf, r)
    return r & M32


def text_neg(kk):
    """A form with a negate as the text reads: the product negated when exactly one of `a`
    and `b` is; `c` with the sign of the intermediate result, negated; the exact number,
    shifted; saturated by the sign of the final result."""
    a, b, c = ops(kk)
    na, nb, nc = kk["neg"]
    si = sx(kk["at"]) or sx(kk["bt"]) or (na != nb)
    sf = signed_final(kk)
    p = ext(sx(kk["at"]), a) * ext(sx(kk["bt"]), b)
    cc = ext(si, c)
    t = (-p if na != nb else p) + (-cc if nc else cc)
    r = t >> kk["scale"]
    if kk["sat"]:
        r = clamp(sf, r)
    return r & M32


def pseudo_neg(kk):
    """A form with a negate as the pseudocode has it: `~tmp + 1`, or `~c` of 32 bits and then
    `c` extended by `signedFinal`, plus 1; the low 64 bits after the shift, read as signed when
    `signedFinal` (the description); saturated by `signedFinal`."""
    a, b, c = ops(kk)
    na, nb, nc = kk["neg"]
    sf = signed_final(kk)
    t = ext(sx(kk["at"]), a) * ext(sx(kk["bt"]), b)
    lsb = 0
    if na != nb:
        t, lsb = ~t, 1
    elif nc:
        c, lsb = ~c & M32, 1
    t = t + ext(sf, c) + lsb
    r = to64(sf, t >> kk["scale"])
    if kk["sat"]:
        r = clamp(sf, r)
    return r & M32


def device(kk):
    """What the device computes (the deviation below): `a`, `b` and `c` each sign-extended
    from 32 bits, whatever `.atype`, `.btype` and `.dtype` are; the product negated when
    exactly one of `a` and `b` is, `c` negated when it is; 1 more with `.po`; with `.scale` the
    sum shifted right and its low 64 bits read as signed when `signedFinal`; with `.sat` the
    clamp by `signedFinal`; the low 32 bits. Found to fit every case of this probe."""
    if kk["guard"] is False:
        return before(kk)
    a, b, c = ops(kk)
    na, nb, nc = kk["neg"]
    sf = signed_final(kk)
    p = ext(True, a) * ext(True, b)
    cc = ext(True, c)
    t = (-p if na != nb else p) + (-cc if nc else cc) + (1 if kk["po"] else 0)
    r = to64(sf, t >> kk["scale"]) if kk["scale"] else t
    if kk["sat"]:
        r = clamp(sf, r)
    return r & M32


def outside(kk):
    """Where the model stops, for a form without a negate: the device differs from the
    section."""
    return not any(kk["neg"]) and device(kk) != section(kk)


def case(form, a, b, c, dst="reg", guard=None, regs=("u32",) * 4):
    dt, at, bt, po, sat, sc, neg = form
    return {"dt": dt, "at": at, "bt": bt, "po": po, "sat": sat, "scale": sc, "neg": neg,
            "a": a & M32, "b": b & M32, "c": c & M32, "dst": dst, "guard": guard, "regs": regs}


def ops(kk):
    a, b, c = kk["a"], kk["b"], kk["c"]
    if kk["dst"] == "all":
        b = c = a
    return a, b, c


def spelling(kk):
    return ".".join(["vmad", kk["dt"], kk["at"], kk["bt"]] + (["po"] if kk["po"] else [])
                    + (["sat"] if kk["sat"] else [])
                    + ([f"shr{kk['scale']}"] if kk["scale"] else []))


def name(kk):
    a, b, c = ops(kk)
    na, nb, nc = kk["neg"]
    srcs = f"{'-' if na else ''}{a:#x}, {'-' if nb else ''}{b:#x}, {'-' if nc else ''}{c:#x}"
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
    for x in VALUES:
        for y in VALUES:
            for z in CS:
                CASES.append(case(form, x, y, z))
    for _ in range(8):
        CASES.append(case(form, draw(), draw(), draw()))
for form in NEG_FORMS:
    n = 0
    for x in VALUES:
        for y in VALUES:
            CASES.append(case(form, x, y, CS[n % len(CS)]))
            n += 1
    for _ in range(4):
        CASES.append(case(form, draw(), draw(), draw()))
# Registers of every 32-bit integer type, guards, the destination as a source, one register
# as all operands.
for po in (False, True):
    for sat in (False, True):
        for sc in SCALES:
            form = ("s32", "u32", "s32", po, sat, sc, NEGS[0])
            for pos in range(4):
                for rt in ("s32", "b32"):
                    regs = ["u32"] * 4
                    regs[pos] = rt
                    CASES.append(case(form, 0x80FF017F, 0xFE7F8002, 0x7FFFFF00, regs=tuple(regs)))
            for rt in ("s32", "b32"):
                CASES.append(case(form, 0x80FF017F, 0xFE7F8002, 0x7FFFFF00, regs=(rt,) * 4))
            for g in (True, False):
                CASES.append(case(form, 0x80FF017F, 0x7E7F8002, 0x00FFFF00, guard=g))
            for dst in ("a", "b", "c"):
                for g in (None, True, False):
                    CASES.append(case(form, 0x80FF017F, 0x7E7F8002, 0x00FFFF00, dst=dst, guard=g))
            CASES.append(case(form, 0x80FF017F, 0, 0, dst="all"))
            CASES.append(case(("u32", "u32", "u32", po, sat, sc, NEGS[0]), 0x7FFF0000, 0x00FF00FF, 0x00001234, dst="all"))
# The example of the section that has no selector, `vmad.s32.s32.u32.sat r0, r1, r2, -r3`,
# and the other without its selectors.
CASES.append(case(("s32", "s32", "u32", False, True, 0, (False, False, True)), 0x12345678, 0x00000100, 0x00000064))
CASES.append(case(("u32", "u32", "u32", False, False, 15, NEGS[0]), 0x0000FFFF, 0x0000FFFF, 0x00001234))

# A case is there once.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> what the device gave (RTX 5090, CUDA 13.2), which must come again.
# Each side of the edges: a source of a .u32 type, or c with two .u32 sources, with its top bit
# clear and set; the clamp of .sat at both ends of .u32 and .s32; the sums at the edges of 64
# bits. (form, a, b, c, what the device gives, RTX 5090, CUDA 13.2, at -O0 and -O3.)
NONE = NEGS[0]
BOUNDARY = [
    (('u32', 'u32', 'u32', False, True, 0, NONE), 0x7fffffff, 0x7fffffff, 0x00000000, 0xffffffff),  # the model defines it
    (('u32', 'u32', 'u32', False, True, 0, NONE), 0x7fffffff, 0x00000002, 0x7fffffff, 0xffffffff),  # the model defines it
    (('u32', 'u32', 'u32', False, True, 0, NONE), 0x00000000, 0x00000000, 0x7fffffff, 0x7fffffff),  # the model defines it
    (('u32', 'u32', 'u32', False, True, 0, NONE), 0x00000000, 0x00000000, 0x80000000, 0x00000000),  # the section 0x80000000: the model stops
    (('u32', 'u32', 'u32', False, True, 0, NONE), 0x00000001, 0x80000000, 0x00000000, 0x00000000),  # the section 0x80000000: the model stops
    (('u32', 'u32', 'u32', False, False, 0, NONE), 0xffffffff, 0xffffffff, 0xffffffff, 0x00000000),  # the model defines it
    (('u32', 'u32', 'u32', False, False, 15, NONE), 0x00000001, 0x7fffffff, 0x00000000, 0x0000ffff),  # the model defines it
    (('u32', 'u32', 'u32', False, False, 15, NONE), 0x00000001, 0x80000000, 0x00000000, 0xffff0000),  # the section 0x00010000: the model stops
    (('u32', 'u32', 'u32', True, False, 15, NONE), 0x7fffffff, 0x7fffffff, 0x7fffffff, 0xffff0000),  # the model defines it
    (('u32', 'u32', 'u32', True, False, 15, NONE), 0xffffffff, 0xffffffff, 0xffffffff, 0x00000000),  # the section 0xfffe0000: the model stops
    (('s32', 's32', 'u32', False, False, 7, NONE), 0x00000001, 0x7fffffff, 0x00000000, 0x00ffffff),  # the model defines it
    (('s32', 's32', 'u32', False, False, 7, NONE), 0x00000001, 0x80000000, 0x00000000, 0xff000000),  # the section 0x01000000: the model stops
    (('s32', 's32', 'u32', False, False, 7, NONE), 0xffffffff, 0x7fffffff, 0x80000000, 0xfe000000),  # the model defines it
    (('s32', 's32', 's32', True, True, 7, NONE), 0x80000000, 0x80000000, 0x7fffffff, 0x7fffffff),  # the model defines it
    (('s32', 's32', 's32', False, True, 0, NONE), 0x80000000, 0x7fffffff, 0x80000000, 0x80000000),  # the model defines it
    (('u32', 's32', 's32', False, True, 15, NONE), 0x80000000, 0x80000000, 0x7fffffff, 0x7fffffff),  # the model defines it
    (('s32', 'u32', 's32', False, True, 0, NONE), 0xffffffff, 0x80000000, 0x80000000, 0x00000000),  # the section 0x80000000: the model stops
    (('s32', 'u32', 's32', False, True, 0, NONE), 0x7fffffff, 0x80000000, 0x80000000, 0x80000000),  # the model defines it
    (('u32', 's32', 'u32', True, True, 15, NONE), 0x80000000, 0x7fffffff, 0xffffffff, 0x80000000),  # the model defines it
]
RECORDED = {name(case(f, a, b, c)): d for f, a, b, c, d in BOUNDARY}
for _f, _a, _b, _c, _ in BOUNDARY:
    if name(case(_f, _a, _b, _c)) not in {name(kk) for kk in CASES}:
        CASES.append(case(_f, _a, _b, _c))

# What ptxas takes of the spellings with a negate and with a selector (PTX 9.2, sm_120).
PTXAS_FORMS = [
    ("vmad.u32.u32.u32 %x, -%x, %x, %x;", True),
    ("vmad.u32.u32.u32 %x, %x, -%x, %x;", True),
    ("vmad.u32.u32.u32 %x, %x, %x, -%x;", True),
    ("vmad.u32.u32.u32 %x, -%x, -%x, %x;", True),
    ("vmad.u32.u32.u32 %x, -%x, -%x, -%x;", True),
    ("vmad.s32.s32.u32.sat %x, %x, %x, -%x;", True),          # the example of the section
    ("vmad.u32.u32.u32 %x, -%x, %x, -%x;", False),            # (a*b) and c negated
    ("vmad.u32.u32.u32 %x, %x, -%x, -%x;", False),
    ("vmad.u32.u32.u32.po %x, -%x, %x, %x;", False),          # a negate with .po
    ("vmad.u32.u32.u32.po %x, %x, %x, -%x;", False),
    ("vmad.u32.u32.u32.po %x, -%x, -%x, %x;", True),           # ptxas takes it; the text does not
    ("vmad.u32.u32.u32 -%x, %x, %x, %x;", False),             # a negated destination
    ("vmad.u32.u32.u32.shr15 %x, %x.h0, %x.h0, %x;", True),   # the example of the section
    ("vmad.s32.u32.s32 %x, %x.b3, %x.b0, %x;", True),
    ("vmad.u32.u32.u32 %x.h0, %x, %x, %x;", False),           # a selector on d or c
    ("vmad.u32.u32.u32 %x, %x, %x, %x.b0;", False),
]

GATE_FORMS = ["vmad.u32.u32.u32 %x, %x, %x, %x;", "vmad.s32.u32.s32.po.sat.shr15 %x, %x, %x, %x;"]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]


def takes(form, version, tgt):
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; " + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def kernel(cases):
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
            body.append(f" ld.global.b32 {cr}, [%buf+{slot(c)}];")
        if kk["dst"] == "reg":
            d = f"%d_{rd}"
            body.append(f" ld.global.b32 {d}, [%buf+{slot(BEFORE)}];")
        else:
            d = {"a": ar, "b": br, "c": cr, "all": ar}[kk["dst"]]
        guard = {None: "", True: "@%p ", False: "@%q "}[kk["guard"]]
        na, nb, nc = kk["neg"]
        srcs = f"{'-' if na else ''}{ar}, {'-' if nb else ''}{br}, {'-' if nc else ''}{cr}"
        body.append(f" {guard}{spelling(kk)} {d}, {srcs};")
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
    src, image = os.path.join(TMP, f"vmad{opt}.ptx"), os.path.join(TMP, f"vmad{opt}.o")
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
    got = []
    for i in range(0, len(CASES), 2000):
        got += run(CASES[i:i + 2000], opt)
    return list(zip(CASES, got))


def compare(opt, record):
    tag = "" if opt == "-O0" else f"{opt}: "
    fail, stops, seen = 0, 0, set()
    plain = negs = n_text = n_pseudo = 0
    for kk, d in observe(opt):
        n, rule = name(kk), device(kk)
        neg = any(kk["neg"]) and kk["guard"] is not False
        if record:
            print(f"    {tag}{n!r}: {d:#x}")
        if d != rule:
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, the rule {rule:#x}")
            fail = 1
        if neg:
            negs += 1
            n_text += d == text_neg(kk)
            n_pseudo += d == pseudo_neg(kk)
        else:
            plain += 1
            want, out = section(kk), outside(kk)
            stops += out
            if out and d == want:
                print(f"FAIL  {tag}{n}: the model stops, and the device gives the section's result {d:#x}")
                fail = 1
            if not out and d != want:
                print(f"FAIL  {tag}{n}: the device gives {d:#x}, the section gives {want:#x}, and the model defines it")
                fail = 1
        if n in RECORDED:
            seen.add(n)
            if d == RECORDED[n]:
                print(f"ok    {tag}{n}: the device gives {d:#x}, as recorded")
            else:
                print(f"FAIL  {tag}{n}: the device gives {d:#x}, recorded was {RECORDED[n]:#x}")
                fail = 1
    for n in sorted(set(RECORDED) - seen):
        print(f"FAIL  {tag}{n}: recorded, and not a case")
        fail = 1
    print(f"ok    {tag}{len(CASES)} cases: the device gives what the rule says in each. "
          f"Without a negate {plain}: the section's result in the {plain - stops} the model "
          f"defines, another in the {stops} where the model stops. With a negate (outside the "
          f"model) {negs}: the text's reading in {n_text}, the pseudocode's in {n_pseudo}")
    return fail


def main():
    record = "--record" in sys.argv
    if "--dump" in sys.argv:
        import json
        path = sys.argv[sys.argv.index("--dump") + 1]
        json.dump([[kk, d] for kk, d in observe("-O0")], open(path, "w"))
        return 0
    fail = compare("-O0", record) | compare("-O3", record)
    for form, want in PTXAS_FORMS:
        got = takes(form, "9.2", "120")
        verdict = "takes it" if got else "rejects it"
        if got == want:
            print(f"ok    ptxas: {form} {verdict}")
        else:
            print(f"FAIL  ptxas: {form} {verdict}, which was recorded the other way")
            fail = 1
    for form in GATE_FORMS:
        for v, tgt in GATE_AT:
            sp = form.split(" ")[0]
            if takes(form, v, tgt):
                print(f"ok    ptxas, PTX {v}, sm_{tgt}: {sp}: takes it")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {sp}: rejects it, and the section has it from PTX 2.0 on sm_20")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
