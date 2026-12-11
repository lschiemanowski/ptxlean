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

**Where the device does not give the section's result**, the model stops as unsupported at
run time (`Vadd.outside`), and this probe holds the same rule (`outside` below):

* (A) `.sat` with `.dtype = .u32` and `tmp` above `U32_MAX`: not clamped, the low 32 bits
  are written;
* (B) `.min` or `.max` as the secondary operation where `tmp` (after `.sat`) is not a number
  of `.dtype`;
* (C) `vadd` and `vsub` with `.min` or `.max` and `.dtype = .u32`, where `tmp` and `c` are
  both `2^31` or more.

For every case the probe checks that the device gives the section's result where the rule
does not hold, and that every case where the device differs from the section is one where
the rule holds. Where it holds, the case is not compared, and the count of those where the
device differs is printed. The cases of `DEVIATES` are recorded: one for each part of the
rule, with what the device gave (RTX 5090, CUDA 13.2; `docs/deviations.md`, DXX), which must
come again.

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


def outside(kk):
    """The rule of `Vadd.outside`: where the model stops as unsupported."""
    if kk["guard"] is False:
        return False
    raw, t = tmp_of(kk)
    c = ext(kk["dt"], ops(kk)[2])
    if kk["sat"] and kk["dt"] == "u32" and raw > M32:
        return True
    if kk["sec"] in ("min", "max"):
        if not lo(kk["dt"]) <= t <= hi(kk["dt"]):
            return True
        if kk["op"] in ("vadd", "vsub") and kk["dt"] == "u32" and t >= 2**31 and c >= 2**31:
            return True
    return False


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
# The recorded cases of DEVIATES.
CASES.append(case(("vadd", "s32", "s32", "s32", False, "min"), 0x7FFFFFFF, 0x7FFFFFFF, 0xFFFFFFFF))
CASES.append(case(("vadd", "u32", "u32", "u32", False, "min"), 0x00000001, 0x80000000, 0xFFFFFFFF))

# A case is there once.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> what the device gives, where the model stops (`outside`): one case of each part
# of the rule, seen 2026-12-11, RTX 5090, CUDA 13.2, at -O0 and -O3 (DXX).
DEVIATES = {
    # (A) .sat with .u32 and tmp above U32_MAX: not clamped
    "vadd.u32.u32.u32.sat 0xffffffff, 0xfffffffe": 0xFFFFFFFD,
    # (B) .min with tmp not a number of .s32: 0x7fffffff + 0x7fffffff compared as -2
    "vadd.s32.s32.s32.min 0x7fffffff, 0x7fffffff, 0xffffffff": 0xFFFFFFFE,
    # (C) vadd with .u32 and .min, tmp and c both 2^31 or more
    "vadd.u32.u32.u32.min 0x1, 0x80000000, 0xffffffff": 0xFFFFFFFF,
}
DEVIATES_O3 = {}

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
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
    tag = "" if opt == "-O0" else f"{opt}: "
    fail, used, stops, differ = 0, set(), 0, 0
    for kk, d in observe(opt):
        n, want, out = name(kk), section(kk), outside(kk)
        if record:
            print(f"    {tag}{n!r}: {d:#x},   the section gives {want:#x}" +
                  ("   (the model stops)" if out else "") + ("" if d == want else "   <-- differs"))
        if out:
            stops += 1
            differ += d != want
            if n in deviates:
                used.add(n)
                if d == deviates[n] and d != want:
                    print(f"ok    {tag}{n}   (the device gives {d:#x}, the section {want:#x}: DXX)")
                else:
                    print(f"FAIL  {tag}{n}: the device gives {d:#x}, recorded was {deviates[n]:#x}, the section gives {want:#x}")
                    fail = 1
        elif n in deviates:
            print(f"FAIL  {tag}{n}: listed as a deviation, and the model defines it")
            fail = 1
        elif d == want:
            if record:
                continue
        else:
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, the section gives {want:#x}, and the model defines it")
            fail = 1
    for n in sorted(set(deviates) - used):
        print(f"FAIL  {tag}{n}: listed as a deviation, and not a case")
        fail = 1
    print(f"ok    {tag}{len(CASES)} cases: the device gives the section's result in each of the "
          f"{len(CASES) - stops} the model defines; the model stops in {stops}, of which the "
          f"device differs from the section in {differ}")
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
