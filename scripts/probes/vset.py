#!/usr/bin/env python3
"""`vset` on the device (PTX ISA 9.7.20.1.4).

```
vset.atype.btype.cmp       d, a{.asel}, b{.bsel};
vset.atype.btype.cmp.op2   d, a{.asel}, b{.bsel}, c;
vset.atype.btype.cmp  d.dsel, a{.asel}, b{.bsel}, c;
.atype = .btype = { .u32, .s32 };
.cmp   = { .eq, .ne, .lt, .le, .gt, .ge };
.op2   = { .add, .min, .max };
```

```
ta = partSelectSignExtend( a, atype, asel );
tb = partSelectSignExtend( b, btype, bsel );
tmp = compare( ta, tb, cmp ) ? 1 : 0;
d = optSecondaryOp( op2, tmp, c );
d = optMerge( dsel, tmp, c );
```

"The intermediate result of the comparison is always unsigned, and therefore destination d
and operand c are also unsigned."

This runs the instruction on the local GPU and compares every result with the section,
read here in Python and not from the model: without a selector, `a` and `b` are the whole
words, sign-extended for `.s32` and zero-extended for `.u32`, and compared as numbers;
`tmp` is 1 where the comparison holds and 0 where it does not; the secondary operation
takes `c` as an unsigned number, `tmp + c`, `MIN(tmp, c)` or `MAX(tmp, c)` (`optSecOp`,
9.7.20.1); the low 32 bits are written. The forms with a selector are outside the model and
are not run (`ptxas` is asked whether it takes some of them).

**Where the device does not give the section's result** (`docs/deviations.md`, D42), the
model stops as unsupported at run time, exactly there: `Vset.outsideOf` holds where what the
device computes (`Vset.deviceOf`) differs from the section's result. What the device
computes was found from the values (no code of `ptxas` was read), and this probe has it too
(`device` below) and checks it against the device in every case: as the section, except
that with `.min` and `.max` and `.atype = .s32` the comparison takes `c` sign-extended, as a
`.s32`, where the section has it unsigned. So for a `c` from `0x80000000` on, `.min` gives
`c` and `.max` gives `tmp`. With `.atype = .u32`, whatever `.btype`, and with `.add`, the
device gives the section's result.

For every case the probe checks that the device gives what `device` says, and that the
model stops (D42) where the device differs from the section and nowhere else. The cases of
`BOUNDARY` are on each side of the edge of D42 and at the comparisons of a `.u32` with a
`.s32`, each with what the device gave (RTX 5090, CUDA 13.2), which must come again.

The grid, for each of the 96 forms (four pairs of types, six comparisons, no secondary
operation and each of the three):

* **every pair** of the eight values of `VALUES` (zero, one, the edges of `.s32` and `.u32`,
  and one more) as `a` and `b`; with a secondary operation, with each of the six values of
  `CS` as `c` (0, 1, all ones, `0x7fffffff`, `0x80000000`, and one more);
* **eight random cases**, `random.Random(2041)`.

And for some forms: registers of `.s32` and `.b32` (5.2.1) as each operand and as all of
them; a guard that holds and one that does not; the destination the same register as `a`,
as `b` and as `c`; one register as all operands; and the first example of the section,
`vset.s32.u32.lt r1, r2, r3`. A register operand is loaded from memory, so that the
assembler does not know its value. The module is assembled by `ptxas -O0`, the toolchain
the model is of, and then by `ptxas -O3`.

After the device, `ptxas` alone is asked which selector forms it takes, and whether it
takes `vset` under versions from PTX 7.0 and targets from `sm_75`: the section has it from
PTX 2.0 on `sm_20`.

  vset.py            -O0 and -O3: compare with the spec; exit status 1 on a difference
  vset.py --record   also print what the device gives for every case
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
M32 = 2**32 - 1

TYPES = ["u32", "s32"]
CMPS = ["eq", "ne", "lt", "le", "gt", "ge"]
SECS = [None, "add", "min", "max"]
FORMS = [(at, bt, cmp, sec) for at in TYPES for bt in TYPES for cmp in CMPS for sec in SECS]
VALUES = [0x00000000, 0x00000001, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF,
          0xFFFFFFFE, 0x12345678]
CS = [0x00000000, 0x00000001, 0xFFFFFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFF0]
REGS = ["u32", "s32", "b32"]
RNG = random.Random(2041)


def draw():
    k = RNG.randrange(4)
    if k == 0:
        return RNG.getrandbits(32)
    if k == 1:
        return M32 - RNG.getrandbits(16)
    if k == 2:
        return (2**31 + RNG.getrandbits(16) - 2**15) & M32
    return RNG.getrandbits(16)


def ext(t, x):
    """`partSelectSignExtend(x, t)` without a selector: the whole word as a number."""
    x &= M32
    return x - 2**32 if t == "s32" and x >= 2**31 else x


def compare(cmp, a, b):
    return {"eq": a == b, "ne": a != b, "lt": a < b, "le": a <= b, "gt": a > b,
            "ge": a >= b}[cmp]


def tmp_of(kk):
    a, b, _ = ops(kk)
    return 1 if compare(kk["cmp"], ext(kk["at"], a), ext(kk["bt"], b)) else 0


def section(kk):
    """The destination after the instruction, as the section gives it: `c` unsigned."""
    if kk["guard"] is False:
        return before(kk)
    t = tmp_of(kk)
    c = ops(kk)[2] & M32
    v = {None: t, "add": t + c, "min": min(t, c), "max": max(t, c)}[kk["sec"]]
    return v & M32


def device(kk):
    """What the device computes (D42): as the section, but with `.min` and `.max` and
    `.atype = .s32` the comparison takes `c` sign-extended, as a `.s32`."""
    if kk["guard"] is False:
        return before(kk)
    t = tmp_of(kk)
    c = ops(kk)[2] & M32
    if kk["sec"] in ("min", "max") and kk["at"] == "s32":
        c = ext("s32", c)
    v = {None: t, "add": t + c, "min": min(t, c), "max": max(t, c)}[kk["sec"]]
    return v & M32


def outside(kk):
    """The rule of `Vset.outsideOf`: the model stops where the device differs from the
    section."""
    return device(kk) != section(kk)


def case(form, a, b, c, dst="reg", guard=None, regs=("u32",) * 4):
    at, bt, cmp, sec = form
    return {"at": at, "bt": bt, "cmp": cmp, "sec": sec, "a": a & M32, "b": b & M32,
            "c": (c & M32) if sec else 0, "dst": dst, "guard": guard, "regs": regs}


def ops(kk):
    a, b, c = kk["a"], kk["b"], kk["c"]
    if kk["dst"] == "all":
        b = a
        c = a if kk["sec"] else 0
    return a, b, c


def spelling(kk):
    return ".".join(["vset", kk["at"], kk["bt"], kk["cmp"]] + ([kk["sec"]] if kk["sec"] else []))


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
    for x in VALUES:
        for y in VALUES:
            for c in (CS if form[3] else [0]):
                CASES.append(case(form, x, y, c))
    for _ in range(8):
        CASES.append(case(form, draw(), draw(), draw()))
# Registers of every 32-bit integer type, guards, the destination as a source, one register
# as all operands: for each comparison and each secondary operation, on mixed types.
for cmp in CMPS:
    for sec in SECS:
        form = ("u32", "s32", cmp, sec)
        for pos in range(4 if sec else 3):
            for rt in ("s32", "b32"):
                regs = ["u32"] * 4
                regs[pos] = rt
                CASES.append(case(form, 0x80FF017F, 0xFE7F8002, 0xFFFFFF00, regs=tuple(regs)))
        for rt in ("s32", "b32"):
            CASES.append(case(form, 0x80FF017F, 0xFE7F8002, 0xFFFFFF00, regs=(rt,) * 4))
        for g in (True, False):
            CASES.append(case(form, 0x80FF017F, 0x7E7F8002, 0x00FFFF00, guard=g))
        for dst in (["a", "b", "c"] if sec else ["a", "b"]):
            for g in (None, True, False):
                CASES.append(case(form, 0x80FF017F, 0x7E7F8002, 0x00FFFF00, dst=dst, guard=g))
        CASES.append(case(form, 0x80FF017F, 0, 0, dst="all"))
        CASES.append(case(("s32", "s32", cmp, sec), 0x00000007, 0, 0, dst="all"))
# The first example of the section (the second has a selector).
CASES.append(case(("s32", "u32", "lt", None), 0xFFFFFFFF, 0x00000000, 0))
# Each side of the edge of D42, and the comparisons of the numbers: (form, a, b, c, what
# the device gives). Where the device gives the section's result the model defines the
# case; elsewhere it stops.
BOUNDARY = [
    # .max with .atype = .s32: c 0x7fffffff and 0x80000000, tmp 1 and 0
    (("s32", "u32", "eq", "max"), 0x00000000, 0x00000000, 0x7FFFFFFF, 0x7FFFFFFF),
    (("s32", "u32", "eq", "max"), 0x00000000, 0x00000000, 0x80000000, 0x00000001),
    (("s32", "u32", "eq", "max"), 0x00000000, 0x00000000, 0xFFFFFFFF, 0x00000001),
    (("s32", "u32", "eq", "max"), 0x00000000, 0x00000001, 0xFFFFFFFF, 0x00000000),
    (("s32", "u32", "eq", "max"), 0x00000000, 0x00000001, 0x00000000, 0x00000000),
    # .min with .atype = .s32: c 0, 1, 0x7fffffff, and from 0x80000000 on
    (("s32", "s32", "lt", "min"), 0xFFFFFFFF, 0x00000000, 0x00000000, 0x00000000),
    (("s32", "s32", "lt", "min"), 0xFFFFFFFF, 0x00000000, 0x00000001, 0x00000001),
    (("s32", "s32", "lt", "min"), 0xFFFFFFFF, 0x00000000, 0x7FFFFFFF, 0x00000001),
    (("s32", "s32", "lt", "min"), 0xFFFFFFFF, 0x00000000, 0x80000000, 0x80000000),
    (("s32", "s32", "lt", "min"), 0xFFFFFFFF, 0x00000000, 0xFFFFFFF0, 0xFFFFFFF0),
    # .atype = .u32: c unsigned, as the section says, whatever .btype; c 0x7fffffff and
    # 0x80000000 with .max and .min, the edge of D42 with the other .atype
    (("u32", "u32", "lt", "max"), 0x00000000, 0x00000001, 0x7FFFFFFF, 0x7FFFFFFF),
    (("u32", "u32", "lt", "max"), 0x00000000, 0x00000001, 0x80000000, 0x80000000),
    (("u32", "s32", "lt", "min"), 0x00000000, 0x00000001, 0x7FFFFFFF, 0x00000001),
    (("u32", "s32", "lt", "min"), 0x00000000, 0x00000001, 0x80000000, 0x00000001),
    (("u32", "s32", "gt", "max"), 0xFFFFFFFF, 0xFFFFFFFF, 0x80000000, 0x80000000),
    (("u32", "s32", "gt", "min"), 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0x00000001),
    (("u32", "u32", "ge", "min"), 0x80000000, 0x7FFFFFFF, 0xFFFFFFFF, 0x00000001),
    # .add: the low 32 bits of tmp + c, with either .atype
    (("s32", "u32", "ne", "add"), 0x00000000, 0x00000001, 0xFFFFFFFF, 0x00000000),
    (("u32", "u32", "ne", "add"), 0x00000000, 0x00000000, 0xFFFFFFFF, 0xFFFFFFFF),
    # the comparison of the numbers, each source by its type
    (("u32", "s32", "gt", None), 0xFFFFFFFF, 0xFFFFFFFF, 0, 0x00000001),
    (("s32", "u32", "lt", None), 0xFFFFFFFF, 0xFFFFFFFF, 0, 0x00000001),
    (("u32", "u32", "eq", None), 0xFFFFFFFF, 0xFFFFFFFF, 0, 0x00000001),
    (("s32", "u32", "eq", None), 0xFFFFFFFF, 0xFFFFFFFF, 0, 0x00000000),
    (("s32", "s32", "le", None), 0x80000000, 0x7FFFFFFF, 0, 0x00000001),
    (("u32", "u32", "le", None), 0x80000000, 0x7FFFFFFF, 0, 0x00000000),
    (("u32", "s32", "ge", None), 0x80000000, 0x80000000, 0, 0x00000001),
    (("s32", "s32", "ne", None), 0x80000000, 0x80000000, 0, 0x00000000),
]
for _f, _a, _b, _c, _ in BOUNDARY:
    CASES.append(case(_f, _a, _b, _c))

# A case is there once.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> what the device gave for the cases of BOUNDARY (2026-12-12, at -O0 and -O3).
RECORDED = {name(case(f, a, b, c)): d for f, a, b, c, d in BOUNDARY}

GATE_FORMS = ["vset.u32.u32.eq %x, %x, %x;", "vset.s32.u32.ge.max %x, %x, %x, %x;"]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]

# The forms with an operand selector, outside the model (the syntax tree has no place for a
# selector): what `ptxas` takes of them, under PTX 9.2 for sm_120.
SELECTOR_FORMS = [
    ("vset.u32.u32.ne %x, %x, %x.h1;", True),             # the example of the section
    ("vset.s32.u32.lt %x, %x.b2, %x;", True),
    ("vset.u32.s32.ge.add %x, %x.b3, %x.h0, %x;", True),
    ("vset.s32.s32.eq %x.b1, %x, %x, %x;", True),         # the data merge
    ("vset.u32.u32.lt.min %x.h0, %x, %x, %x;", False),
    ("vset.u32.u32.lt %x.h0, %x, %x;", False),
    ("vset.u32.u32.lt %x, %x.b4, %x;", False),
]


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
    src, image = os.path.join(TMP, f"vset{opt}.ptx"), os.path.join(TMP, f"vset{opt}.o")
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


def check(opt, record):
    tag = "" if opt == "-O0" else f"{opt}: "
    fail, stops, seen = 0, 0, set()
    for kk, d in observe(opt):
        n, want, dev, out = name(kk), section(kk), device(kk), outside(kk)
        if record:
            print(f"    {tag}{n!r}: {d:#x},   the section gives {want:#x}"
                  + ("   (the model stops)" if out else ""))
        if d != dev:
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, the rule of D42 {dev:#x}"
                  f" (the section {want:#x})")
            fail = 1
        if out and d == want:
            print(f"FAIL  {tag}{n}: the model stops, and the device gives the section's result {d:#x}")
            fail = 1
        if not out and d != want:
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, the section gives {want:#x}, and the model defines it")
            fail = 1
        stops += out
        if n in RECORDED:
            seen.add(n)
            side = f"the section {want:#x}: " + ("the model stops (D42)" if out else "the model defines it")
            if d == RECORDED[n]:
                print(f"ok    {tag}{n}: the device gives {d:#x}; {side}")
            else:
                print(f"FAIL  {tag}{n}: the device gives {d:#x}, recorded was {RECORDED[n]:#x}")
                fail = 1
    for n in sorted(set(RECORDED) - seen):
        print(f"FAIL  {tag}{n}: recorded, and not a case")
        fail = 1
    print(f"ok    {tag}{len(CASES)} cases: the device gives what the rule of D42 says in "
          f"each; it gives the section's result in the {len(CASES) - stops} the model defines, "
          f"and differs in the {stops} where the model stops (D42)")
    return fail


def main():
    record = "--record" in sys.argv
    fail = check("-O0", record) | check("-O3", record)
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
            sp = form.split(" ")[0]
            if takes(form, v, tgt):
                print(f"ok    ptxas, PTX {v}, sm_{tgt}: {sp}: takes it")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {sp}: rejects it, and the section has it from PTX 2.0 on sm_20")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
