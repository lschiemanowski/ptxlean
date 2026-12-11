#!/usr/bin/env python3
"""`dp2a` on the device (PTX ISA 9.7.1.25).

```
dp2a.mode.atype.btype  d, a, b, c;
.atype = .btype = { .u32, .s32 };
.mode = { .lo, .hi };
```

"Two-way 16-bit to 8-bit dot product which is accumulated in 32-bit result." "Operand a
holds two 16-bits inputs in packed form and operand b holds 4 byte inputs in packed form
for dot product. Depending on the .mode specified, either lower half or upper half of
operand b will be used for dot product." "Operand c has type .u32 if both .atype and .btype
are .u32 else operand c has type .s32."

```
d = c;
Va = extractAndSignOrZeroExt_2(a, .atype);
Vb = extractAndSignOrZeroExt_4(b, .btype);
b_select = (.mode == .lo) ? 0 : 2;
for (i = 0; i < 2; ++i) {
    d += Va[i] * Vb[b_select + i];
}
```

This runs `dp2a` on the local GPU and compares every result with the section. The
reference is computed here, from the text of the section and not from the model: the two
16-bit halves of `a` and the four bytes of `b`, each zero-extended for `.u32` and
sign-extended for `.s32`, `b_select` 0 for `.lo` and 2 for `.hi`, and the loop of the block
run as it is written, `d` a 32-bit register that each `+=` leaves modulo 2^32 ("accumulated
in 32-bit result"). The module is assembled by `ptxas -O0`, which is the toolchain the model
is of, and then once more by `ptxas -O3`, which is not (`docs/design.md`, 9.1): a difference
there is an observation, listed in `DEVIATES_O3`, and changes nothing in the model. What the
device gives at `-O0` for the cases in which the instruction is executed and whose form the
model defines is written into `Tests/Instructions/Dp2aVectors.lean`
(`scripts/probes/dp2a-vectors.py`), where the model's value is checked against it.

The grid, for each of the eight forms (`.lo` and `.hi`, each with the four pairs of types):

* **every pair** of twelve values as `a` and `b` (`VALUES`: zeros, ones, the halves 0x8000
  and 0x7fff, the bytes 0x80 and 0x7f in every lane, one half set, lanes of mixed sign, and
  three random ones, `random.Random(2525)`), with `c` one of the values of `ACCS` in turn;
* **the wrap of the sum**: each of the eight values of `ACCS` (0, 1, `0x7fffffff`,
  `0x80000000`, `0xffffffff`, `0xff800000`, `0x007fffff`, `0x7f800000`) as `c` with each
  value of `EXTREMES_A` as `a` (`0xffffffff`, `0x80008000`, `0x7fff7fff`) and of
  `EXTREMES_B` as `b` (`0xffffffff`, `0x80808080`, `0x7f7f7f7f`), which give the largest and
  the smallest dot products: the sum leaves the 32 bits of `d`, up and down, signed and
  unsigned;
* **constants** as `a`, as `b` and as `c`: positive, negative, beyond 32 bits (an integer
  constant "is converted to the appropriate size", 4.5.1: its low 32 bits) and `WARP_SZ`;
  and all three constants at once;
* **registers of every 32-bit integer type** (`.u32`, `.s32`, `.b32`) as `d`, `a`, `b` and
  `c`, each operand in each type with the others of the default type, and all four in each;
* **guards**: one that holds and one that does not;
* **`a`, `b` and `c` in each component** of a `.v2 .s32` and of a `.v4 .u32` register, the
  vector written once component by component with `mov`, the component that is read last,
  and once by one vector load; every component holds a value of its own;
* **the destination in each component** of the same vector registers, without a guard, with
  a guard that holds and with one that does not; the other components are read back after
  the instruction and must keep their values. Under a guard the form is refused
  (`docs/deviations.md`, D1), and what the device does there is recorded;
* the destination the same register as `c`, as `a` and as `b`; one register as `a` and `b`;
  one register as all four operands;
* the examples of the section, `dp2a.lo.u32.u32 d0, a0, b0, c0;` and
  `dp2a.hi.u32.s32 d1, a1, b1, c1;`, with the halves 1 and 2 as `a`.

A register operand is loaded from memory, so that the assembler does not know its value.

After the device, `ptxas` alone is asked whether it takes the eight forms under versions
from PTX 7.0 and targets from `sm_75`: the section has `dp2a` from PTX 5.0 on `sm_61` and
higher.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (RTX 5090, CUDA 13.2) and the entry of `docs/deviations.md`; the
model does not define those forms. Such a case is `ok` as long as the device gives what was
recorded, and fails when a later toolkit changes it.

  dp2a.py            -O0 and -O3: compare with the spec and the recorded deviations; exit status 1 on a difference
  dp2a.py --record   print what the device gives beside what the section says, at -O0 and -O3
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "dp2a"

FORMS = [(m, at, bt) for m in ("lo", "hi") for at in ("u32", "s32") for bt in ("u32", "s32")]
M32 = 2**32 - 1
# The types of the registers an operand of a 32-bit integer type can be (5.2.1).
REGS = ["u32", "s32", "b32"]
# The vector registers of the cases with components, and their lengths.
VECS = [("s32", 2), ("u32", 4)]

RNG = random.Random(2525)
VALUES = [0x00000000, 0xFFFFFFFF, 0x80008000, 0x7FFF7FFF, 0x80808080, 0x7F7F7F7F,
          0x0000FFFF, 0xFFFF0000, 0x807F01FF] + [RNG.getrandbits(32) for _ in range(3)]
ACCS = [0x00000000, 0x00000001, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xFF800000, 0x007FFFFF,
        0x7F800000]
EXTREMES_A = [0xFFFFFFFF, 0x80008000, 0x7FFF7FFF]
EXTREMES_B = [0xFFFFFFFF, 0x80808080, 0x7F7F7F7F]


def ctype(at, bt):
    """"Operand c has type .u32 if both .atype and .btype are .u32 else operand c has type
    .s32." """
    return "u32" if (at, bt) == ("u32", "u32") else "s32"


def lanes(t, w, n, x):
    """`extractAndSignOrZeroExt_n(x, t)`: the `n` lanes of `w` bits of `x`, lane 0 the
    lowest, each zero-extended for `.u32` and sign-extended for `.s32`."""
    out = []
    for i in range(n):
        v = (x >> (w * i)) & ((1 << w) - 1)
        if t == "s32" and v >= 1 << (w - 1):
            v -= 1 << w
        out.append(v)
    return out


def dp2a(m, at, bt, a, b, c):
    """The section's block, as written, with `d` a 32-bit register."""
    d = c & M32
    va, vb = lanes(at, 16, 2, a), lanes(bt, 8, 4, b)
    b_select = 0 if m == "lo" else 2
    for i in range(2):
        d = (d + va[i] * vb[b_select + i]) & M32
    return d


def r(v): return ("reg", v & M32)
def k(v): return ("int", v)          # an integer constant, written in hexadecimal (negative: in decimal)
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(m, at, bt, a, b, c, dst="reg", guard=None, regs=None, vec=None):
    """One instruction: `dp2a.m.at.bt d, a, b, c`.

    `a`, `b`, `c`: a register `("reg", v)`, a constant, or `("comp", vals, i, how)`
    component `i` of a vector register whose components hold `vals`, written by `mov` or
    `ld`. `dst`: a register (`reg`), the register of `c`, `a` or `b` (`c`, `a`, `b`; then
    that operand is a register), `all` (one register as all four operands, `a` the value it
    holds), or `("comp", i)` component `i` of a vector register. `regs`: the types of the
    scalar registers of `d`, `a`, `b` and `c`. `vec`: `(element type, length)` of the
    vector register of a component operand. `guard`: None, True (a guard that holds) or
    False (one that does not). `b` may be `"a"`: the register of `a` again."""
    return {"m": m, "at": at, "bt": bt, "a": a, "b": b, "c": c, "dst": dst, "guard": guard,
            "regs": regs or ("u32", "u32", "u32", "u32"), "vec": vec}


def val(o):
    """The operand as the instruction reads it, by the spec, as 32 bits."""
    kind, v = o[0], o[1]
    if kind == "comp":
        return v[o[2]]
    return v & M32


def ops(kk):
    """The values of `a`, `b` and `c`."""
    a = val(kk["a"])
    b = a if kk["b"] == "a" else val(kk["b"])
    c = a if kk["dst"] == "all" else val(kk["c"])
    if kk["dst"] == "all":
        b = a
    return a, b, c


def text(o):
    kind, v = o[0], o[1]
    if kind == "int":
        return f"{v}" if v < 0 else f"{v:#x}"
    assert kind == "warp"
    return "WARP_SZ"


XYZW = "xyzw"


def opname(o):
    kind = o[0]
    if kind == "reg":
        return f"{o[1]:#x}"
    if kind == "comp":
        return f"{val(o):#x} in .{XYZW[o[2]]} by {o[3]}"
    return f"const {text(o)}"


def name(kk):
    a = opname(kk["a"])
    b = "a" if kk["b"] == "a" else opname(kk["b"])
    c = opname(kk["c"]) if kk["dst"] != "all" else "a"
    dst = kk["dst"]
    if dst == "reg":
        where = ""
    elif dst == "all":
        where = " all one register"
    elif isinstance(dst, tuple):
        where = f" to .{XYZW[dst[1]]}"
    else:
        where = f" to the register of {dst}"
    vec = f" of .v{kk['vec'][1]} .{kk['vec'][0]}" if kk["vec"] else ""
    g = {None: "", True: " under a true guard", False: " under a false guard"}[kk["guard"]]
    types = "" if kk["regs"] == ("u32",) * 4 else " with registers " + ", ".join("." + x for x in kk["regs"])
    return f"{OP}.{kk['m']}.{kk['at']}.{kk['bt']} {a}, {b}, {c}{where}{vec}{g}{types}"


def fill(j):
    """What component `j` of the vector register of the case holds before the instruction."""
    return (0x11111111 * (j + 1) + 0x0F) & M32


BEFORE = 0x0D0C0B0A


def before(kk):
    """What the destination holds before the instruction."""
    dst = kk["dst"]
    a, b, c = ops(kk)
    return {"c": c, "a": a, "b": b, "all": a}.get(dst, BEFORE) if not isinstance(dst, tuple) else BEFORE


def spec(kk):
    """The destination after the instruction, as the section gives it."""
    if kk["guard"] is False:
        return before(kk)
    a, b, c = ops(kk)
    return dp2a(kk["m"], kk["at"], kk["bt"], a, b, c)


def kept(kk):
    """What the other components of the destination's vector register hold after the
    instruction, as the section gives it: what they held before. {component: value}."""
    if not isinstance(kk["dst"], tuple):
        return {}
    n, i = kk["vec"][1], kk["dst"][1]
    return {j: fill(j) for j in range(n) if j != i}


CASES = []
for m, at, bt in FORMS:
    # Every pair of values, `c` in turn.
    n = 0
    for x in VALUES:
        for y in VALUES:
            CASES.append(case(m, at, bt, r(x), r(y), r(ACCS[n % len(ACCS)])))
            n += 1
    # The wrap of the sum.
    for z in ACCS:
        for x in EXTREMES_A:
            for y in EXTREMES_B:
                CASES.append(case(m, at, bt, r(x), r(y), r(z)))
    # Constants.
    consts = [k(0), k(1), k(0x7F), k(0x80), k(0x80FF7F01), k(-1), k(-128), k(-0x7F7F7F80),
              k(2**32 + 0x0201), k(0xDEADBEEFCAFEF00D), WARP]
    for o in consts:
        CASES.append(case(m, at, bt, o, r(0x807F01FF), r(0x12345678)))
        CASES.append(case(m, at, bt, r(0xFF7F8001), o, r(0x12345678)))
        CASES.append(case(m, at, bt, r(0xFF7F8001), r(0x807F01FF), o))
    CASES.append(case(m, at, bt, k(-1), k(0x80808080), k(-5)))
    CASES.append(case(m, at, bt, k(0x7FFF8000), k(-0x7F7F7F80), WARP))
    # Registers of every 32-bit integer type.
    for pos in range(4):
        for rt in REGS:
            regs = ["u32"] * 4
            regs[pos] = rt
            if rt != "u32":
                CASES.append(case(m, at, bt, r(0x80FF017F), r(0xFE7F8002), r(0x7FFFFF00), regs=tuple(regs)))
    for rt in ("s32", "b32"):
        CASES.append(case(m, at, bt, r(0x80FF017F), r(0xFE7F8002), r(0x7FFFFF00), regs=(rt,) * 4))
    # Guards.
    for g in (True, False):
        CASES.append(case(m, at, bt, r(0x80FF017F), r(0xFE7F8002), r(0x7FFFFF00), guard=g))
        CASES.append(case(m, at, bt, k(0x01020304), k(-2), k(7), guard=g))
    # The destination one of the sources; one register as `a` and `b`; one as all four.
    for dst in ("c", "a", "b"):
        for g in (None, True, False):
            CASES.append(case(m, at, bt, r(0x80FF017F), r(0xFE7F8002), r(0x7FFFFF00), dst=dst, guard=g))
    CASES.append(case(m, at, bt, r(0x80FF017F), "a", r(0x7FFFFF00)))
    CASES.append(case(m, at, bt, r(0x80FF017F), "a", None, dst="all"))
    # Vector registers: each source in each component, the destination in each component.
    for et, nn in VECS:
        vals = [(0x8091A2B3 * (j + 1) + 0x7F7F * j) & M32 for j in range(nn)]
        for i in range(nn):
            for how in ("mov", "ld"):
                comp = ("comp", vals, i, how)
                CASES.append(case(m, at, bt, comp, r(0xFE7F8002), r(0x7FFFFF00), vec=(et, nn)))
                CASES.append(case(m, at, bt, r(0x80FF017F), comp, r(0x7FFFFF00), vec=(et, nn)))
                CASES.append(case(m, at, bt, r(0x80FF017F), r(0xFE7F8002), comp, vec=(et, nn)))
            for g in (None, True, False):
                CASES.append(case(m, at, bt, r(0x80FF017F), r(0xFE7F8002), r(0x7FFFFF00),
                                  dst=("comp", i), guard=g, vec=(et, nn)))
# The examples of the section.
CASES.append(case("lo", "u32", "u32", r(0x00020001), r(0x08070605), r(100)))
CASES.append(case("hi", "u32", "s32", r(0x00020001), r(0xF8F9FAFB), r(100)))

# A case is there once: the lists above meet where a value of one is a value of another.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> (what the device gives in the destination, {component: value} of the others,
# the entry of docs/deviations.md), at -O0.
DEVIATES = {}
# D1: under a guard that is false, a component other than the first gets the value of the
# first (0x11111120, what `.x` held), with each of the eight forms, in a `.v2 .s32` and a
# `.v4 .u32` register; the others keep theirs. The first component keeps its value, as the
# spec says, and is refused with the others. Seen 2026-12-11, RTX 5090, CUDA 13.2; the same
# with -O3.
for _m, _at, _bt in FORMS:
    for _et, _n in VECS:
        for _i in range(1, _n):
            DEVIATES[f"dp2a.{_m}.{_at}.{_bt} 0x80ff017f, 0xfe7f8002, 0x7fffff00 to .{XYZW[_i]} of "
                     f".v{_n} .{_et} under a false guard"] = \
                (0x11111120, {j: fill(j) for j in range(_n) if j != _i}, "D1")
# The same, with the optimizer of the assembler on (outside the model).
DEVIATES_O3 = {}

# Versions and targets `ptxas` is asked about: the oldest version of the project, the
# oldest target this `ptxas` takes, and later ones.
GATE_FORMS = [f"dp2a.{m}.{at}.{bt} %x, %x, %x, %x;" for m, at, bt in FORMS]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; " + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


SLOT = 40   # the bytes of the results of a case: the destination, and four components


def kernel(cases):
    """The module for the cases, the 8-byte words of memory its registers are loaded from,
    and where the results begin."""
    vecs = sorted({kk["vec"] for kk in cases if kk["vec"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o, %t;"]
    for rt in REGS:
        lines.append(f" .reg .{rt} %d_{rt}, %a_{rt}, %b_{rt}, %c_{rt};")
    for et, n in vecs:
        lines.append(f" .reg .v{n} .{et} %v{n}_{et}, %s{n}_{et};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def block(words, align):
        while (8 * len(mem)) % align:
            mem.append(0)
        at = 8 * len(mem)
        mem.extend(words)
        return at

    def source(o, which, rt, vec):
        """The operand text of a source, and the lines that load it."""
        if o[0] in ("int", "warp"):
            return text(o)
        if o[0] == "comp":
            vals, i, how = o[1], o[2], o[3]
            et, n = vec
            v = f"%s{n}_{et}"
            if how == "ld":
                words = [vals[j] | (vals[j + 1] << 32) for j in range(0, n, 2)]
                at = block(words, 8 * len(words))
                body.append(f" ld.global.v{n}.b32 {v}, [%buf+{at}];")
            else:
                for j in [j for j in range(n) if j != i] + [i]:
                    body.append(f" ld.global.b32 %t, [%buf+{slot(vals[j])}]; mov.b32 {v}.{XYZW[j]}, %t;")
            return f"{v}.{XYZW[i]}"
        reg = f"%{which}_{rt}"
        body.append(f" ld.global.b32 {reg}, [%buf+{slot(o[1])}];")
        return reg

    for i, kk in enumerate(cases):
        rd, ra, rb, rc = kk["regs"]
        base = f"OUT+{SLOT * i}"
        vec = kk["vec"]
        if isinstance(kk["dst"], tuple):
            et, n = vec
            v = f"%v{n}_{et}"
            for j in range(n):
                w = BEFORE if j == kk["dst"][1] else fill(j)
                body.append(f" ld.global.b32 %t, [%buf+{slot(w)}]; mov.b32 {v}.{XYZW[j]}, %t;")
            dst = f"{v}.{XYZW[kk['dst'][1]]}"
        if kk["dst"] == "all":
            a = source(kk["a"], "a", ra, vec)
            b = c = dst = a
        else:
            a = source(kk["a"], "a", ra, vec)
            b = a if kk["b"] == "a" else source(kk["b"], "b", rb, vec)
            c = source(kk["c"], "c", rc, vec)
            if kk["dst"] in ("c", "a", "b"):
                dst = {"c": c, "a": a, "b": b}[kk["dst"]]
            elif kk["dst"] == "reg":
                dst = f"%d_{rd}"
                body.append(f" ld.global.b32 {dst}, [%buf+{slot(BEFORE)}];")
        guard = {None: "", True: "@%p ", False: "@%q "}[kk["guard"]]
        body.append(f" {guard}{OP}.{kk['m']}.{kk['at']}.{kk['bt']} {dst}, {a}, {b}, {c};")
        body.append(f" mov.b32 %o, {dst}; st.global.b32 [%buf+{base}], %o;")
        if isinstance(kk["dst"], tuple):
            et, n = vec
            for j in range(n):
                body.append(f" mov.b32 %o, %v{n}_{et}.{XYZW[j]}; st.global.b32 [%buf+{base}+{8 + 8 * j}], %o;")
    out = 8 * len(mem)

    def place(l):
        l = l.replace("OUT+", f"{out}+")
        return re.sub(r"\[%buf\+([0-9+]+)\]", lambda mm: f"[%buf+{sum(int(x) for x in mm.group(1).split('+'))}]", l)
    lines += [place(l) for l in body] + [" ret;", "}"]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    """What the device gives for each case: the destination, and the components of its
    vector register."""
    src, image = os.path.join(TMP, f"{OP}{opt}.ptx"), os.path.join(TMP, f"{OP}{opt}.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + SLOT * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, kk in enumerate(cases):
        words = struct.unpack_from("<5Q", data, out + SLOT * i)
        d = words[0] & M32
        comps = {}
        if isinstance(kk["dst"], tuple):
            comps = {j: words[1 + j] & M32 for j in range(kk["vec"][1]) if j != kk["dst"][1]}
        got.append((d, comps))
    return got


def runner():
    path = os.path.join(TMP, "kernelrun")
    if not os.path.exists(path):
        subprocess.run(["gcc", "-O1", "-o", path, os.path.join(HERE, "kernelrun.c"),
                        f"-I{CUDA}/include", "-lcuda"], check=True)
    return path


def observe(opt="-O0"):
    """Every case with what the device gives."""
    return list(zip(CASES, run(CASES, runner(), opt)))


def fmt(comps):
    return "{" + ", ".join(f".{XYZW[j]}: {v:#x}" for j, v in sorted(comps.items())) + "}"


def compare(opt, record):
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
    tag = "" if opt == "-O0" else f"{opt}: "
    fail, used, seen = 0, set(), set()
    for kk, (d, comps) in observe(opt):
        n, want, others = name(kk), spec(kk), kept(kk)
        if n in seen:
            print(f"FAIL  {tag}{n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = d == want and comps == others
        about = "" if comps == others else f"; the other components are {fmt(comps)}, the section keeps {fmt(others)}"
        if record:
            print(f"    {tag}{n!r}: ({d:#x}, {fmt(comps)}),   the section gives {want:#x}{about}" +
                  ("" if good else "   <-- differs"))
        elif n in deviates:
            used.add(n)
            dv, dc, entry = deviates[n]
            if d == dv and comps == dc and not good:
                print(f"ok    {tag}{n}   (the device gives {d:#x}, the section {want:#x}{about}: {entry})")
            else:
                print(f"FAIL  {tag}{n}: the device gives {d:#x} {fmt(comps)}, recorded was {dv:#x} {fmt(dc)}, the section gives {want:#x} {fmt(others)}")
                fail = 1
        elif good:
            print(f"ok    {tag}{n}")
        else:
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, the section gives {want:#x}{about}")
            fail = 1
    if not record:
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {tag}{n}: listed as a deviation, and not a case")
            fail = 1
    print(f"ok    {tag}{len(seen)} cases")
    return fail


def main():
    record = "--record" in sys.argv
    fail = compare("-O0", record) | compare("-O3", record)
    for form in GATE_FORMS:
        for v, tgt in GATE_AT:
            spelling = form.split(" ")[0]
            if takes(form, v, tgt):
                print(f"ok    ptxas, PTX {v}, sm_{tgt}: {spelling}: takes it")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {spelling}: rejects it, and the section has it from PTX 5.0 on sm_61")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
