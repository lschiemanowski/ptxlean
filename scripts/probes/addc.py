#!/usr/bin/env python3
"""`addc` on the device (PTX ISA 9.7.2.2).

```
addc{.cc}.type  d, a, b;
.type = { .u32, .s32, .u64, .s64 };
```

"Performs integer addition with carry-in and optionally writes the carry-out value into the
condition code register." `d = a + b + CC.CF;` "if .cc specified, carry-out written to
CC.CF". "Behavior is the same for unsigned and signed integers."

This runs `addc` and `addc.cc` on the local GPU and compares every result with the
section. The reference is computed here, from the text of the section and not from the
model: the sum of the two sources as numbers of the width of the type and of the carry flag
before the instruction, in the bits of the type; with `.cc` the flag after is the carry out
of that sum, 1 where the sum of the two unsigned numbers and the flag does not fit, and
without `.cc` the flag is what it was (no other instruction "access[es] the condition
code", and `addc` writes it only "if .cc specified"). Before every case the flag is set
with an `add.cc.u32` of its own (9.7.2.1): `1 + 0xffffffff`, which leaves it 1, or
`0 + 0`, which leaves it 0; every case is run with the flag 0 and with the flag 1 before
it. After the case the flag is read with `addc.u32 %cy, %zero, %zero`, which gives it as
0 or 1. Under a guard that does not hold, the destination and the flag are what they were.
The module is assembled by `ptxas -O0`, which is the toolchain the model is of, and then
once more by `ptxas -O3`, which is not (`docs/design.md`, 9.1): a difference there is an
observation, listed in `DEVIATES_O3`, and changes nothing in the model. What the device
gives at `-O0` for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/AddcVectors.lean`
(`scripts/probes/addc-vectors.py`), where the model's value and flag are checked against
it.

The grid, for each of the four types, and each case once with `addc` and once with
`addc.cc`:

* **every pair** of thirteen values as `a` and `b` (`VALUES`: 0, 1, 2, the largest and the
  smallest signed number and their neighbours, all ones and all ones but the lowest bit,
  two patterns, and three random ones, `random.Random(922)`), each with the flag 0 and 1
  before: the sum with a carry out and without, among them those where only the carry in
  makes it leave the type (all ones and 0, with the flag 1) and where it is all ones;
* **constants** as `a`, as `b` and as both: 0, 1, -1, the edges of the signed and unsigned
  numbers of the width, a constant wider than the type (an integer constant "is converted
  to the appropriate size", 4.5.1: its low bits), and `WARP_SZ`;
* **registers of every integer type of the width** (`.u32`, `.s32`, `.b32`; `.u64`,
  `.s64`, `.b64`) as `d`, `a` and `b`, each operand in each type with the others of the
  default type, and all three in each;
* **guards**: one that holds and one that does not;
* **`a` and `b` in each component** of two vector registers of the width (`.v2 .s32` and
  `.v4 .u32`; `.v2 .u64` and `.v2 .s64`), the vector written once component by component
  with `mov`, the component that is read last, and once by one vector load;
* **the destination in each component** of the same vector registers, without a guard,
  with a guard that holds and with one that does not; the other components are read back
  after the instruction and must keep their values. Under a guard the form is refused
  (`docs/deviations.md`, D1), and what the device does there is compared with the section
  here;
* the destination the same register as `a` and as `b`, under no guard, a true and a false
  one; one register as `a` and `b`; one register as all three operands.

A register operand is loaded from memory, so that the assembler does not know its value.

What the flag does across other instructions, a branch and a call, the example of the
section (a chain of `add.cc`, `addc.cc` and `addc`), and what an `addc` reads where no
instruction has written the flag, is `scripts/probes/carry.py`. An `addc` after `sub.cc`,
which the model does not define, is `docs/deviations.md`, D15, and `carry.py` too.

After the device, `ptxas` alone is asked whether it takes the eight forms under versions
from PTX 7.0 and targets from `sm_75`: the section has 32-bit `addc` on every target and
64-bit `addc` from PTX 4.3 on `sm_20`.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (RTX 5090, CUDA 13.2) and the entry of `docs/deviations.md`; the
model does not define those forms. Such a case is `ok` as long as the device gives what was
recorded, and fails when a later toolkit changes it.

  addc.py            -O0 and -O3: compare with the spec and the recorded deviations; exit status 1 on a difference
  addc.py --record   print what the device gives beside what the section says, at -O0 and -O3
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OPS = ["addc", "addc.cc"]

TYPES = ["u32", "s32", "u64", "s64"]


def width(t): return int(t[1:])


def mask(t): return 2 ** width(t) - 1


# The types of the registers an operand of an integer type of the width can be (5.2.1).
def regtypes(t): return [f"u{width(t)}", f"s{width(t)}", f"b{width(t)}"]


# The vector registers of the cases with components, and their lengths.
def vecs(t): return [("s32", 2), ("u32", 4)] if width(t) == 32 else [("u64", 2), ("s64", 2)]


RNG = random.Random(922)


def values(t):
    w = width(t)
    m = mask(t)
    h = 2 ** (w - 1)
    pat = int("12345678" * (w // 32), 16)
    return [0, 1, 2, h - 1, h, h + 1, m - 1, m, pat, pat ^ m] + [RNG.getrandbits(w) for _ in range(3)]


VALUES = {t: values(t) for t in TYPES}


def addc(t, a, b, cin):
    """The section: `d = a + b + CC.CF`, in the bits of the type, and the carry out of it."""
    s = (a & mask(t)) + (b & mask(t)) + cin
    return s & mask(t), int(s > mask(t))


def r(v): return ("reg", v)
def k(v): return ("int", v)          # an integer constant, written in hexadecimal (negative: in decimal)
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, b, cin, dst="reg", guard=None, regs=None, vec=None):
    """One instruction: `addc.t d, a, b` or `addc.cc.t d, a, b` (`op`, filled in below for
    each case), with the carry flag `cin` before it.

    `a`, `b`: a register `("reg", v)`, a constant, or `("comp", vals, i, how)` component
    `i` of a vector register whose components hold `vals`, written by `mov` or `ld`.
    `b` may be `"a"`: the register of `a` again. `dst`: a register (`reg`), the register
    of `a` or `b` (`a`, `b`; then that operand is a register), `all` (one register as all
    three operands, `a` the value it holds), or `("comp", i)` component `i` of a vector
    register. `regs`: the types of the scalar registers of `d`, `a` and `b`. `vec`:
    `(element type, length)` of the vector register of a component operand. `guard`: None,
    True (a guard that holds) or False (one that does not)."""
    w = width(t)
    return {"op": None, "t": t, "a": a, "b": b, "cin": cin, "dst": dst, "guard": guard,
            "regs": regs or (f"u{w}",) * 3, "vec": vec}


def val(t, o):
    """The operand as the instruction reads it, by the spec, in the bits of the type."""
    kind, v = o[0], o[1]
    if kind == "comp":
        return v[o[2]]
    return v & mask(t)


def ops(kk):
    """The values of `a` and `b`."""
    a = val(kk["t"], kk["a"])
    b = a if kk["b"] == "a" or kk["dst"] == "all" else val(kk["t"], kk["b"])
    return a, b


def text(o):
    kind, v = o[0], o[1]
    if kind == "int":
        return f"{v}" if v < 0 else f"{v:#x}"
    assert kind == "warp"
    return "WARP_SZ"


XYZW = "xyzw"


def opname(t, o):
    kind = o[0]
    if kind == "reg":
        return f"{o[1]:#x}"
    if kind == "comp":
        return f"{val(t, o):#x} in .{XYZW[o[2]]} by {o[3]}"
    return f"const {text(o)}"


def name(kk):
    t = kk["t"]
    a = opname(t, kk["a"])
    b = "a" if kk["b"] == "a" or kk["dst"] == "all" else opname(t, kk["b"])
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
    w = width(t)
    types = "" if kk["regs"] == (f"u{w}",) * 3 else " with registers " + ", ".join("." + x for x in kk["regs"])
    return f"{kk['op']}.{t} {a}, {b}{where}{vec}{g}{types}, carry {kk['cin']} before"


def fill(t, j):
    """What component `j` of the vector register of the case holds before the instruction."""
    return (0x1111111111111111 * (j + 1) + 0x0F) & mask(t)


BEFORE = 0x0D0C0B0A09080706


def before(kk):
    """What the destination holds before the instruction."""
    dst = kk["dst"]
    a, b = ops(kk)
    if isinstance(dst, tuple):
        return BEFORE & mask(kk["t"])
    return {"a": a, "b": b, "all": a}.get(dst, BEFORE & mask(kk["t"]))


def spec(kk):
    """The destination and the carry flag after the instruction, as the section gives them:
    without `.cc` the flag is kept."""
    if kk["guard"] is False:
        return before(kk), kk["cin"]
    a, b = ops(kk)
    d, cout = addc(kk["t"], a, b, kk["cin"])
    return d, cout if kk["op"] == "addc.cc" else kk["cin"]


def kept(kk):
    """What the other components of the destination's vector register hold after the
    instruction, as the section gives it: what they held before. {component: value}."""
    if not isinstance(kk["dst"], tuple):
        return {}
    n, i = kk["vec"][1], kk["dst"][1]
    return {j: fill(kk["t"], j) for j in range(n) if j != i}


CASES = []
for t in TYPES:
    w, m = width(t), mask(t)
    h = 2 ** (w - 1)
    V = VALUES[t]
    # Every pair of values, with the flag 0 and 1 before.
    for x in V:
        for y in V:
            for cin in (0, 1):
                CASES.append(case(t, r(x), r(y), cin))
    # Constants.
    consts = [k(0), k(1), k(-1), k(h - 1), k(h), k(m), k(-(h - 1)), k(0xDEADBEEFCAFEF00D),
              WARP] + ([k(2 ** w + 5)] if w == 32 else [])
    n = 0
    for o in consts:
        CASES.append(case(t, o, r(m - 3), n % 2))
        CASES.append(case(t, r(h + 7), o, (n + 1) % 2))
        n += 1
    CASES.append(case(t, k(-1), k(1), 0))
    CASES.append(case(t, k(h), k(h), 1))
    CASES.append(case(t, k(h - 1), WARP, 1))
    # Registers of every integer type of the width.
    rts = regtypes(t)
    for pos in range(3):
        for rt in rts[1:]:
            regs = [rts[0]] * 3
            regs[pos] = rt
            CASES.append(case(t, r(m - 1), r(h + 1), pos % 2, regs=tuple(regs)))
    for rt in rts[1:]:
        CASES.append(case(t, r(m - 1), r(h + 1), 1, regs=(rt,) * 3))
    # Guards.
    for g in (True, False):
        for cin in (0, 1):
            CASES.append(case(t, r(m), r(1), cin, guard=g))
            CASES.append(case(t, r(5), r(7), cin, guard=g))
            CASES.append(case(t, k(-2), k(h), cin, guard=g))
    # The destination one of the sources; one register as `a` and `b`; one as all three.
    for dst in ("a", "b"):
        for g in (None, True, False):
            CASES.append(case(t, r(h + 3), r(m - 1), 1, dst=dst, guard=g))
    CASES.append(case(t, r(h + 3), "a", 0))
    CASES.append(case(t, r(h + 3), None, 0, dst="all"))
    CASES.append(case(t, r(h - 3), None, 1, dst="all"))
    # Vector registers: each source in each component, the destination in each component.
    for et, nn in vecs(t):
        vals = [(0x8091A2B3C4D5E6F7 * (j + 1) + 0x7F7F * j) & m for j in range(nn)]
        for i in range(nn):
            for how in ("mov", "ld"):
                comp = ("comp", vals, i, how)
                CASES.append(case(t, comp, r(m - 0x10), i % 2, vec=(et, nn)))
                CASES.append(case(t, r(h + 0x10), comp, (i + 1) % 2, vec=(et, nn)))
            for g in (None, True, False):
                for cin in (0, 1):
                    CASES.append(case(t, r(m - 1), r(h + 2), cin, dst=("comp", i), guard=g,
                                      vec=(et, nn)))

# Every case is run with the flag 0 and with the flag 1 before it, with `addc` and with
# `addc.cc`.
CASES = [dict(kk, cin=cin, op=op) for kk in CASES for op in OPS for cin in (0, 1)]
# A case is there once: the lists above meet where a value of one is a value of another.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> (what the device gives in the destination, the carry flag, {component: value} of
# the others, the entry of docs/deviations.md), at -O0.
DEVIATES = {}
# D1: `addc` without `.cc` under a guard that is false, a component other than the first as
# destination gets the value of the first (what `.x` held, `fill(t, 0)`), with each of the
# four types, in each vector register of the case (`.y` of the `.v2` ones, `.y`, `.z` and
# `.w` of `.v4 .u32`), with the flag 0 and 1 before; the flag and the other components keep
# their values. The first component keeps its value, as the spec says, and is refused with
# the others. `addc.cc` does what the spec says in the same cases. Seen 2026-12-11, RTX
# 5090, CUDA 13.2; the same with -O3.
for _kk in CASES:
    if (_kk["op"] == "addc" and _kk["guard"] is False and isinstance(_kk["dst"], tuple)
            and _kk["dst"][1] > 0):
        DEVIATES[name(_kk)] = (fill(_kk["t"], 0), _kk["cin"], kept(_kk), "D1")
# The same, with the optimizer of the assembler on (outside the model).
DEVIATES_O3 = {}

# Versions and targets `ptxas` is asked about: the oldest version of the project, the
# oldest target this `ptxas` takes, and later ones.
GATE_FORMS = [f"{op}.{t} %{'x' if width(t) == 32 else 'y'}, %{'x' if width(t) == 32 else 'y'}, "
              f"%{'x' if width(t) == 32 else 'y'};" for op in OPS for t in TYPES]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; .reg .b64 %y; " + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


SLOT = 48   # the bytes of the results of a case: the destination, the flag, four components


def kernel(cases):
    """The module for the cases, the 8-byte words of memory its registers are loaded from,
    and where the results begin."""
    allvecs = sorted({kk["vec"] for kk in cases if kk["vec"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %zero, %ones, %cy; .reg .pred %p, %q;",
             " .reg .b32 %o, %t; .reg .b64 %o64, %t64;"]
    for rt in ["u32", "s32", "b32", "u64", "s64", "b64"]:
        lines.append(f" .reg .{rt} %d_{rt}, %a_{rt}, %b_{rt};")
    for et, n in allvecs:
        lines.append(f" .reg .v{n} .{et} %v{n}_{et}, %s{n}_{et};")
    mem = [1, 0, 0xFFFFFFFF]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " ld.global.u32 %zero, [%buf+8];", " ld.global.u32 %ones, [%buf+16];",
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

    for i, kk in enumerate(cases):
        t = kk["t"]
        w = width(t)
        bits = f"b{w}"
        tmp = "%t" if w == 32 else "%t64"
        rd, ra, rb = kk["regs"]
        base = f"OUT+{SLOT * i}"
        vec = kk["vec"]

        def source(o, which, rt):
            """The operand text of a source, and the lines that load it."""
            if o[0] in ("int", "warp"):
                return text(o)
            if o[0] == "comp":
                vals, ci, how = o[1], o[2], o[3]
                et, n = vec
                v = f"%s{n}_{et}"
                if how == "ld":
                    words = ([vals[j] | (vals[j + 1] << 32) for j in range(0, n, 2)] if w == 32
                             else list(vals))
                    at = block(words, 8 * len(words))
                    body.append(f" ld.global.v{n}.{bits} {v}, [%buf+{at}];")
                else:
                    for j in [j for j in range(n) if j != ci] + [ci]:
                        body.append(f" ld.global.{bits} {tmp}, [%buf+{slot(vals[j])}]; mov.{bits} {v}.{XYZW[j]}, {tmp};")
                return f"{v}.{XYZW[ci]}"
            reg = f"%{which}_{rt}"
            body.append(f" ld.global.{bits} {reg}, [%buf+{slot(o[1])}];")
            return reg

        if isinstance(kk["dst"], tuple):
            et, n = vec
            v = f"%v{n}_{et}"
            for j in range(n):
                x = BEFORE & mask(t) if j == kk["dst"][1] else fill(t, j)
                body.append(f" ld.global.{bits} {tmp}, [%buf+{slot(x)}]; mov.{bits} {v}.{XYZW[j]}, {tmp};")
            dst = f"{v}.{XYZW[kk['dst'][1]]}"
        if kk["dst"] == "all":
            a = source(kk["a"], "a", ra)
            b = dst = a
        else:
            a = source(kk["a"], "a", ra)
            b = a if kk["b"] == "a" else source(kk["b"], "b", rb)
            if kk["dst"] in ("a", "b"):
                dst = {"a": a, "b": b}[kk["dst"]]
            elif kk["dst"] == "reg":
                dst = f"%d_{rd}"
                body.append(f" ld.global.{bits} {dst}, [%buf+{slot(BEFORE & mask(t))}];")
        # The flag before: 1 + 0xffffffff has a carry out, 0 + 0 has none.
        body.append(" add.cc.u32 %t, %one, %ones;" if kk["cin"] else " add.cc.u32 %t, %zero, %zero;")
        guard = {None: "", True: "@%p ", False: "@%q "}[kk["guard"]]
        body.append(f" {guard}{kk['op']}.{t} {dst}, {a}, {b};")
        body.append(" addc.u32 %cy, %zero, %zero;")
        o = "%o" if w == 32 else "%o64"
        body.append(f" mov.{bits} {o}, {dst}; st.global.{bits} [%buf+{base}], {o};")
        body.append(f" st.global.u32 [%buf+{base}+8], %cy;")
        if isinstance(kk["dst"], tuple):
            et, n = vec
            for j in range(n):
                body.append(f" mov.{bits} {o}, %v{n}_{et}.{XYZW[j]}; st.global.{bits} [%buf+{base}+{16 + 8 * j}], {o};")
    out = 8 * len(mem)

    def place(l):
        l = l.replace("OUT+", f"{out}+")
        return re.sub(r"\[%buf\+([0-9+]+)\]", lambda mm: f"[%buf+{sum(int(x) for x in mm.group(1).split('+'))}]", l)
    lines += [place(l) for l in body] + [" ret;", "}"]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    """What the device gives for each case: the destination, the flag, and the components
    of the destination's vector register."""
    src, image = os.path.join(TMP, f"addc{opt}.ptx"), os.path.join(TMP, f"addc{opt}.o")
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
        words = struct.unpack_from("<6Q", data, out + SLOT * i)
        m = mask(kk["t"])
        d, cy = words[0] & m, words[1] & 0xFFFFFFFF
        comps = {}
        if isinstance(kk["dst"], tuple):
            comps = {j: words[2 + j] & m for j in range(kk["vec"][1]) if j != kk["dst"][1]}
        got.append((d, cy, comps))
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
    for kk, (d, cy, comps) in observe(opt):
        n, (want, wcy), others = name(kk), spec(kk), kept(kk)
        if n in seen:
            print(f"FAIL  {tag}{n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = d == want and cy == wcy and comps == others
        about = "" if comps == others else f"; the other components are {fmt(comps)}, the section keeps {fmt(others)}"
        if record:
            print(f"    {tag}{n!r}: ({d:#x}, {cy}, {fmt(comps)}),   the section gives {want:#x}, carry {wcy}{about}" +
                  ("" if good else "   <-- differs"))
        elif n in deviates:
            used.add(n)
            dv, dcy, dc, entry = deviates[n]
            if d == dv and cy == dcy and comps == dc and not good:
                print(f"ok    {tag}{n}   (the device gives {d:#x}, carry {cy}, the section {want:#x}, carry {wcy}{about}: {entry})")
            else:
                print(f"FAIL  {tag}{n}: the device gives {d:#x}, carry {cy} {fmt(comps)}, recorded was {dv:#x}, carry {dcy} {fmt(dc)}, the section gives {want:#x}, carry {wcy} {fmt(others)}")
                fail = 1
        elif good:
            print(f"ok    {tag}{n}")
        else:
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, carry {cy}, the section gives {want:#x}, carry {wcy}{about}")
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
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {spelling}: rejects it, and the section has it")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
