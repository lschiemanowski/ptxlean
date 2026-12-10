#!/usr/bin/env python3
"""`brev` on the device (PTX ISA 9.7.1.19).

```
brev.type  d, a;
.type = { .b32, .b64 };
```

"Perform bitwise reversal of input."

```
msb = (.type==.b32) ? 31 : 63;
for (i=0; i<=msb; i++) {
    d[i] = a[msb-i];
}
```

This runs `brev` on the local GPU and compares every result with the section. The
reference is computed here, from the text of the section and not from the model: the loop
of the block, run as it is written, bit by bit, on what the destination held before. The
module is assembled by `ptxas -O0`, which is the toolchain the model is of, and then once
more by `ptxas -O3`, which is not (`docs/design.md`, 9.1): a difference there is an
observation, listed in `DEVIATES_O3`, and changes nothing in the model. What the device
gives at `-O0` for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/BrevVectors.lean`
(`scripts/probes/brev-vectors.py`), where the model's value is checked against it.

The grid, for each of the two types (`w` bits):

* **the values**: all zeros, all ones, each of the `w` single bits, each of the `w - 1`
  pairs of adjacent bits, fourteen patterns that are not palindromes (written in `PATTERNS`;
  each is its own reverse in no type), and 32 random operands (`random.Random(1919)`,
  `getrandbits(w)`, drawn for `.b32` and then for `.b64`). Each value from a `.b{w}`
  register and each as an integer constant, written in hexadecimal;
* **other constants**: negative ones, ones beyond the type for `.b32` (an integer constant
  "is converted to the appropriate size", 4.5.1: its low `w` bits), `WARP_SZ`, and
  floating-point constants of the size of the type (`0f...` with `.b32`; `0d...` and decimal
  ones with `.b64`), whose bits are the operand;
* **registers of every type of the size** as `d` and as `a`, each pair once (`.b32`,
  `.u32`, `.s32`, `.f32`, `.f16x2`; `.b64`, `.u64`, `.s64`, `.f64`);
* `a` in a register that a **floating-point instruction** wrote (`ld.global.f32` and
  `add.f32` into a `.b32` and an `.f32` register, `add.rn.f16x2` into a `.b32` register;
  `ld.global.f64` and `add.f64` into a `.b64` and an `.f64` register): its bits are
  reversed, not those of the number converted to an integer (for `shl.b64` the assembler
  converts such a register, `docs/deviations.md`, D17);
* **guards**: one that holds and one that does not, with `a` a register and a constant, and
  with the destination the same register as `a`;
* **`a` in each component** of a `.v2` and of a `.v4` register with `.b32` (of `.u32`,
  `.b32` and `.f32`), and of a `.v2` register with `.b64` (of `.u64`, `.b64` and `.f64`; a
  `.v4` of 64 bits is not a register, "Vector type too large, exceeds 128 bit limit"). Every
  component holds a value of its own, so that a read of another component shows; the
  vector is written once component by component with `mov`, the component that is read
  last, and once by one vector load (`ld.global.v2`, `ld.global.v4`). The units of `bfe` and
  `bfi` found the device reading a later component wrong (D20, D26);
* **the destination in each component** of the same vector registers, without a guard,
  with a guard that holds and with one that does not; the other components are read back
  after the instruction and must keep their values. Under a guard the form is refused
  (`docs/deviations.md`, D1), and what the device does there is recorded;
* the destination a component and `a` another component of the same vector register;
* the destination the same register as `a`; and the example of the section,
  `brev.b32 d, a;`.

A register operand is loaded from memory, so that the assembler does not know its value.

After the device, `ptxas` alone is asked whether it takes the two forms under versions
from PTX 7.0 and targets from `sm_75`: the section has `brev` from PTX 2.0 on `sm_20` and
higher.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (RTX 5090, CUDA 13.2) and the entry of `docs/deviations.md`; the
model does not define those forms. Such a case is `ok` as long as the device gives what was
recorded, and fails when a later toolkit changes it.

  brev.py            -O0 and -O3: compare with the spec and the recorded deviations; exit status 1 on a difference
  brev.py --record   print what the device gives beside what the section says, at -O0 and -O3
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "brev"

TYPES = ["b32", "b64"]
WIDTH = {"b32": 32, "b64": 64}
# The types of the registers of the size of each type: the first is the default. A
# bit-size type goes with every type of its size (5.2.1), as destination and as source.
REGS = {"b32": ["b32", "u32", "s32", "f32", "f16x2"], "b64": ["b64", "u64", "s64", "f64"]}
# The element types of the vector registers, and their lengths.
VECS = {"b32": (["u32", "b32", "f32"], [2, 4]), "b64": (["u64", "b64", "f64"], [2])}

# Patterns that are not palindromes in either type: the low `w` bits of each are not their
# own reverse (checked below).
PATTERNS = [0x0000000000000001, 0x0000000000000003, 0x0000000000000007, 0x000000000000000F,
            0x0123456789ABCDEF, 0xDEADBEEFCAFEF00D, 0x00000000FFFF0000, 0x0000FFFF000000FF,
            0xF0E1D2C3B4A59687, 0x8000000000000003, 0x7FFFFFFFFFFFFFFC, 0xAAAAAAAAAAAAAAAA,
            0x123456789ABCDEF0, 0x00FF00FF00FF0F0F]


def reverse(w, v):
    """The section's block, as written: `d[i] = a[msb-i]` for `i` from 0 to `msb`, on the
    value `d` held before (every bit is written, so that value does not show)."""
    msb = w - 1
    d = 0x5A5A5A5A5A5A5A5A & (2**w - 1)
    for i in range(msb + 1):
        bit = (v >> (msb - i)) & 1
        d = (d | (1 << i)) if bit else (d & ~(1 << i))
    return d


for _w in (32, 64):
    for _p in PATTERNS:
        assert reverse(_w, _p & (2**_w - 1)) != _p & (2**_w - 1), (_w, hex(_p))


def values(w):
    """The values of the grid for a type of `w` bits: zeros, ones, single bits, adjacent
    pairs, patterns that are not palindromes, random ones."""
    m = 2**w - 1
    out = [0, m]
    out += [1 << i for i in range(w)]
    out += [3 << i for i in range(w - 1)]
    out += [p & m for p in PATTERNS]
    out += RANDOM[w]
    return out


RNG = random.Random(1919)
RANDOM = {32: [RNG.getrandbits(32) for _ in range(32)], 64: [RNG.getrandbits(64) for _ in range(32)]}


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in hexadecimal (negative: in decimal)
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
def f64(bits): return ("f64", bits)  # `0d` and sixteen hex digits
def dec(text): return ("dec", text)  # a decimal floating-point constant
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, dst="reg", guard=None, regs=None, fl=None, vec=None):
    """One instruction: `brev.t d, a`.

    `a`: a register `("reg", v)`, a constant, `("comp", vals, i, how)` component `i` of a
    vector register whose components hold `vals`, written by `mov` or `ld`, or
    `("dcomp", v, i)` component `i` of the destination's vector register, holding `v`.
    `dst`: a register (`reg`), the register of `a` (`same`), or `("comp", i)` component `i`
    of a vector register. `vec`: `(element type, length)` of the vector register of a
    component operand. `regs`: the types of the scalar registers of `d` and `a`. `guard`:
    None, True (a guard that holds) or False (one that does not). `fl`: the floating-point
    instruction that writes `a`."""
    return {"t": t, "a": a, "dst": dst, "guard": guard, "regs": regs or (t, t), "fl": fl,
            "vec": vec}


def bits(t, o):
    """`a` as the instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o[0], o[1]
    w = WIDTH[t]
    if kind in ("reg", "int", "warp", "dcomp"):
        return v & (2**w - 1)
    if kind == "comp":
        return v[o[2]]
    if kind in ("f32", "f64"):
        return v
    assert kind == "dec" and t == "b64"
    return struct.unpack("<Q", struct.pack("<d", float(v)))[0]


def text(o):
    kind, v = o[0], o[1]
    if kind == "int":
        return f"{v}" if v < 0 else f"{v:#x}"
    return {"warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}",
            "f64": lambda: f"0d{v:016X}", "dec": lambda: v}[kind]()


XYZW = "xyzw"


def name(k):
    t = k["t"]
    o = k["a"]
    kind = o[0]
    if kind == "reg":
        a = f"{bits(t, o):#x}" + (f" written by {k['fl']}" if k["fl"] else "")
    elif kind == "comp":
        a = f"{bits(t, o):#x} in .{XYZW[o[2]]} written by {o[3]}"
    elif kind == "dcomp":
        a = f"{bits(t, o):#x} in .{XYZW[o[2]]} of the destination's vector"
    else:
        a = f"const {text(o)}"
    if k["dst"] == "reg":
        where = ""
    elif k["dst"] == "same":
        where = " to the source"
    else:
        where = f" to .{XYZW[k['dst'][1]]}"
    vec = f" of .v{k['vec'][1]} .{k['vec'][0]}" if k["vec"] else ""
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"{OP}.{t} {a}{where}{vec}{g}{types}"


def fill(k, j):
    """What component `j` of the vector register of the case holds before the instruction:
    a value of its own."""
    w = WIDTH[k["t"]]
    return (0x1111111111111111 * (j + 1) + 0x0F) & (2**w - 1)


BEFORE = 0x0D0C0B0A09080706


def before(k):
    """What the destination holds before the instruction."""
    w = WIDTH[k["t"]]
    if k["dst"] == "same":
        return bits(k["t"], k["a"])
    return BEFORE & (2**w - 1)


def spec(k):
    """The destination after the instruction, as the section gives it."""
    if k["guard"] is False:
        return before(k)
    return reverse(WIDTH[k["t"]], bits(k["t"], k["a"]))


def kept(k):
    """What the other components of the destination's vector register hold after the
    instruction, as the section gives it: what they held before. {component: value}."""
    if not isinstance(k["dst"], tuple):
        return {}
    n, i = k["vec"][1], k["dst"][1]
    out = {j: fill(k, j) for j in range(n) if j != i}
    if k["a"][0] == "dcomp":
        out[k["a"][2]] = bits(k["t"], k["a"])
    return out


CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    big = 0xDEADBEEFCAFEF00D & m
    # The grid: each value from a register and as a constant.
    for v in values(w):
        CASES.append(case(t, r(v)))
    for v in values(w):
        CASES.append(case(t, c(v)))
    # Other constants.
    for v in [-1, -2, -2**(w - 1), -3]:
        CASES.append(case(t, c(v)))
    if w == 32:
        for v in [2**32, 2**32 + 3, 0xDEADBEEFCAFEF00D, 2**64 - 1]:
            CASES.append(case(t, c(v)))
        CASES += [case(t, f32(x)) for x in (0x3F800000, 0x80000000, 0xFFC00001)]
    else:
        CASES += [case(t, f64(x)) for x in (0x3FF0000000000000, 0x8000000000000000)]
        CASES += [case(t, dec(x)) for x in ("1.5", "-2.5", "0.1")]
    CASES.append(case(t, WARP))
    # Registers of every type of the size as `d` and as `a`.
    for rd in REGS[t]:
        for ra in REGS[t]:
            if (rd, ra) != (t, t):
                CASES.append(case(t, r(big), regs=(rd, ra)))
    # `a` written by a floating-point instruction.
    if w == 32:
        fls = [("ld.f32", "b32"), ("ld.f32", "f32"), ("add.f32", "b32"), ("add.f32", "f32"),
               ("add.f16x2", "b32")]
        floats = {"ld.f32": [0x3F800000, 0xBFC00000, 0x00000003, 0x7F800000],
                  "add.f32": [0x3F800000, 0xBFC00000, 0x00000003, 0x7F800000],
                  "add.f16x2": [0x3C00C000, 0x00030005]}
    else:
        fls = [("ld.f64", "b64"), ("ld.f64", "f64"), ("add.f64", "b64"), ("add.f64", "f64")]
        floats = {"ld.f64": [0x3FF0000000000000, 0xBFF8000000000000, 0x0000000000000005, 0x7FF0000000000000],
                  "add.f64": [0x3FF0000000000000, 0xBFF8000000000000, 0x0000000000000005, 0x7FF0000000000000]}
    for fl, ra in fls:
        for v in floats[fl]:
            CASES.append(case(t, r(v), regs=(t, ra), fl=fl))
    # Guards.
    for g in (True, False):
        CASES += [case(t, r(big), guard=g), case(t, c(0x1234567 & m), guard=g)]
    # The destination the same register as `a`.
    for g in (None, True, False):
        CASES.append(case(t, r(big), dst="same", guard=g))
    CASES.append(case(t, r(0x1 << (w - 3)), dst="same", regs=(REGS[t][1], REGS[t][1])))
    # Vector registers: `a` in each component, the destination in each component.
    elems, lens = VECS[t]
    for et in elems:
        for n in lens:
            vals = [(0x0123456789ABCDEF * (j + 1) + 0x77 * j) & m for j in range(n)]
            for i in range(n):
                for how in ("mov", "ld"):
                    CASES.append(case(t, ("comp", vals, i, how), vec=(et, n)))
                for g in ((None, True, False) if et == elems[0] else (None,)):
                    CASES.append(case(t, r(big), dst=("comp", i), guard=g, vec=(et, n)))
            # The destination one component and `a` another of the same register.
            CASES.append(case(t, ("dcomp", 0xF0E1D2C3B4A59687 & m, n - 1), dst=("comp", 0), vec=(et, n)))
            CASES.append(case(t, ("dcomp", 0x0000FFFF000000FF & m, 0), dst=("comp", n - 1), vec=(et, n)))
    # A component as `a` under a guard that holds.
    CASES.append(case(t, ("comp", [0x11 & m, 0x0123456789ABCDEF & m], 1, "mov"), guard=True,
                      vec=(elems[0], 2)))
# The example of the section: `brev.b32 d, a;`.
CASES.append(case("b32", r(0x80000001 | 0x00F00000)))

# A case is there once: the lists above meet where a value of one is a value of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives in the destination, {component: value} of the others,
# the entry of docs/deviations.md), at -O0.
DEVIATES = {
    # D1: under a guard that is false, a component other than the first gets the value of
    # the first; the others keep theirs. The first component keeps its value, as the spec
    # says, and is refused with the others. Seen 2026-12-09, RTX 5090, CUDA 13.2; the same
    # with -O3.
    'brev.b32 0xcafef00d to .y of .v2 .u32 under a false guard':
        (0x11111120, {0: 0x11111120}, "D1"),
    'brev.b32 0xcafef00d to .y of .v4 .u32 under a false guard':
        (0x11111120, {0: 0x11111120, 2: 0x33333342, 3: 0x44444453}, "D1"),
    'brev.b32 0xcafef00d to .z of .v4 .u32 under a false guard':
        (0x11111120, {0: 0x11111120, 1: 0x22222231, 3: 0x44444453}, "D1"),
    'brev.b32 0xcafef00d to .w of .v4 .u32 under a false guard':
        (0x11111120, {0: 0x11111120, 1: 0x22222231, 2: 0x33333342}, "D1"),
    'brev.b64 0xdeadbeefcafef00d to .y of .v2 .u64 under a false guard':
        (0x1111111111111120, {0: 0x1111111111111120}, "D1"),
}
# The same, with the optimizer of the assembler on (outside the model).
DEVIATES_O3 = {}

# Versions and targets `ptxas` is asked about: the oldest version of the project, the
# oldest target this `ptxas` takes, and later ones.
GATE_FORMS = ["brev.b32 %x, %x;", "brev.b64 %y, %y;"]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; .reg .b64 %y; "
                         + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


SLOT = 40   # the bytes of the results of a case: the destination, and four components


def kernel(cases):
    """The module for the cases, the 8-byte words of memory its registers are loaded from,
    and where the results begin. The results of a case are five words: the destination,
    and for a destination in a vector register each component of that register."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["vec"] for k in cases if k["vec"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32, %t32; .reg .b64 %o64, %t64;"]
    for rt in regs:
        lines.append(f" .reg .{rt} %d_{rt}, %a_{rt};")
    for et, n in vecs:
        lines.append(f" .reg .v{n} .{et} %v{n}_{et};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        """Where the value is in memory: each value is there once."""
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def block(words, align):
        """Where these words are in memory, one after the other, aligned."""
        while (8 * len(mem)) % align:
            mem.append(0)
        at = 8 * len(mem)
        mem.extend(words)
        return at

    def source(k, rt):
        """The operand text of `a`, and the lines that load it."""
        o, t = k["a"], k["t"]
        w = WIDTH[t]
        if o[0] in ("int", "warp", "f32", "f64", "dec"):
            return text(o)
        if o[0] == "comp":
            vals, i, how = o[1], o[2], o[3]
            et, n = k["vec"]
            vec = f"%v{n}_{et}"
            if how == "ld":
                if w == 32:
                    words = [vals[j] | (vals[j + 1] << 32) for j in range(0, n, 2)]
                else:
                    words = list(vals)
                at = block(words, 8 * len(words))
                body.append(f" ld.global.v{n}.b{w} {vec}, [%buf+{at}];")
            else:
                for j in [j for j in range(n) if j != i] + [i]:
                    body.append(f" ld.global.b{w} %t{w}, [%buf+{slot(vals[j])}]; mov.b{w} {vec}.{XYZW[j]}, %t{w};")
            return f"{vec}.{XYZW[i]}"
        if o[0] == "dcomp":
            return f"%v{k['vec'][1]}_{k['vec'][0]}.{XYZW[o[2]]}"
        reg = f"%a_{rt}"
        fl = k["fl"]
        if fl == "add.f16x2":
            # `ld` has no `.f16x2`: the bits are loaded, and two `-0.0` are added to them.
            body.append(f" ld.global.b32 {reg}, [%buf+{slot(o[1])}];")
            body.append(f" mov.b32 %o32, 0x80008000; add.rn.f16x2 {reg}, {reg}, %o32;")
            return reg
        if fl:
            body.append(f" ld.global.{fl[-3:]} {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                zero = "0f80000000" if fl.endswith("f32") else "0d8000000000000000"
                body.append(f" add.{fl[-3:]} {reg}, {reg}, {zero};")
            return reg
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(bits(t, o))}];")
        return reg

    for i, k in enumerate(cases):
        t = k["t"]
        w = WIDTH[t]
        rd, ra = k["regs"]
        base = f"OUT+{SLOT * i}"
        if isinstance(k["dst"], tuple):
            et, n = k["vec"]
            vec = f"%v{n}_{et}"
            for j in range(n):
                v = BEFORE & (2**w - 1) if j == k["dst"][1] else fill(k, j)
                if k["a"][0] == "dcomp" and j == k["a"][2]:
                    v = bits(t, k["a"])
                body.append(f" ld.global.b{w} %t{w}, [%buf+{slot(v)}]; mov.b{w} {vec}.{XYZW[j]}, %t{w};")
            a = source(k, ra)
            dst = f"{vec}.{XYZW[k['dst'][1]]}"
        else:
            a = source(k, ra)
            if k["dst"] == "same":
                dst = a
            else:
                dst = f"%d_{rd}"
                body.append(f" ld.global.b{w} {dst}, [%buf+{slot(before(k))}];")
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        body.append(f" {guard}{OP}.{t} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+{base}], %o{w};")
        if isinstance(k["dst"], tuple):
            for j in range(k["vec"][1]):
                body.append(f" mov.b{w} %o{w}, {vec}.{XYZW[j]}; st.global.b{w} [%buf+{base}+{8 + 8 * j}], %o{w};")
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
    for i, k in enumerate(cases):
        mask = 2**WIDTH[k["t"]] - 1
        words = struct.unpack_from("<5Q", data, out + SLOT * i)
        d = words[0] & mask
        comps = {}
        if isinstance(k["dst"], tuple):
            comps = {j: words[1 + j] & mask for j in range(k["vec"][1]) if j != k["dst"][1]}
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


def compare(opt, record):
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
    tag = "" if opt == "-O0" else f"{opt}: "
    fail, used, seen = 0, set(), set()
    for k, (d, comps) in observe(opt):
        n, want, others = name(k), spec(k), kept(k)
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
    return fail


def fmt(comps):
    return "{" + ", ".join(f".{XYZW[j]}: {v:#x}" for j, v in sorted(comps.items())) + "}"


def main():
    record = "--record" in sys.argv
    fail = compare("-O0", record) | compare("-O3", record)
    for form in GATE_FORMS:
        for v, tgt in GATE_AT:
            spelling = form.split(" ")[0]
            if takes(form, v, tgt):
                print(f"ok    ptxas, PTX {v}, sm_{tgt}: {spelling}: takes it")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {spelling}: rejects it, and the section has it from PTX 2.0 on sm_20")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
