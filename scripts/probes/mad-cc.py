#!/usr/bin/env python3
"""`mad.cc` on the device (PTX ISA 9.7.2.5).

```
mad{.hi,.lo}.cc.type  d, a, b, c;
.type = { .u32, .s32, .u64, .s64 };
```

"Multiplies two values, extracts either the high or low part of the result, and adds a
third value. Writes the result to the destination register and the carry-out from the
addition into the condition code register."

```
t = a * b;
d = t<63..32> + c;    // for .hi variant
d = t<31..0> + c;     // for .lo variant
```
"carry-out from addition is written to CC.CF"

This runs `mad.cc` on the local GPU and compares every result with the section. The
reference is computed here, from the text of the section and not from the model: the
product of `a` and `b` exact, of two signed numbers for a signed type and of two unsigned
ones for an unsigned type; of it the upper half (`.hi`: the bits `2n-1..n`, with `n` the
width of the type, which the block writes `t<63..32>` for 32 bits) or the lower half
(`.lo`: the bits `n-1..0`); that half and `c`, as unsigned numbers of `n` bits, added; the
destination the low `n` bits of the sum and the carry 1 where the sum does not fit in `n`
bits. So the carry is that of "the addition", of the half and `c`: no carry from the low
half of the product goes into the high half for `.hi`, and none out of the product. After
every case the carry flag is read with `addc.u32 %cy, %zero, %zero`, which gives it as 0 or
1 (9.7.2.2). Every case is run twice, the flag set to 0 before it once and to 1 once, with
an `add.cc.u32` of its own: the flag `mad.cc` writes must not depend on it (`d = t<..> + c`,
with no carry in), and under a guard that does not hold it is what it was. The module is
assembled by `ptxas -O0`, which is the toolchain the model is of, and then once more by
`ptxas -O3`, which is not (`docs/design.md`, 9.1): a difference there is an observation,
listed in `DEVIATES_O3`, and changes nothing in the model. What the device gives at `-O0`
for the cases in which the instruction is executed and whose form the model defines is
written into `Tests/Instructions/MadCcVectors.lean` (`scripts/probes/mad-cc-vectors.py`),
where the model's value and carry are checked against it.

The grid, for each of the eight forms (`.hi` and `.lo`, each with the four types):

* **every pair** of twelve values as `a` and `b` (`VALUES`: 0, 1, 2, `2^(n/2) - 1`,
  `2^(n/2)`, the largest and the smallest signed number and the one above it, all ones and
  all ones but the lowest bit, and two random ones, `random.Random(925)`), each with up to
  four values of `c` (`addends`): 0, all ones, the one that makes the sum `2^n` exactly (the
  half of the product taken from `2^n`, so a carry and a result of 0) and the one that makes
  it `2^n - 1` (all ones, and no carry). Where two coincide the case is there once; where the
  half is 0 the value for `2^n` is 0 again, and no value of `c` reaches the carry. So the half
  of the product is all ones (`.lo` of all ones by 1; `.hi` of -1 by 1 with a signed type)
  and `c` all ones, and each half that is not 0 meets the edge of the carry from both sides;
* **every value as `c`** for three pairs (all ones by all ones, the smallest signed number
  by itself, all ones by 1);
* **constants** as `a`, as `b`, as `c` and as all three: 0, 1, -1, the edges of the signed
  and unsigned numbers of the width, a constant wider than the type (an integer constant
  "is converted to the appropriate size", 4.5.1: its low bits), and `WARP_SZ`;
* **registers of every integer type of the width** (`.u32`, `.s32`, `.b32`; `.u64`,
  `.s64`, `.b64`) as `d`, `a`, `b` and `c`, each operand in each type with the others of
  the default type, and all four in each;
* **guards**: one that holds and one that does not;
* **`a`, `b` and `c` in each component** of two vector registers of the width (`.v2 .s32`
  and `.v4 .u32`; `.v2 .u64` and `.v2 .s64`), the vector written once component by
  component with `mov`, the component that is read last, and once by one vector load;
* **the destination in each component** of the same vector registers, without a guard,
  with a guard that holds and with one that does not; the other components are read back
  after the instruction and must keep their values. Under a guard the form is refused
  (`docs/deviations.md`, D1), and what the device does there is recorded;
* the destination the same register as `a`, as `b` and as `c` (the second example of the
  section, `mad.lo.cc.u32 r,p,q,r;`), under no guard, a true and a false one; one register
  as `a` and `b`; one register as all four operands;
* the two examples of the section as written, with `@p` a guard that holds and one that
  does not.

A register operand is loaded from memory, so that the assembler does not know its value.

After the device, `ptxas` alone is asked whether it takes the eight forms under versions
from PTX 7.0 and targets from `sm_75`: the section has 32-bit `mad.cc` from PTX 3.0 and
64-bit `mad.cc` from PTX 4.3, on `sm_20` and higher.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (RTX 5090, CUDA 13.2) and the entry of `docs/deviations.md`; the
model does not define those forms. Such a case is `ok` as long as the device gives what was
recorded, and fails when a later toolkit changes it.

  mad-cc.py            -O0 and -O3: compare with the spec and the recorded deviations; exit status 1 on a difference
  mad-cc.py --record   print what the device gives beside what the section says, at -O0 and -O3
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["u32", "s32", "u64", "s64"]
MODES = ["hi", "lo"]
FORMS = [(mode, t) for mode in MODES for t in TYPES]


def width(t): return int(t[1:])


def mask(t): return 2 ** width(t) - 1


def signed(t, v):
    """The bits `v` of type `t` as a number: signed for a signed type."""
    w = width(t)
    return v - 2 ** w if t[0] == "s" and v >> (w - 1) else v


# The types of the registers an operand of an integer type of the width can be (5.2.1).
def regtypes(t): return [f"u{width(t)}", f"s{width(t)}", f"b{width(t)}"]


# The vector registers of the cases with components, and their lengths.
def vecs(t): return [("s32", 2), ("u32", 4)] if width(t) == 32 else [("u64", 2), ("s64", 2)]


RNG = random.Random(925)


def values(t):
    w = width(t)
    m = mask(t)
    h = 2 ** (w - 1)
    q = 2 ** (w // 2)
    return [0, 1, 2, q - 1, q, h - 1, h, h + 1, m - 1, m] + [RNG.getrandbits(w) for _ in range(2)]


VALUES = {t: values(t) for t in TYPES}


def half(mode, t, a, b):
    """`t = a * b`, exact, and the half of it the mode keeps, as `n` bits."""
    w = width(t)
    p = (signed(t, a & mask(t)) * signed(t, b & mask(t))) % 2 ** (2 * w)
    return (p >> w) & mask(t) if mode == "hi" else p & mask(t)


def madcc(mode, t, a, b, c):
    """The section: the half of the product plus `c`, in the bits of the type, and the
    carry out of that addition."""
    s = half(mode, t, a, b) + (c & mask(t))
    return s & mask(t), int(s > mask(t))


def addends(mode, t, a, b):
    """The values of `c` for a pair: 0, all ones, and those that make the sum `2^n` and
    `2^n - 1`."""
    m = mask(t)
    p = half(mode, t, a, b)
    return [0, m, (m + 1 - p) & m, m - p]


def r(v): return ("reg", v)
def k(v): return ("int", v)          # an integer constant, written in hexadecimal (negative: in decimal)
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(mode, t, a, b, c, cin, dst="reg", guard=None, regs=None, vec=None):
    """One instruction: `mad.mode.cc.t d, a, b, c`, with the carry flag `cin` before it.

    `a`, `b`, `c`: a register `("reg", v)`, a constant, or `("comp", vals, i, how)`
    component `i` of a vector register whose components hold `vals`, written by `mov` or
    `ld`. `b` may be `"a"`: the register of `a` again. `dst`: a register (`reg`), the
    register of `a`, `b` or `c` (then that operand is a register), `all` (one register as
    all four operands, `a` the value it holds), or `("comp", i)` component `i` of a vector
    register. `regs`: the types of the scalar registers of `d`, `a`, `b` and `c`. `vec`:
    `(element type, length)` of the vector register of a component operand. `guard`: None,
    True (a guard that holds) or False (one that does not)."""
    w = width(t)
    return {"mode": mode, "t": t, "a": a, "b": b, "c": c, "cin": cin, "dst": dst,
            "guard": guard, "regs": regs or (f"u{w}",) * 4, "vec": vec}


def val(t, o):
    """The operand as the instruction reads it, by the spec, in the bits of the type."""
    kind, v = o[0], o[1]
    if kind == "comp":
        return v[o[2]]
    return v & mask(t)


def ops(kk):
    """The values of `a`, `b` and `c`."""
    t = kk["t"]
    a = val(t, kk["a"])
    if kk["dst"] == "all":
        return a, a, a
    b = a if kk["b"] == "a" else val(t, kk["b"])
    return a, b, val(t, kk["c"])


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
    if kk["dst"] == "all":
        b = c = "a"
    else:
        b = "a" if kk["b"] == "a" else opname(t, kk["b"])
        c = opname(t, kk["c"])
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
    types = "" if kk["regs"] == (f"u{w}",) * 4 else " with registers " + ", ".join("." + x for x in kk["regs"])
    return f"mad.{kk['mode']}.cc.{t} {a}, {b}, {c}{where}{vec}{g}{types}, carry {kk['cin']} before"


def fill(t, j):
    """What component `j` of the vector register of the case holds before the instruction."""
    return (0x1111111111111111 * (j + 1) + 0x0F) & mask(t)


BEFORE = 0x0D0C0B0A09080706


def before(kk):
    """What the destination holds before the instruction."""
    dst = kk["dst"]
    a, b, c = ops(kk)
    if isinstance(dst, tuple):
        return BEFORE & mask(kk["t"])
    return {"a": a, "b": b, "c": c, "all": a}.get(dst, BEFORE & mask(kk["t"]))


def spec(kk):
    """The destination and the carry flag after the instruction, as the section gives them."""
    if kk["guard"] is False:
        return before(kk), kk["cin"]
    a, b, c = ops(kk)
    return madcc(kk["mode"], kk["t"], a, b, c)


def kept(kk):
    """What the other components of the destination's vector register hold after the
    instruction, as the section gives it: what they held before. {component: value}."""
    if not isinstance(kk["dst"], tuple):
        return {}
    n, i = kk["vec"][1], kk["dst"][1]
    return {j: fill(kk["t"], j) for j in range(n) if j != i}


CASES = []
for mode, t in FORMS:
    w, m = width(t), mask(t)
    h = 2 ** (w - 1)
    V = VALUES[t]
    # Every pair of values, each with up to four addends.
    for x in V:
        for y in V:
            for z in addends(mode, t, x, y):
                CASES.append(case(mode, t, r(x), r(y), r(z), 0))
    # Every value as `c` for three pairs.
    for x, y in ((m, m), (h, h), (m, 1)):
        for z in V:
            CASES.append(case(mode, t, r(x), r(y), r(z), 0))
    # Constants.
    consts = [k(0), k(1), k(-1), k(h - 1), k(h), k(m), k(-(h - 1)), k(0xDEADBEEFCAFEF00D),
              WARP] + ([k(2 ** w + 5)] if w == 32 else [])
    for o in consts:
        CASES.append(case(mode, t, o, r(m - 3), r(m), 0))
        CASES.append(case(mode, t, r(h + 7), o, r(1), 0))
        CASES.append(case(mode, t, r(m), r(m - 2), o, 0))
    CASES.append(case(mode, t, k(-1), k(1), k(1), 0))
    CASES.append(case(mode, t, k(h), k(h), k(-1), 0))
    CASES.append(case(mode, t, k(h - 1), WARP, k(m), 0))
    # Registers of every integer type of the width.
    rts = regtypes(t)
    for pos in range(4):
        for rt in rts[1:]:
            regs = [rts[0]] * 4
            regs[pos] = rt
            CASES.append(case(mode, t, r(m - 1), r(h + 1), r(m), 0, regs=tuple(regs)))
    for rt in rts[1:]:
        CASES.append(case(mode, t, r(m - 1), r(h + 1), r(m), 0, regs=(rt,) * 4))
    # Guards.
    for g in (True, False):
        CASES.append(case(mode, t, r(m), r(m), r(m), 0, guard=g))
        CASES.append(case(mode, t, r(5), r(7), r(9), 0, guard=g))
        CASES.append(case(mode, t, k(-2), k(h), k(-1), 0, guard=g))
    # The destination one of the sources; one register as `a` and `b`; one as all four.
    for dst in ("a", "b", "c"):
        for g in (None, True, False):
            CASES.append(case(mode, t, r(h + 3), r(m - 1), r(m - 4), 0, dst=dst, guard=g))
    CASES.append(case(mode, t, r(h + 3), "a", r(m), 0))
    CASES.append(case(mode, t, r(m), None, None, 0, dst="all"))
    CASES.append(case(mode, t, r(h - 3), None, None, 0, dst="all"))
    # Vector registers: each source in each component, the destination in each component.
    for et, nn in vecs(t):
        vals = [(0x8091A2B3C4D5E6F7 * (j + 1) + 0x7F7F * j) & m for j in range(nn)]
        for i in range(nn):
            for how in ("mov", "ld"):
                comp = ("comp", vals, i, how)
                CASES.append(case(mode, t, comp, r(m - 0x10), r(m), 0, vec=(et, nn)))
                CASES.append(case(mode, t, r(h + 0x10), comp, r(m - 1), 0, vec=(et, nn)))
                CASES.append(case(mode, t, r(m), r(m - 0x10), comp, 0, vec=(et, nn)))
            for g in (None, True, False):
                CASES.append(case(mode, t, r(m - 1), r(h + 2), r(m), 0, dst=("comp", i), guard=g,
                                  vec=(et, nn)))

# The examples of the section, `@p mad.lo.cc.u32 d,a,b,c;` and `mad.lo.cc.u32 r,p,q,r;`.
for g in (True, False):
    CASES.append(case("lo", "u32", r(0xFFFFFFFF), r(0xFFFFFFFF), r(0xFFFFFFFF), 0, guard=g))
CASES.append(case("lo", "u32", r(0x10000), r(0x10000), r(0xFFFFFFFF), 0, dst="c"))

# Every case is run with the flag 0 and with the flag 1 before it.
CASES = [dict(kk, cin=cin) for kk in CASES for cin in (0, 1)]
# A case is there once: the lists above meet where a value of one is a value of another.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> (what the device gives in the destination, the carry flag, {component: value} of
# the others, the entry of docs/deviations.md), at -O0.
DEVIATES = {}
# The same, with the optimizer of the assembler on (outside the model).
DEVIATES_O3 = {}

# Versions and targets `ptxas` is asked about: the oldest version of the project, the
# oldest target this `ptxas` takes, and later ones.
GATE_FORMS = [f"mad.{mode}.cc.{t} %{'x' if width(t) == 32 else 'y'}, %{'x' if width(t) == 32 else 'y'}, "
              f"%{'x' if width(t) == 32 else 'y'}, %{'x' if width(t) == 32 else 'y'};" for mode, t in FORMS]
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
CHUNK = 1500  # the cases of one module


def kernel(cases):
    """The module for the cases, the 8-byte words of memory its registers are loaded from,
    and where the results begin."""
    allvecs = sorted({kk["vec"] for kk in cases if kk["vec"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %zero, %ones, %cy; .reg .pred %p, %q;",
             " .reg .b32 %o, %t; .reg .b64 %o64, %t64;"]
    for rt in ["u32", "s32", "b32", "u64", "s64", "b64"]:
        lines.append(f" .reg .{rt} %d_{rt}, %a_{rt}, %b_{rt}, %c_{rt};")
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
        rd, ra, rb, rc = kk["regs"]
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
            b = c = dst = a
        else:
            a = source(kk["a"], "a", ra)
            b = a if kk["b"] == "a" else source(kk["b"], "b", rb)
            c = source(kk["c"], "c", rc)
            if kk["dst"] in ("a", "b", "c"):
                dst = {"a": a, "b": b, "c": c}[kk["dst"]]
            elif kk["dst"] == "reg":
                dst = f"%d_{rd}"
                body.append(f" ld.global.{bits} {dst}, [%buf+{slot(BEFORE & mask(t))}];")
        # The flag before: 1 + 0xffffffff has a carry out, 0 + 0 has none.
        body.append(" add.cc.u32 %t, %one, %ones;" if kk["cin"] else " add.cc.u32 %t, %zero, %zero;")
        guard = {None: "", True: "@%p ", False: "@%q "}[kk["guard"]]
        body.append(f" {guard}mad.{kk['mode']}.cc.{t} {dst}, {a}, {b}, {c};")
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
    of the destination's vector register. The cases go into modules of `CHUNK` each."""
    got = []
    for c0 in range(0, len(cases), CHUNK):
        part = cases[c0:c0 + CHUNK]
        src, image = os.path.join(TMP, f"madcc{opt}.ptx"), os.path.join(TMP, f"madcc{opt}.o")
        code, mem, out = kernel(part)
        open(src, "w").write(code)
        subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
        size = out + SLOT * len(part)
        hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
        res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                             capture_output=True, text=True, check=True).stdout
        data = bytes(int(x, 16) for x in res.split())
        for i, kk in enumerate(part):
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
    print(f"ok    {tag}{len(seen)} runs: {len(seen) // 2} cases, each with the flag 0 and 1 before")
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
