#!/usr/bin/env python3
"""`subc` on the device (PTX ISA 9.7.2.4).

```
subc{.cc}.type  d, a, b;
.type = { .u32, .s32, .u64, .s64 };
```

"Performs integer subtraction with borrow-in and optionally writes the borrow-out value into
the condition code register." `d = a - (b + CC.CF);` "if .cc specified, borrow-out written
to CC.CF". "Behavior is the same for unsigned and signed integers."

This runs `subc` and `subc.cc` on the local GPU and compares every result with the section.
The reference is computed here, from the text of the section and not from the model:
`b` and the flag before taken away from `a`, as numbers of the width of the type, in the bits
of the type; with `.cc` the flag after is the borrow out of it, 1 where `b` and the flag
together are more than `a` as unsigned numbers, and without `.cc` the flag is what it was
(no other instruction "access[es] the condition code", and `subc` writes it only "if .cc
specified"). Before every case the flag is set with a `sub.cc.u32` of its own (9.7.2.3):
`0 - 1`, which borrows, or `1 - 0`, which does not; every case is run with a borrow and with
none before it. After the case the flag is read with `subc.u32 %cy, %zero, %zero`, which
gives `0 - (0 + CC.CF)`: 0 for no borrow and `0xffffffff` for a borrow; the probe takes the
borrow from it, and any other value is a difference. Under a guard that does not hold, the
destination and the flag are what they were.

**The flag after, read by `addc`.** After the `subc` that reads it, every case reads the
flag once more with `addc.u32 %cx, %zero, %zero` (9.7.2.2), and checks what
`docs/deviations.md`, D15, records: the device keeps the flag of a subtraction the other way
round, so `addc` adds 1 where there was no borrow and 0 where there was one. The model gives
that read no meaning; the probe only shows that D15 holds in every case here, after `subc.cc`
(which wrote the flag) and after `subc` (which left that of the `sub.cc` before it), and a
case where it does not fails.

**Each kind of writer** (`WRITERS`). The flag is one bit, which `sub.cc`, `subc.cc`,
`add.cc`, `addc.cc` and `mad.cc` write (9.7.2). After each of `sub.cc.u32`, `sub.cc.u64`,
`subc.cc.u32`, `add.cc.u32`, `add.cc.u64`, `addc.cc.u32`, `mad.lo.cc.u32` and
`mad.hi.cc.u64`, once with the flag left 1 and once 0, `subc.u32`, `subc.cc.u32`,
`subc.s64` and `subc.cc.u64` run with three pairs of sources (0 and 0, 7 and 5, 5 and 7),
and the flag after is read by `subc` and by `addc` as above. After a subtraction the device
must give what the section gives (and `addc` what D15 records). After an addition it must
give what D15 records: the flag of an addition is read by `subc` as a borrow where it is 0,
so `subc` takes away `1 - carry`, which is not what the section gives; the model does not
define those reads (`unsupported`), and a case where the device gives anything else fails.

The module is assembled by `ptxas -O0`, which is the toolchain the model is of, and then once
more by `ptxas -O3`, which is not (`docs/design.md`, 9.1): a difference there is an
observation, listed in `DEVIATES_O3`, and changes nothing in the model. What the device
gives at `-O0` for the cases of the grid in which the instruction is executed and whose form
the model defines is written into `Tests/Instructions/SubcVectors.lean`
(`scripts/probes/subc-vectors.py`), where the model's value and flag are checked against it.

The grid, for each of the four types, and each case once with `subc` and once with
`subc.cc`:

* **every pair** of thirteen values as `a` and `b` (`VALUES`: 0, 1, 2, the largest and the
  smallest signed number and their neighbours, all ones and all ones but the lowest bit,
  two patterns, and three random ones, `random.Random(924)`), each with a borrow and with
  none before: the difference with a borrow out and without, among them those where only
  the borrow in makes it borrow (`a` equal to `b`, with a borrow before) and where `b` is
  all ones;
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
  here: `subc` without `.cc` under a guard that does not hold leaves the value of the first
  component in a later one, which `DEVIATES` records;
* the destination the same register as `a` and as `b`, under no guard, a true and a false
  one; one register as `a` and `b` (the difference 0 less the borrow); one register as all
  three operands.

A register operand is loaded from memory, so that the assembler does not know its value.

What the flag of a subtraction does across other instructions, a branch and the example of
the section is `scripts/probes/borrow.py`; a flag that no instruction has written, and one
after a call, `scripts/probes/carry.py`.

After the device, `ptxas` alone is asked whether it takes the eight forms under versions
from PTX 7.0 and targets from `sm_75`: the section has 32-bit `subc` on every target and
64-bit `subc` from PTX 4.3 on `sm_20`.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (RTX 5090, CUDA 13.2) and the entry of `docs/deviations.md`; the
model does not define those forms. Such a case is `ok` as long as the device gives what was
recorded, and fails when a later toolkit changes it.

  subc.py            -O0 and -O3: compare with the spec and the recorded deviations; exit status 1 on a difference
  subc.py --record   print what the device gives beside what the section says, at -O0 and -O3
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OPS = ["subc", "subc.cc"]

TYPES = ["u32", "s32", "u64", "s64"]


def width(t): return int(t[1:])


def mask(t): return 2 ** width(t) - 1


# The types of the registers an operand of an integer type of the width can be (5.2.1).
def regtypes(t): return [f"u{width(t)}", f"s{width(t)}", f"b{width(t)}"]


# The vector registers of the cases with components, and their lengths.
def vecs(t): return [("s32", 2), ("u32", 4)] if width(t) == 32 else [("u64", 2), ("s64", 2)]


RNG = random.Random(924)


def values(t):
    w = width(t)
    m = mask(t)
    h = 2 ** (w - 1)
    pat = int("12345678" * (w // 32), 16)
    return [0, 1, 2, h - 1, h, h + 1, m - 1, m, pat, pat ^ m] + [RNG.getrandbits(w) for _ in range(3)]


VALUES = {t: values(t) for t in TYPES}


def subc(t, a, b, bin):
    """The section: `d = a - (b + CC.CF)`, in the bits of the type, and the borrow out of it:
    1 where `b + CC.CF` is more than `a`, as unsigned numbers."""
    a, b = a & mask(t), b & mask(t)
    return (a - (b + bin)) & mask(t), int(b + bin > a)


def r(v): return ("reg", v)
def k(v): return ("int", v)          # an integer constant, written in hexadecimal (negative: in decimal)
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, b, cin, dst="reg", guard=None, regs=None, vec=None):
    """One instruction: `subc.t d, a, b` or `subc.cc.t d, a, b` (`op`, filled in below for
    each case), with the borrow `cin` in the flag before it.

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
    return f"{kk['op']}.{t} {a}, {b}{where}{vec}{g}{types}, borrow {kk['cin']} before"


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
    """The destination and the borrow in the flag after the instruction, as the section gives
    them: without `.cc` the flag is kept."""
    if kk["guard"] is False:
        return before(kk), kk["cin"]
    a, b = ops(kk)
    d, bout = subc(kk["t"], a, b, kk["cin"])
    return d, bout if kk["op"] == "subc.cc" else kk["cin"]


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

# Every case is run with the flag 0 and with the flag 1 before it, with `subc` and with
# `subc.cc`.
CASES = [dict(kk, cin=cin, op=op) for kk in CASES for op in OPS for cin in (0, 1)]
# A case is there once: the lists above meet where a value of one is a value of another.
CASES = list({name(kk): kk for kk in reversed(CASES)}.values())[::-1]

# name -> (what the device gives in the destination, the borrow, {component: value} of the
# others, the entry of docs/deviations.md), at -O0.
DEVIATES = {}
# The same, with the optimizer of the assembler on (outside the model).
DEVIATES_O3 = {}

# D1: `subc` without `.cc` under a guard that is false, a component other than the first as
# destination gets the value of the first (what `.x` held, `fill(t, 0)`), with each of the
# four types, in each vector register of the case (`.y` of the `.v2` ones, `.y`, `.z` and
# `.w` of `.v4 .u32`), with a borrow and none before; the flag and the other components keep
# their values. The first component keeps its value, as the spec says, and is refused with
# the others. `subc.cc` does what the spec says in the same cases. Seen 2026-12-12, RTX
# 5090, CUDA 13.2; the same with -O3.
for _kk in CASES:
    if (_kk["op"] == "subc" and _kk["guard"] is False and isinstance(_kk["dst"], tuple)
            and _kk["dst"][1] > 0):
        DEVIATES[name(_kk)] = (fill(_kk["t"], 0), _kk["cin"], kept(_kk), "D1")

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


SLOT = 56   # the bytes of the results of a case: the destination, the flag by subc, four
            # components, the flag by addc


def kernel(cases):
    """The module for the cases, the 8-byte words of memory its registers are loaded from,
    and where the results begin."""
    allvecs = sorted({kk["vec"] for kk in cases if kk["vec"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %zero, %ones, %cy, %cx; .reg .pred %p, %q;",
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
        # The flag before: 0 - 1 borrows, 1 - 0 does not.
        body.append(" sub.cc.u32 %t, %zero, %one;" if kk["cin"] else " sub.cc.u32 %t, %one, %zero;")
        guard = {None: "", True: "@%p ", False: "@%q "}[kk["guard"]]
        body.append(f" {guard}{kk['op']}.{t} {dst}, {a}, {b};")
        # The flag: `0 - (0 + CC.CF)`; and then as `addc` reads it (D15), `subc` having left it.
        body.append(" subc.u32 %cy, %zero, %zero;")
        body.append(" addc.u32 %cx, %zero, %zero;")
        o = "%o" if w == 32 else "%o64"
        body.append(f" mov.{bits} {o}, {dst}; st.global.{bits} [%buf+{base}], {o};")
        body.append(f" st.global.u32 [%buf+{base}+8], %cy;")
        body.append(f" st.global.u32 [%buf+{base}+48], %cx;")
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
    """What the device gives for each case: the destination, the borrow, the components of
    the destination's vector register, and what `addc` read of the flag. The borrow is taken
    from what `subc` of 0 and 0 gave: 0 is 0 and `0xffffffff` is 1; any other value is kept
    as it is, and differs from the section."""
    src, image = os.path.join(TMP, f"subc{opt}.ptx"), os.path.join(TMP, f"subc{opt}.o")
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
        words = struct.unpack_from("<7Q", data, out + SLOT * i)
        m = mask(kk["t"])
        raw = words[1] & 0xFFFFFFFF
        d, cy = words[0] & m, {0: 0, 0xFFFFFFFF: 1}.get(raw, raw)
        comps = {}
        if isinstance(kk["dst"], tuple):
            comps = {j: words[2 + j] & m for j in range(kk["vec"][1]) if j != kk["dst"][1]}
        got.append((d, cy, comps, words[6] & 0xFFFFFFFF))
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
    fail, used, seen, d15 = 0, set(), set(), 0
    for kk, (d, cy, comps, cx) in observe(opt):
        n, (want, wcy), others = name(kk), spec(kk), kept(kk)
        if n in seen:
            print(f"FAIL  {tag}{n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = d == want and cy == wcy and comps == others
        about = "" if comps == others else f"; the other components are {fmt(comps)}, the section keeps {fmt(others)}"
        # D15: `addc` reads the flag of a subtraction the other way round.
        if cx != 1 - wcy:
            print(f"FAIL  {tag}{n}: addc reads {cx:#x} after it, where D15 has {1 - wcy} for the borrow {wcy}")
            fail = 1
        else:
            d15 += 1
        if record:
            print(f"    {tag}{n!r}: ({d:#x}, {cy}, {fmt(comps)}),   the section gives {want:#x}, borrow {wcy}{about}" +
                  ("" if good else "   <-- differs"))
        elif n in deviates:
            used.add(n)
            dv, dcy, dc, entry = deviates[n]
            if d == dv and cy == dcy and comps == dc and not good:
                print(f"ok    {tag}{n}   (the device gives {d:#x}, borrow {cy}, the section {want:#x}, borrow {wcy}{about}: {entry})")
            else:
                print(f"FAIL  {tag}{n}: the device gives {d:#x}, borrow {cy} {fmt(comps)}, recorded was {dv:#x}, borrow {dcy} {fmt(dc)}, the section gives {want:#x}, borrow {wcy} {fmt(others)}")
                fail = 1
        elif good:
            print(f"ok    {tag}{n}")
        else:
            print(f"FAIL  {tag}{n}: the device gives {d:#x}, borrow {cy}, the section gives {want:#x}, borrow {wcy}{about}")
            fail = 1
    if not record:
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {tag}{n}: listed as a deviation, and not a case")
            fail = 1
    print(f"ok    {tag}{len(seen)} runs: {len(seen) // 4} cases, each with subc and subc.cc and with the flag 0 and 1 before")
    print(f"ok    {tag}D15: in {d15} of {len(seen)} runs addc read the flag as 1 less the borrow")
    return fail



# ---------------------------------------------------------------------------------------
# Each kind of writer of the flag.
#
# The flag is one bit that `add.cc`, `addc.cc`, `sub.cc`, `subc.cc` and `mad.cc` write
# (9.7.2). Here `subc` and `subc.cc` read it after each of them, written once as 1 and once
# as 0, and the flag after is read by `subc.u32 r, 0, 0` and by `addc.u32 r, 0, 0`. A
# writer is a few lines: the last one writes the flag, the ones before it (where there are
# any) set the flag to the other value first, so that the writer is seen to change it.
# `madc` is not in the set yet and is not a writer here.

# name -> (the kind of flag the section's instruction writes, {flag: the lines that write it})
WRITERS = [
    ("sub.cc.u32", "borrow", {1: " sub.cc.u32 %t, %zero, %one;", 0: " sub.cc.u32 %t, %one, %zero;"}),
    ("sub.cc.u64", "borrow", {1: " sub.cc.u64 %t64, %z64, %one64;", 0: " sub.cc.u64 %t64, %one64, %z64;"}),
    ("subc.cc.u32", "borrow", {1: " sub.cc.u32 %t, %one, %zero; subc.cc.u32 %t, %zero, %one;",
                               0: " sub.cc.u32 %t, %zero, %one; subc.cc.u32 %t, %ones, %zero;"}),
    ("add.cc.u32", "carry", {1: " add.cc.u32 %t, %ones, %one;", 0: " add.cc.u32 %t, %one, %one;"}),
    ("add.cc.u64", "carry", {1: " add.cc.u64 %t64, %ones64, %one64;", 0: " add.cc.u64 %t64, %one64, %one64;"}),
    ("addc.cc.u32", "carry", {1: " add.cc.u32 %t, %one, %one; addc.cc.u32 %t, %ones, %one;",
                              0: " add.cc.u32 %t, %ones, %one; addc.cc.u32 %t, %one, %one;"}),
    ("mad.lo.cc.u32", "carry", {1: " mad.lo.cc.u32 %t, %ones, %one, %one;", 0: " mad.lo.cc.u32 %t, %one, %one, %one;"}),
    ("mad.hi.cc.u64", "carry", {1: " mad.hi.cc.u64 %t64, %ones64, %ones64, %ones64;",
                                0: " mad.hi.cc.u64 %t64, %one64, %one64, %one64;"}),
]
# The readers: the form and the two sources.
READERS = [(op, t, a, b) for op, t in [("subc", "u32"), ("subc.cc", "u32"), ("subc", "s64"), ("subc.cc", "u64")]
           for a, b in [(0, 0), (7, 5), (5, 7)]]
WCASES = [(wn, kind, f, op, t, a, b) for wn, kind, _ in WRITERS for f in (1, 0) for op, t, a, b in READERS]


def wname(c):
    wn, kind, f, op, t, a, b = c
    return f"{op}.{t} {a:#x}, {b:#x} after {wn} that left {'a ' + kind if f else 'no ' + kind}"


def wspec(c):
    """What the section gives: `d = a - (b + CC.CF)` with the flag as the writer left it, one
    bit for every writer (9.7.2); the flag after it is the borrow out with `.cc`, and what it
    was without. The flag after, as a borrow, is what `subc.u32 r, 0, 0` reads of it, and as
    a carry what `addc.u32 r, 0, 0` reads."""
    wn, kind, f, op, t, a, b = c
    d, bout = subc(t, a, b, f)
    after = bout if op == "subc.cc" else f
    return d, after, after


def wd15(c):
    """What `docs/deviations.md`, D15, records: the flag of an addition is read by `subc` as a
    borrow where it is 0, and the other way round, and the flag of a subtraction by `addc` as
    a carry where there was no borrow. So `subc` after an addition takes away `1 - carry`;
    `subc.cc` writes the flag of a subtraction; `subc` without `.cc` leaves the flag of the
    addition, which the next `subc` reads as `1 - carry` again, and `addc` as the carry. As
    the section gives it where the writer is a subtraction, but for `addc` reading the flag
    after: `1 - borrow`."""
    wn, kind, f, op, t, a, b = c
    bin = f if kind == "borrow" else 1 - f
    d, bout = subc(t, a, b, bin)
    after = bout if op == "subc.cc" else bin
    return d, after, 1 - after


WSLOT = 24  # the destination, the flag by subc, the flag by addc


def wkernel():
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf, %z64, %one64, %ones64, %t64, %d64, %a64, %b64;",
             " .reg .u32 %one, %zero, %ones, %cy, %cx, %t, %d, %a, %b;",
             " ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
             " ld.global.u32 %zero, [%buf+8];", " ld.global.u32 %ones, [%buf+16];",
             " cvt.u64.u32 %z64, %zero;", " cvt.u64.u32 %one64, %one;",
             " mov.b64 %ones64, {%ones, %ones};"]
    mem = [1, 0, 0xFFFFFFFF]

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)
    body = []
    writes = {wn: ls for wn, _, ls in WRITERS}
    for i, c in enumerate(WCASES):
        wn, kind, f, op, t, a, b = c
        w = width(t)
        sfx = "" if w == 32 else "64"
        body.append(f" ld.global.b{w} %a{sfx}, [%buf+{slot(a & mask(t))}];")
        body.append(f" ld.global.b{w} %b{sfx}, [%buf+{slot(b & mask(t))}];")
        body.append(writes[wn][f])
        body.append(f" {op}.{t} %d{sfx}, %a{sfx}, %b{sfx};")
        body.append(" subc.u32 %cy, %zero, %zero;")
        body.append(" addc.u32 %cx, %zero, %zero;")
        base = f"OUT+{WSLOT * i}"
        body.append(f" st.global.b{w} [%buf+{base}], %d{sfx};")
        body.append(f" st.global.u32 [%buf+{base}+8], %cy;")
        body.append(f" st.global.u32 [%buf+{base}+16], %cx;")
    out = 8 * len(mem)

    def place(l):
        l = l.replace("OUT+", f"{out}+")
        return re.sub(r"\[%buf\+([0-9+]+)\]", lambda mm: f"[%buf+{sum(int(x) for x in mm.group(1).split('+'))}]", l)
    lines += [place(l) for l in body] + [" ret;", "}"]
    return "\n".join(lines) + "\n", mem, out


def wrun(opt):
    src, image = os.path.join(TMP, f"writers{opt}.ptx"), os.path.join(TMP, f"writers{opt}.o")
    code, mem, out = wkernel()
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + WSLOT * len(WCASES)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner(), image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, c in enumerate(WCASES):
        d, cy, cx = struct.unpack_from("<3Q", data, out + WSLOT * i)
        raw = cy & 0xFFFFFFFF
        got.append((d & mask(c[4]), {0: 0, 0xFFFFFFFF: 1}.get(raw, raw), cx & 0xFFFFFFFF))
    return got


def wcompare(opt, record):
    """Each writer: where it is a subtraction, the device must give what the section gives
    (and `addc` after it what D15 records); where it is an addition, what D15 records, which
    is not what the section gives (the model does not define those)."""
    tag = "" if opt == "-O0" else f"{opt}: "
    fail, spec_ok, d15_ok = 0, 0, 0
    for c, got in zip(WCASES, wrun(opt)):
        n, want, dev = wname(c), wspec(c), wd15(c)
        g = f"{got[0]:#x}, flag after read by subc {got[1]}, by addc {got[2]}"
        if record:
            print(f"    {tag}{n}: {g}; the section gives {want[0]:#x}, {want[1]}, {want[2]}; D15 {dev[0]:#x}, {dev[1]}, {dev[2]}")
            continue
        if got != dev:
            print(f"FAIL  {tag}{n}: the device gives {g}; D15 has {dev[0]:#x}, {dev[1]}, {dev[2]}; the section gives {want[0]:#x}, {want[1]}, {want[2]}")
            fail = 1
        elif c[1] == "borrow":
            spec_ok += 1
            print(f"ok    {tag}{n}: {g}" + ("" if got[:2] == want[:2] else "   <-- subc differs from the section") +
                  "   (addc after it: D15)")
            if got[:2] != want[:2]:
                fail = 1
        else:
            d15_ok += 1
            print(f"ok    {tag}{n}: {g}   (the section gives {want[0]:#x}, {want[1]}, {want[2]}: D15)")
    if not record:
        print(f"ok    {tag}writers: {spec_ok} runs after a subtraction as the section gives them, "
              f"{d15_ok} after an addition as D15 records")
    return fail


def main():
    record = "--record" in sys.argv
    fail = compare("-O0", record) | compare("-O3", record)
    fail |= wcompare("-O0", record) | wcompare("-O3", record)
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
