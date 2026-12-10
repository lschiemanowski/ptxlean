#!/usr/bin/env python3
"""`bfind` on the device (PTX ISA 9.7.1.17).

```
bfind.type           d, a;
bfind.shiftamt.type  d, a;
.type = { .u32, .u64, .s32, .s64 };
```

"Find the bit position of the most significant non-sign bit in a and place the result in
d. Operand a has the instruction type, and destination d has type .u32. For unsigned
integers, bfind returns the bit position of the most significant 1. For signed integers,
bfind returns the bit position of the most significant 0 for negative inputs and the most
significant 1 for non-negative inputs. If .shiftamt is specified, bfind returns the shift
amount needed to left-shift the found bit into the most-significant bit position. bfind
returns 0xffffffff if no non-sign bit is found." This runs `bfind` on the local GPU, the
module assembled by `ptxas -O0`, which is the toolchain the model is of, and compares every
result with what the section says. The reference is computed here, from the text of the
section and not from the model: the semantics block, as it is written (`block`). What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/BfindVectors.lean`
(`scripts/probes/bfind-vectors.py`), where the model's value is checked against it; so
the device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

**The grid.** For each of the eight forms (the four types, with `.shiftamt` and without),
the values of `values(w)` for the width `w` of the type: zero, every single bit (`2^p`, `p`
from 0 to `w - 1`), every single bit complemented (`~2^p`), the edges (`1`, all ones, the
most negative number `2^(w-1)`, the largest positive one `2^(w-1) - 1`, and with 64 bits
`2^40 + 5`, whose highest bit is above bit 31, and `2^32` and `2^32 - 1`), the top two bits
in each of the four combinations with the bits below them clear and with them
`0x...5a5a`, and 16 random values (a fixed seed); each from a register of the type and as a
constant written in hexadecimal. That is 87 values of 32 bits and 153 of 64 bits (the
distinct ones of `values(w)`; `main` prints the counts of cases it ran). Beside the grid,
for each form: negative decimal constants, and with 32 bits constants that are not values
of the type, of which the low `w` bits are taken (4.5.1); `a` in registers of the other integer and bit-size types of the size; the
destination in a `.s32` and a `.b32` register; `a` in each component of a `.v2` register
and, with the 32-bit types, of a `.v4` one (a `.v4` register of 64-bit components is not
PTX: "Vector type too large, exceeds 128 bit limit"), with the other components holding
other values; the destination in each component of a `.v2` and a `.v4 .u32` register,
without a guard, with the other components checked to keep their values; a guard that
holds and one that does not, with a register as destination, and with the first and the
second component of a `.v2` register (D1); with the 32-bit types the destination as the
source; and the two examples of the section.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

After the device, `ptxas` alone is asked whether it takes the eight forms under versions
and targets from PTX 7.0, where the range of the project starts, and `sm_75` on
(`GATE_AT`): the section says "introduced in PTX ISA version 2.0" and "requires sm_20 or
higher", which every version and target in that range has.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (RTX 5090, CUDA 13.2) and the entry of `docs/deviations.md`; the
model does not define those forms. Such a case is `ok` as long as the device gives what was
recorded, and fails when a later toolkit changes it, so that the form can then be defined.

  bfind.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  bfind.py --record   print what the device gives beside what the section says
  bfind.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "bfind"

TYPES = ["u32", "s32", "u64", "s64"]
WIDTH = {"u32": 32, "s32": 32, "u64": 64, "s64": 64}
# The destination: "destination d has type .u32", whatever the type. `ptxas` takes a
# register of `.u32`, `.s32` and `.b32`, and no other (`scripts/probes/instructions.sh`).
DSTS = ["u32", "s32", "b32"]
COMPS = "xyzw"
# A result has this many bytes: the destination, and the three other components of a
# vector register where the destination is a component.
SLOT = 32


def r(v): return ("reg", v)
def c(v): return ("int", v)            # an integer constant, written in hexadecimal
def cd(v): return ("dec", v)           # an integer constant, written in decimal (may be negative)
def ck(v, comp, n): return ("creg", v, comp, n)   # component `comp` of a `.vn` register


def case(t, s, a, dst=("reg",), guard=None, regs=None):
    """One instruction: `bfind{.shiftamt}.t dst, a`. `s` says whether `.shiftamt` is there.
    `dst` is a register (`("reg",)`), the component `comp` of a `.vn` register
    (`("comp", comp, n)`), or the register of `a` (`("same",)`). `a` is a register, a
    constant or a component of a vector register of the type of `regs[1]`. `guard` is
    None, True (a guard that holds) or False (one that does not). `regs` are the types of
    the registers of `dst` and `a`."""
    return {"t": t, "s": s, "a": a, "dst": dst, "guard": guard, "regs": regs or ("u32", t)}


def bits(t, o):
    """The source as an instruction of type `t` reads it, as bits: an integer constant is
    "converted to the appropriate size" (4.5.1), its low `w` bits."""
    assert o[0] in ("reg", "creg", "int", "dec")
    return o[1] & (2**WIDTH[t] - 1)


def text(o):
    kind, v = o[0], o[1]
    return f"{v:#x}" if kind == "int" else str(v)


def form(k):
    return f"{OP}{'.shiftamt' if k['s'] else ''}.{k['t']}"


def name(k):
    t, o = k["t"], k["a"]
    if o[0] == "reg":
        a = f"{bits(t, o):#x}"
    elif o[0] == "creg":
        a = f"{bits(t, o):#x} in component .{o[2]} of a .v{o[3]}"
    else:
        a = f"const {text(o)}"
    dst = k["dst"]
    where = {"reg": "", "same": " to the source"}.get(dst[0]) if dst[0] != "comp" else \
        f" to component .{dst[1]} of a .v{dst[2]}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == ("u32", t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"{form(k)} {a}{where}{g}{types}"


# What a destination holds before the instruction, and the other components of a vector
# register: each its own value.
BEFORE = 0x0D0C0B0A
OTHERS = {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444}


def before(k):
    if k["dst"][0] == "same":
        return bits(k["t"], k["a"]) & 0xFFFFFFFF
    return BEFORE


def block(t, s, a):
    """The semantics block of the section, as it is written:

    msb = (.type==.u32 || .type==.s32) ? 31 : 63;
    // negate negative signed inputs
    if ( (.type==.s32 || .type==.s64) && (a & (1<<msb)) ) {
        a = ~a;
    }
    .u32  d = 0xffffffff;
    for (.s32 i=msb; i>=0; i--) {
        if (a & (1<<i))  { d = i; break; }
    }
    if (.shiftamt && d != 0xffffffff)  { d = msb - d; }
    """
    w = WIDTH[t]
    msb = 31 if t in ("u32", "s32") else 63
    if t in ("s32", "s64") and a & (1 << msb):
        a = ~a & (2**w - 1)
    d = 0xFFFFFFFF
    for i in range(msb, -1, -1):
        if a & (1 << i):
            d = i
            break
    if s and d != 0xFFFFFFFF:
        d = (msb - d) & 0xFFFFFFFF
    return d


def spec(k):
    """The result the section gives, as the bits of the destination."""
    if k["guard"] is False:
        return before(k)
    return block(k["t"], k["s"], bits(k["t"], k["a"]))


def values(w):
    """The grid of the source for a type of width `w`."""
    m = 2**w - 1
    out = [0]
    out += [2**p for p in range(w)]
    out += [m ^ 2**p for p in range(w)]
    out += [1, m, 2**(w - 1), 2**(w - 1) - 1]
    if w == 64:
        out += [2**40 + 5, 2**32, 2**32 - 1]
    low = 0x5A5A5A5A5A5A5A5A & (2**(w - 2) - 1)
    for top in range(4):
        out += [top << (w - 2), (top << (w - 2)) | low]
    rng = random.Random(1717 + w)
    out += [rng.getrandbits(w) for _ in range(16)]
    return list(dict.fromkeys(out))


def decimals(w):
    """Integer constants written in decimal, negative ones among them, and with 32 bits ones
    that are not values of the type. A constant of more than 64 bits, which `ptxas` takes
    too, is left out: what a literal beyond the 64 bits of an integer constant (4.5.1) is,
    is the core's business and not this instruction's."""
    out = [-1, -2, -5, -2**(w - 1), -2**(w - 1) + 1]
    if w == 32:
        out += [2**32, 2**32 + 6, 2**63 + 2**31, -2**32 - 1, -2**31 - 1]
    return out


CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    mid = (2**(w // 2) + 5) & m
    neg = (m ^ 0x1234) & m
    for s in (False, True):
        # The grid, from a register of the type and as a constant.
        for v in values(w):
            CASES += [case(t, s, r(v)), case(t, s, c(v))]
        for v in decimals(w):
            CASES.append(case(t, s, cd(v)))
        # Registers of the other integer and bit-size types of the size as `a`, and of
        # the other two types `ptxas` takes as the destination.
        for o in (f"u{w}", f"s{w}", f"b{w}"):
            for v in (mid, neg, 0):
                if o != t:
                    CASES.append(case(t, s, r(v), regs=("u32", o)))
        for d in DSTS[1:]:
            for v in (mid, neg, 0):
                CASES.append(case(t, s, r(v), regs=(d, t)))
        # `a` in each component of a `.v2` register, and of a `.v4` with 32 bits.
        for n in ((2, 4) if w == 32 else (2,)):
            for comp in COMPS[:n]:
                for v in (mid, neg, 0, 2**(w - 1)):
                    CASES.append(case(t, s, ck(v, comp, n)))
        # The destination in each component of a `.v2` and a `.v4 .u32` register.
        for n in (2, 4):
            for comp in COMPS[:n]:
                for v in (mid, neg):
                    CASES.append(case(t, s, r(v), dst=("comp", comp, n)))
        for d in DSTS[1:]:
            CASES.append(case(t, s, r(neg), dst=("comp", "y", 2), regs=(d, t)))
        # Guards: a register as destination, and the components of a `.v2` register (D1).
        for v in (mid, 0):
            for g in (True, False):
                CASES += [case(t, s, r(v), guard=g),
                          case(t, s, r(v), dst=("comp", "x", 2), guard=g),
                          case(t, s, r(v), dst=("comp", "y", 2), guard=g)]
        CASES += [case(t, s, cd(-3), guard=True), case(t, s, cd(-3), guard=False)]
        # The destination as the source, with the 32-bit types.
        if w == 32:
            for d in DSTS:
                for v in (mid, neg, 0, 1):
                    CASES.append(case(t, s, r(v), dst=("same",), regs=(d, d)))
                for g in (True, False):
                    CASES.append(case(t, s, r(mid), dst=("same",), guard=g, regs=(d, d)))
# The examples of the section: `bfind.u32 d, a;`, `bfind.shiftamt.s64 cnt, X;`.
CASES += [case("u32", False, r(0x00F00000)), case("s64", True, r(0xFFFFFFF00000000F))]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'bfind.u32 0x10005 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.u32 0x0 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.shiftamt.u32 0x10005 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.shiftamt.u32 0x0 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.s32 0x10005 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.s32 0x0 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.shiftamt.s32 0x10005 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.shiftamt.s32 0x0 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.u64 0x100000005 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.u64 0x0 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.shiftamt.u64 0x100000005 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.shiftamt.u64 0x0 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.s64 0x100000005 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.s64 0x0 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.shiftamt.s64 0x100000005 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
    'bfind.shiftamt.s64 0x0 to component .y of a .v2 under a false guard': (0x11111111, "D1"),
}
# What differs with the optimizer of the assembler on only, outside the model.
DEVIATES_O3 = {}

# Versions and targets at which `ptxas` is asked the eight forms: the section says
# "introduced in PTX ISA version 2.0", "requires sm_20 or higher", so it takes them at each.
GATE_FORMS = [f"bfind{s}.{t} %r, {'%x' if WIDTH[t] == 32 else '%d'};"
              for s in ("", ".shiftamt") for t in TYPES]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121")]


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .u32 %x; .reg .u32 %r; .reg .u64 %d; "
                         + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin."""
    dregs = sorted({k["regs"][0] for k in cases if k["dst"][0] == "reg"})
    aregs = sorted({k["regs"][1] for k in cases if k["a"][0] in ("reg", "creg")})
    vecs = sorted({(k["regs"][0], k["dst"][2]) for k in cases if k["dst"][0] == "comp"})
    avecs = sorted({(k["regs"][1], k["a"][3]) for k in cases if k["a"][0] == "creg"})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32;"]
    for t in dregs:
        lines.append(f" .reg .{t} %d_{t};")
    for t in aregs:
        lines.append(f" .reg .{t} %a_{t};")
    for t, n in vecs:
        lines.append(f" .reg .v{n} .{t} %v{n}_{t};")
    for t, n in avecs:
        lines.append(f" .reg .v{n} .{t} %va{n}_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(k):
        t, o = k["t"], k["a"]
        w = WIDTH[t]
        rt = k["regs"][1]
        if o[0] in ("int", "dec"):
            return text(o)
        reg = f"%a_{rt}"
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(bits(t, o))}];")
        if o[0] == "creg":
            comp, n = o[2], o[3]
            vec = f"%va{n}_{rt}"
            for other in COMPS[:n]:
                if other != comp:
                    fill = OTHERS[other] | (OTHERS[other] << 32 if w == 64 else 0)
                    body.append(f" mov.b{w} {vec}.{other}, {fill:#x};")
            body.append(f" mov.b{w} {vec}.{comp}, {reg};")
            return f"{vec}.{comp}"
        return reg

    for i, k in enumerate(cases):
        rd = k["regs"][0]
        a = source(k)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        dk = k["dst"]
        if dk[0] == "comp":
            comp, n = dk[1], dk[2]
            vec = f"%v{n}_{rd}"
            others = [x for x in COMPS[:n] if x != comp]
            for x in others:
                body.append(f" mov.b32 {vec}.{x}, {OTHERS[x]:#x};")
            dst = f"{vec}.{comp}"
        else:
            others = []
            dst = a if dk[0] == "same" else f"%d_{rd}"
        if dk[0] != "same":
            body.append(f" mov.b32 {dst}, {before(k):#x};")
        body.append(f" {guard}{form(k)} {dst}, {a};")
        body.append(f" mov.b32 %o32, {dst}; st.global.b32 [%buf+OUT+{SLOT * i}], %o32;")
        for j, x in enumerate(others):
            body.append(f" mov.b32 %o32, {vec}.{x}; st.global.b32 [%buf+OUT+{SLOT * i + 8 * (j + 1)}], %o32;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination, and the other components."""
    src, image = os.path.join(TMP, f"{OP}.ptx"), os.path.join(TMP, f"{OP}.o")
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
        words = struct.unpack_from("<QQQQ", data, out + SLOT * i)
        got.append(tuple(x & 0xFFFFFFFF for x in words))
    return got


def observe(opt="-O0"):
    """Every case with what the device gives: the destination, and the other components of
    the vector register where the destination is a component."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    return list(zip(CASES, run(CASES, runner, opt)))


def kept(k, got):
    """Whether the other components of the vector register kept their values."""
    dk = k["dst"]
    if dk[0] != "comp":
        return True
    others = [x for x in COMPS[:dk[2]] if x != dk[1]]
    return all(got[j + 1] == OTHERS[x] for j, x in enumerate(others))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    deviates = dict(DEVIATES)
    if opt != "-O0":
        deviates.update(DEVIATES_O3)
    fail, used, seen_names, counted = 0, set(), set(), {}
    for k, got in observe(opt):
        d = got[0]
        n, want = name(k), spec(k)
        counted[form(k)] = counted.get(form(k), 0) + 1
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        ok_others = kept(k, got)
        if "--record" in sys.argv:
            mark = "" if d == want and ok_others else "   <-- differs"
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if ok_others else f"; the other components are {[hex(x) for x in got[1:]]}") + mark)
        elif n in deviates:
            used.add(n)
            seen, entry = deviates[n]
            if d == seen and d != want and ok_others:
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {seen:#x}, the section gives {want:#x}" +
                      ("" if ok_others else f"; the other components are {[hex(x) for x in got[1:]]}"))
                fail = 1
        elif d == want and ok_others:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {want:#x}" +
                  ("" if ok_others else f"; the other components are {[hex(x) for x in got[1:]]}"))
            fail = 1
    if "--record" not in sys.argv:
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
    for f in GATE_FORMS:
        for v, tgt in GATE_AT:
            spelling = f.split(" ")[0]
            if takes(f, v, tgt):
                print(f"ok    ptxas, PTX {v}, sm_{tgt}: {spelling}: takes it")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {spelling}: rejects it, and the section says otherwise")
                fail = 1
    # The counts of what was run: `ok` where everything above was, and `FAIL` otherwise.
    print(("FAIL  " if fail else "ok    ") + f"{len(CASES)} cases on the device ({opt}): " +
          ", ".join(f"{f} {c}" for f, c in counted.items()) +
          f"; the grid has {len(values(32))} values of 32 bits and {len(values(64))} of 64 bits;" +
          f" {len(GATE_FORMS) * len(GATE_AT)} questions to ptxas")
    return fail


if __name__ == "__main__":
    sys.exit(main())
