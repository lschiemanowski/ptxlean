#!/usr/bin/env python3
"""Integer `abs` on the device (PTX ISA 9.7.1.11).

```
abs.type  d, a;

.type = { .s16, .s32, .s64 };
```

"Take the absolute value of a and store it in d": `d = |a|`, "only for signed integers".
This runs `abs` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the section and not from the model. What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/AbsIntVectors.lean`
(`scripts/probes/abs-vectors.py`), where the model's value is checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

**The smallest number of the type**, `-2^(n-1)`, has no absolute value in the type. The
reading of the section here, which the header of `PTXLean/Instructions/AbsInt.lean`
gives: `abs` is the choice between `a` and `-a`, and where `-a` does not fit the type the
result is its low `n` bits, as for the other ring operations of the group (`add`, `sub`,
`mul`); so `abs` of the smallest number is the smallest number. `spec` computes that. The
probe runs it from a register, from a constant (`-2^(n-1)`, and `2^(n-1)`, whose low bits
are the same), with the destination the source, under a guard, from a register a
floating-point instruction wrote, and with the optimizer on (`-O3`), for each type.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each type, every value of `edges(n)` from a register: 0, 1, 2, the largest and the
  smallest number of the type and their neighbours, -1, -2, patterns of alternating
  bits, and two of mixed bits;
* constants: within the type, at its edges, and ones that are not values of the type
  (`2^(n-1)`, `2^n - 1`, `2^n` and more, `2^63` and `2^64 - 1` with the 16- and 32-bit
  types), of which an integer constant gives its low `n` bits ("converted to the
  appropriate size", 4.5.1), and `WARP_SZ`;
* registers of every integer and bit-size type of the size as the source and as the
  destination (`.u`, `.s`, `.b`): the type of the instruction, and not of the register,
  says that the value is signed;
* a source in a register of the bit-size type that a floating-point instruction wrote
  (`ld.global.f32` and `add.f32` with `.s32`, `ld.global.f64` and `add.f64` with `.s64`,
  `add.rn.f16` with `.s16`; each adds `-0.0` or loads, so the bits are those loaded),
  whose bits are the value: the section gives the bits of a positive number as they are
  and the two's complement of those of a negative one, which a value converted from the
  floating-point number would not give (for `shl.b64` the assembler converts such a
  register, `docs/deviations.md`, D17); among them `-0.0`, whose bits are the smallest
  number of the type;
* a guard that holds and one that does not, and a component of a vector register as
  destination, with a guard and without: under a guard that is false the device leaves
  the value of the first component in the second (`docs/deviations.md`, D1); a component
  of a vector register as the source;
* the destination as the source (`abs.s32 r, r;`), with registers of each integer and
  bit-size type of the size; the example of the section, `abs.s32 r0,a;`.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  abs.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  abs.py --record   print what the device gives beside what the section says
  abs.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "abs"

TYPES = ["s16", "s32", "s64"]
WIDTH = {t: int(t[1:]) for t in TYPES}


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"s{w}", f"u{w}", f"b{w}"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `abs.t dst, a`. `dst` is a register (`reg`), the second component
    of a `.v2` register (`comp`), its first component (`first`), or the register of `a`
    (`same`). `a` is a register, a constant, or a component of a `.v2` register
    (`("creg", v)`). `guard` is None, True (a guard that holds) or False (one that does
    not). `regs` are the types of the registers of `dst` and `a`. `fl` names the
    floating-point instruction that writes `a` (a register of the bit-size type):
    `ld.f32`, `add.f32`, `ld.f64`, `add.f64` or `add.f16`."""
    return {"t": t, "a": a, "dst": dst, "guard": guard, "regs": regs or (t, t), "fl": fl}


def bits(t, o):
    """A source as an instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o
    assert kind in ("reg", "creg", "int", "warp")
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**WIDTH[t] - 1)


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def name(k):
    t = k["t"]
    kind = k["a"][0]
    if kind == "reg":
        a = f"{bits(t, k['a']):#x}" + (f" written by {k['fl']}" if k["fl"] else "")
    elif kind == "creg":
        a = f"{bits(t, k['a']):#x} in a component"
    else:
        a = f"const {text(k['a'])}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the source"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"{OP}.{t} {a}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"] == "same":
        return bits(k["t"], k["a"])
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def spec(k):
    """The result the section gives, as the bits of the destination: `|a|` of `a` read as a
    signed number, and where that is not a number of the type (`a` the smallest number)
    its low `n` bits, which are those of `a`."""
    if k["guard"] is False:
        return before(k)
    w = WIDTH[k["t"]]
    a = bits(k["t"], k["a"])
    x = a - 2**w if a >= 2**(w - 1) else a
    return abs(x) & (2**w - 1)


def edges(w):
    """The values of a type of width `w` the forms are run with, from registers."""
    m = 2**w - 1
    return list(dict.fromkeys(v & m for v in [
        0, 1, 2, 2**(w - 1) - 2, 2**(w - 1) - 1, 2**(w - 1), 2**(w - 1) + 1, 2**w - 1,
        2**w - 2, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0xDEADBEEFCAFEF00D,
        0x0123456789ABCDEF]))


def consts(w):
    """Constants for a type of width `w`: values of the type, and ones whose low `w` bits
    are taken."""
    out = [0, 1, 2, -1, -2, 7, -7, 2**(w - 1) - 1, -2**(w - 1) + 1, -2**(w - 1), 2**(w - 1),
           2**w - 1]
    if w < 64:
        out += [2**w, 2**w + 3, 2**w + 2**(w - 1), -2**w - 1, -2**(w - 1) - 1, 2**63, 2**64 - 1]
    else:
        out += [2**63 + 5, 2**64 - 1]
    return list(dict.fromkeys(out))


CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    low = 2**(w - 1)                       # the smallest number of the type, as bits
    big, neg = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m
    # Every edge, from a register.
    CASES += [case(t, r(x)) for x in edges(w)]
    # Constants.
    CASES += [case(t, c(k)) for k in consts(w)]
    CASES += [case(t, WARP)]
    if w == 16:
        # The example of the header of `AbsInt.lean`: 70000, whose low 16 bits are 4464.
        CASES += [case(t, c(70000)), case(t, c(-70000))]
    # Registers of the other integer and bit-size types of the size.
    for o in same_size(w):
        for d in same_size(w):
            if (d, o) != (t, t):
                CASES += [case(t, r(neg), regs=(d, o)), case(t, r(low), regs=(d, o))]
    # A source that a floating-point instruction wrote, in a register of the bit-size
    # type: its bits are the value. A positive number gives its bits, a negative one the
    # two's complement of its bits, `-0.0` the smallest number.
    fls = {16: ["add.f16"], 32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}[w]
    vals = {16: [0x4200, 0xBC00, 0x3C00, 0x8000, 0xFBFF],
            32: [0x40400000, 0xBF800000, 0x4F000000, 0xCF000000, 0x3C00C200, 0x80000000],
            64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000,
                 0xC3E0000000000000, 0x8000000000000000]}[w]
    for fl in fls:
        CASES += [case(t, r(v), regs=(t, f"b{w}"), fl=fl) for v in vals]
    # Guards, components of a vector register, the destination as the source.
    for x in (big, low):
        CASES += [case(t, r(x), guard=True), case(t, r(x), guard=False),
                  case(t, r(x), dst="comp"), case(t, r(x), dst="first"),
                  case(t, r(x), dst="comp", guard=True), case(t, r(x), dst="comp", guard=False),
                  case(t, r(x), dst="first", guard=True), case(t, r(x), dst="first", guard=False),
                  case(t, ("creg", x)),
                  case(t, r(x), dst="same"), case(t, r(x), dst="same", guard=True),
                  case(t, r(x), dst="same", guard=False)]
    # A component of a `.v2` register of the other integer and the bit-size type: the
    # second and the first as destination, with a guard and without, and as the source.
    for o in same_size(w)[1:]:
        for where in ("comp", "first"):
            CASES += [case(t, r(big), dst=where, regs=(o, t)),
                      case(t, r(big), dst=where, guard=True, regs=(o, t)),
                      case(t, r(big), dst=where, guard=False, regs=(o, t))]
        CASES += [case(t, ("creg", big), regs=(t, o)), case(t, ("creg", low), regs=(t, o))]
    CASES += [case(t, c(-3), guard=True), case(t, c(-3), guard=False),
              case(t, c(-low), guard=True), case(t, c(-low), dst="comp"),
              case(t, r(neg), dst="same", regs=("u" + t[1:], "u" + t[1:])),
              case(t, r(low), dst="same", regs=("b" + t[1:], "b" + t[1:]))]
# The example of the section: `abs.s32 r0,a;`.
CASES += [case("s32", r(0xFFFFFFF6))]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'abs.s16 0xf00d to a component under a false guard': (0x1111, "D1"),
    'abs.s16 0x8000 to a component under a false guard': (0x1111, "D1"),
    'abs.s16 0xf00d to a component under a false guard with registers .u16, .s16': (0x1111, "D1"),
    'abs.s16 0xf00d to a component under a false guard with registers .b16, .s16': (0x1111, "D1"),
    'abs.s32 0xcafef00d to a component under a false guard': (0x11111111, "D1"),
    'abs.s32 0x80000000 to a component under a false guard': (0x11111111, "D1"),
    'abs.s32 0xcafef00d to a component under a false guard with registers .u32, .s32': (0x11111111, "D1"),
    'abs.s32 0xcafef00d to a component under a false guard with registers .b32, .s32': (0x11111111, "D1"),
    'abs.s64 0xdeadbeefcafef00d to a component under a false guard': (0x1111111111111111, "D1"),
    'abs.s64 0x8000000000000000 to a component under a false guard': (0x1111111111111111, "D1"),
    'abs.s64 0xdeadbeefcafef00d to a component under a false guard with registers .u64, .s64': (0x1111111111111111, "D1"),
    'abs.s64 0xdeadbeefcafef00d to a component under a false guard with registers .b64, .s64': (0x1111111111111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")} |
                  {k["regs"][1] for k in cases if k["a"][0] == "creg"})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        """Where the value is in memory: each value is there once."""
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def load(w, reg, v):
        # A load of the bit-size type goes into a register of any type of the size.
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(v)}];")

    def source(k, rt):
        """The operand text of the source, and the lines that load it."""
        o = k["a"]
        w = WIDTH[k["t"]]
        if o[0] in ("int", "warp"):
            return text(o)
        reg = f"%a_{rt}"
        if o[0] == "creg":
            load(w, reg, bits(k["t"], o))
            vec = f"%va_{rt}"
            body.append(f" mov.b{w} {vec}.y, {reg}; mov.b{w} {vec}.x, 0x55;")
            return f"{vec}.y"
        fl = k["fl"]
        if fl == "add.f16":
            # `ld` has no `.f16`: the bits are loaded, and `-0.0` is added to them.
            load(w, reg, o[1])
            body.append(f" mov.b16 %o16, 0x8000; add.rn.f16 {reg}, {reg}, %o16;")
            return reg
        if fl:
            body.append(f" ld.global.{fl[-3:]} {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                zero = "0f80000000" if fl.endswith("f32") else "0d8000000000000000"
                body.append(f" add.{fl[-3:]} {reg}, {reg}, {zero};")
            return reg
        load(w, reg, bits(k["t"], o))
        return reg

    for i, k in enumerate(cases):
        t = k["t"]
        dw = WIDTH[t]
        rd, ra = k["regs"]
        a = source(k, ra)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": a}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %v_{rd}.{other}, {FIRST & (2**dw - 1)};")
        if k["dst"] != "same":
            body.append(f" mov.b{dw} {dst}, {before(k)};")
        body.append(f" {guard}{OP}.{t} {dst}, {a};")
        body.append(f" mov.b{dw} %o{dw}, {dst}; st.global.b{dw} [%buf+OUT+{16 * i}], %o{dw};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %o{dw}, %v_{rd}.{other}; st.global.b{dw} [%buf+OUT+{16 * i + 8}], %o{dw};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, f"{OP}.ptx"), os.path.join(TMP, f"{OP}.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, k in enumerate(cases):
        mask = 2**WIDTH[k["t"]] - 1
        d, other = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((d & mask, other & mask))
    return got


def observe(opt="-O0"):
    """Every case with what the device gives: the destination, and the other component of
    the vector register where the destination is a component."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    return list(zip(CASES, run(CASES, runner, opt)))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail, used, seen_names = 0, set(), set()
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        dw = WIDTH[k["t"]]
        kept = k["dst"] not in ("comp", "first") or other == FIRST & (2**dw - 1)
        if "--record" in sys.argv:
            mark = "" if d == want and kept else "   <-- differs"
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") + mark)
        elif n in DEVIATES:
            used.add(n)
            seen, entry = DEVIATES[n]
            # The destination is what was recorded, and the other component keeps its
            # value: a deviation is the one that was seen, and no more.
            if d == seen and d != want and kept:
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {seen:#x}, the section gives {want:#x}" +
                      ("" if kept else f"; the other component is {other:#x}"))
                fail = 1
        elif d == want and kept:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}"))
            fail = 1
    if "--record" not in sys.argv:
        for n in sorted(set(DEVIATES) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
