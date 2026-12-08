#!/usr/bin/env python3
"""Integer `mul` on the device (PTX ISA 9.7.1.3).

```
mul.mode.type  d, a, b;     .mode = { .hi, .lo, .wide }
                            .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
```

"Compute the product of two values": `t = a * b`, `n` the bit width of the type, and
`d = t` for `.wide`, `d = t<2n-1..n>` for `.hi`, `d = t<n-1..0>` for `.lo`. "If .hi or .lo
is specified, then d is the same size as a and b [...]. If .wide is specified, then d is
twice as wide as a and b to receive the full result of the multiplication. The .wide
suffix is supported only for 16- and 32-bit integer types." This runs `mul` on the local
GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is of, and
compares every result with what the section says. The reference is computed here, from
the text of the spec and not from the model: the product of the two values read as
signed numbers for a signed type and as unsigned ones for an unsigned type, and its bits.
What the device gives for the cases in which the instruction is executed and whose form
the model defines is written into `Tests/Instructions/MulIntVectors.lean`
(`scripts/probes/mul-vectors.py`), where the model's value is checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each of the sixteen forms (three modes by six types, less `.wide` with the 64-bit
  types), every pair of the values of `edges(n)`, from registers: 0, 1, 2, 3, the largest
  and the smallest number of the type signed and unsigned and their neighbours, the edges
  of half the width (2^(n/2) - 1, 2^(n/2), 2^(n/2) + 1), patterns of alternating bits, and
  two of mixed bits; among them a negative times a negative, the smallest signed number
  times itself and times -1, and products whose high half is not zero;
* constants as either source and as both: within the type, at its edges, and ones that are
  not values of the type (negative ones for an unsigned type, ones of `2^n` or more, the
  largest unsigned number for a signed type), of which an integer constant gives its low
  `n` bits ("converted to the appropriate size", 4.5.1), and `WARP_SZ`;
* registers of every integer and bit-size type of the size as the sources and as the
  destination: the type of the instruction, and not of the register, says whether the
  product is signed;
* a source in a register of the bit-size type that a floating-point instruction wrote
  (`ld.global.f32`, `add.f32`, `ld.global.f64`, `add.f64`, and `add.rn.f16` of `-0.0`), which keeps
  the bits; for `shl.b64` the assembler converts such a register (`docs/deviations.md`,
  D17), for `mul` it was not known;
* a guard that holds and one that does not, and a component of a vector register as
  destination, with a guard and without: under a guard that is false the device leaves the
  value of the first component in the second (`docs/deviations.md`, D1); components of a
  vector register as the sources;
* the destination as a source (`.hi` and `.lo`), and one register as both sources.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-07, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  mul.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  mul.py --record   print what the device gives beside what the section says
  mul.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["u16", "u32", "u64", "s16", "s32", "s64"]
WIDTH = {t: int(t[1:]) for t in TYPES}


def modes(t):
    """The modes that go with the type: `.wide` "only for 16- and 32-bit integer types"."""
    return ["hi", "lo"] + (["wide"] if WIDTH[t] < 64 else [])


def dwidth(mode, t):
    """The width of the destination: twice that of the type for `.wide`."""
    return 2 * WIDTH[t] if mode == "wide" else WIDTH[t]


def dtype(mode, t):
    """The type of the destination: for `.wide` the type of twice the width, of the same
    signedness."""
    return f"{t[0]}{dwidth(mode, t)}"


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"u{w}", f"s{w}", f"b{w}"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(mode, t, a, b, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `mul.mode.t dst, a, b`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), or the register
    of `a` (`same`). `a` and `b` are registers, constants, `"comp"`-marked registers (a
    component of a `.v2` register: `("creg", v)`), or `b` is `"a"`: the register of `a`.
    `guard` is None, True (a guard that holds) or False (one that does not). `regs` are the
    types of the registers of `dst`, `a` and `b`. `fl` names the floating-point
    instruction that writes `a` (a register of the bit-size type): `ld.f32`, `add.f32`,
    `ld.f64`, `add.f64` or `add.f16`."""
    return {"mode": mode, "t": t, "a": a, "b": b, "dst": dst, "guard": guard,
            "regs": regs or (dtype(mode, t), t, t), "fl": fl}


def bits(t, o):
    """A source as an instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o
    assert kind in ("reg", "creg", "int", "warp")
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**WIDTH[t] - 1)


def number(t, o):
    """A source as a number: signed for a signed type."""
    v, w = bits(t, o), WIDTH[t]
    return v - 2**w if t[0] == "s" and v >= 2**(w - 1) else v


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def name(k):
    t, mode = k["t"], k["mode"]

    def op(o, which):
        if o == "a":
            return "itself"
        kind = o[0]
        if kind == "reg":
            s = f"{bits(t, o):#x}"
            if which == "a" and k["fl"]:
                s += f" written by {k['fl']}"
            return s
        if kind == "creg":
            return f"{bits(t, o):#x} in a component"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the source"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    default = (dtype(mode, t), t, t)
    types = "" if k["regs"] == default else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"mul.{mode}.{t} {op(k['a'], 'a')} by {op(k['b'], 'b')}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"] == "same":
        return bits(k["t"], k["a"])
    return BEFORE & (2**dwidth(k["mode"], k["t"]) - 1)


def spec(k):
    """The result the section gives, as the bits of the destination: `t = a * b`, and the
    whole of it for `.wide`, its bits `2n-1..n` for `.hi`, its bits `n-1..0` for `.lo`."""
    if k["guard"] is False:
        return before(k)
    t, w = k["t"], WIDTH[k["t"]]
    b = k["a"] if k["b"] == "a" else k["b"]
    p = number(t, k["a"]) * number(t, b)
    if k["mode"] == "wide":
        return p & (2**(2 * w) - 1)
    if k["mode"] == "hi":
        return (p >> w) & (2**w - 1)
    return p & (2**w - 1)


def edges(w):
    """The values of a type of width `w` the forms are run with, in pairs."""
    m = 2**w - 1
    return list(dict.fromkeys(v & m for v in [
        0, 1, 2, 3, 2**(w // 2) - 1, 2**(w // 2), 2**(w // 2) + 1, 2**(w - 1) - 1,
        2**(w - 1), 2**(w - 1) + 1, 2**w - 1, 2**w - 2, 0xAAAAAAAAAAAAAAAA,
        0x5555555555555555, 0xDEADBEEFCAFEF00D, 0x0123456789ABCDEF]))


def consts(w):
    """Constants for a type of width `w`: values of the type, and ones whose low `w` bits
    are taken."""
    out = [0, 1, 2, -1, -2, 7, 2**(w - 1) - 1, 2**(w - 1), -2**(w - 1), 2**w - 1]
    if w < 64:
        out += [2**w, 2**w + 3, 2**w + 2**(w - 1), -2**w - 1, -2**(w - 1) - 1, 2**63, 2**64 - 1]
    else:
        out += [-2**63 + 1, 2**63 + 5]
    return list(dict.fromkeys(out))


CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    big, odd = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m
    for mode in modes(t):
        # Every pair of the edges, from registers.
        for x in edges(w):
            for y in edges(w):
                CASES.append(case(mode, t, r(x), r(y)))
        # Constants as either source, and as both.
        for k in consts(w):
            CASES += [case(mode, t, r(big), c(k)), case(mode, t, c(k), r(odd))]
        for k in (-1, 3, 2**(w - 1), 2**w - 1) + ((2**w + 5,) if w < 64 else ()):
            for k2 in (-1, 5, 2**(w - 1), 2**w - 1):
                CASES.append(case(mode, t, c(k), c(k2)))
        CASES += [case(mode, t, WARP, r(big)), case(mode, t, r(odd), WARP)]
        # Registers of the other integer and bit-size types of the size.
        q = dtype(mode, t)
        for o in same_size(w):
            for d in same_size(dwidth(mode, t)):
                if (d, o) != (q, t):
                    CASES.append(case(mode, t, r(m), r(odd), regs=(d, o, o)))
            if o != t:
                CASES += [case(mode, t, r(m), r(odd), regs=(q, o, t)),
                          case(mode, t, r(odd), r(m), regs=(q, t, o))]
        # A source that a floating-point instruction wrote, in a register of the bit-size
        # type: its bits are the value.
        fls = {16: ["add.f16"], 32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}[w]
        vals = {16: [0x4200, 0xBC00, 0x3C00], 32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000],
                64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000]}[w]
        for fl in fls:
            for v in vals:
                CASES.append(case(mode, t, r(v), r(odd), regs=(q, f"b{w}", t), fl=fl))
        # Guards, components of a vector register, the destination as a source.
        CASES += [case(mode, t, r(big), r(odd), guard=True),
                  case(mode, t, r(big), r(odd), guard=False),
                  case(mode, t, c(-3), c(7), guard=True), case(mode, t, c(-3), c(7), guard=False),
                  case(mode, t, r(big), r(odd), dst="comp"), case(mode, t, r(big), r(odd), dst="first"),
                  case(mode, t, r(big), r(odd), dst="comp", guard=True),
                  case(mode, t, r(big), r(odd), dst="comp", guard=False),
                  case(mode, t, r(big), r(odd), dst="first", guard=True),
                  case(mode, t, r(big), r(odd), dst="first", guard=False),
                  case(mode, t, ("creg", big), ("creg", odd)),
                  case(mode, t, ("creg", m), r(m)),
                  case(mode, t, r(big), "a"), case(mode, t, r(m), "a")]
        if mode != "wide":
            CASES += [case(mode, t, r(big), r(odd), dst="same"),
                      case(mode, t, r(big), r(odd), dst="same", guard=True),
                      case(mode, t, r(big), r(odd), dst="same", guard=False)]
# The examples of the section: `mul.wide.s16 fa,fxs,fys;`, `mul.lo.s16 fa,fxs,fys;`,
# `mul.wide.s32 z,x,y;`.
CASES += [case("wide", "s16", r(0x8001), r(0x7FFF)), case("lo", "s16", r(0x8001), r(0x7FFF)),
          case("wide", "s32", r(0x80000001), r(0x7FFFFFFF))]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'mul.hi.u16 0xf00d by 0x8003 to a component under a false guard': (0x1111, "D1"),
    'mul.lo.u16 0xf00d by 0x8003 to a component under a false guard': (0x1111, "D1"),
    'mul.wide.u16 0xf00d by 0x8003 to a component under a false guard': (0x11111111, "D1"),
    'mul.hi.u32 0xcafef00d by 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'mul.lo.u32 0xcafef00d by 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'mul.wide.u32 0xcafef00d by 0x80000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'mul.hi.u64 0xdeadbeefcafef00d by 0x8000000000000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'mul.lo.u64 0xdeadbeefcafef00d by 0x8000000000000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'mul.hi.s16 0xf00d by 0x8003 to a component under a false guard': (0x1111, "D1"),
    'mul.lo.s16 0xf00d by 0x8003 to a component under a false guard': (0x1111, "D1"),
    'mul.wide.s16 0xf00d by 0x8003 to a component under a false guard': (0x11111111, "D1"),
    'mul.hi.s32 0xcafef00d by 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'mul.lo.s32 0xcafef00d by 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'mul.wide.s32 0xcafef00d by 0x80000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'mul.hi.s64 0xdeadbeefcafef00d by 0x8000000000000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'mul.lo.s64 0xdeadbeefcafef00d by 0x8000000000000003 to a component under a false guard': (0x1111111111111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")} |
                  {k["regs"][1] for k in cases if "creg" in (k["a"][0], k["b"][0] if k["b"] != "a" else "")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t};")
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

    def source(k, o, which, rt):
        """The operand text of a source, and the lines that load it."""
        w = WIDTH[k["t"]]
        if o[0] in ("int", "warp"):
            return text(o)
        reg = f"%{which}_{rt}"
        if o[0] == "creg":
            load(w, reg, bits(k["t"], o))
            comp = "y" if which == "a" else "x"
            vec = f"%v{which}_{rt}"
            body.append(f" mov.b{w} {vec}.{comp}, {reg}; mov.b{w} {vec}.{'x' if comp == 'y' else 'y'}, 0x55;")
            return f"{vec}.{comp}"
        if which == "a" and k["fl"]:
            fl = k["fl"]
            if fl == "add.f16":
                # `ld` has no `.f16`: the bits are loaded, and `-0.0` is added to them.
                load(w, reg, o[1])
                body.append(f" mov.b16 %o16, 0x8000; add.rn.f16 {reg}, {reg}, %o16;")
                return reg
            body.append(f" ld.global.{fl[-3:]} {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                zero = "0f00000000" if fl.endswith("f32") else "0d0000000000000000"
                body.append(f" add.{fl[-3:]} {reg}, {reg}, {zero};")
            return reg
        load(w, reg, bits(k["t"], o))
        return reg

    for i, k in enumerate(cases):
        mode, t = k["mode"], k["t"]
        dw = dwidth(mode, t)
        rd, ra, rb = k["regs"]
        a = source(k, k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k, k["b"], "b", rb)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": a}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %v_{rd}.{other}, {FIRST & (2**dw - 1)};")
        if k["dst"] != "same":
            body.append(f" mov.b{dw} {dst}, {before(k)};")
        body.append(f" {guard}mul.{mode}.{t} {dst}, {a}, {b};")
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
    src, image = os.path.join(TMP, "mul.ptx"), os.path.join(TMP, "mul.o")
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
        mask = 2**dwidth(k["mode"], k["t"]) - 1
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
        dw = dwidth(k["mode"], k["t"])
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
