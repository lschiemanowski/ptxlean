#!/usr/bin/env python3
"""`cnot` on the device (PTX ISA 9.7.9.5).

"Compute the logical negation using C/C++ semantics": `d = (a==0) ? 1 : 0`, for the types
`.b16`, `.b32` and `.b64`. "The size of the operands must match, but not necessarily the
type." This runs `cnot` on the local GPU, the module assembled by `ptxas -O0`, which is
the toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the spec and not from the model. What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/CnotVectors.lean`
(`scripts/probes/cnot-vectors.py`), where the model's value is checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

The result is the whole destination: 1 or 0 in the width of the type, with every other
bit of the destination clear. Every destination is read back in full. Where it is another
register than the source, or a component, it holds `BEFORE` first, which is neither 0 nor
1, so the result shows that every other bit was cleared. Where it is the source register
(`same`), it holds the source: a source that is not zero shows the clearing, and a source
of zero, whose upper bits are clear already, does not.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* zero and every bit pattern of `PATTERNS` for each type, from a register and as a
  constant; among them patterns whose bits within the type are zero and whose bits above
  it are not (the register is loaded with the low bits only, and a constant is cut), and
  patterns with one bit set, at the top of the type and at the bottom;
* registers of every type of the size ("not necessarily the type"): `.u16`, `.s16` and
  `.f16` with `.b16`; `.u32`, `.s32`, `.f32` and `.f16x2` with `.b32`; `.u64`, `.s64` and
  `.f64` with `.b64`, each with a zero and with a value that is not, and with the bits of
  a negative zero of the floating-point types, which are not zero as bits;
* constants that are not of the size of the type: negative ones, ones with bits above the
  type (an integer constant "is converted to the appropriate size based on the data or
  instruction type at its use", 4.5.1), among them ones that are zero once cut, `WARP_SZ`,
  and floating-point constants with the bit-size type of their size (`0f...` with `.b32`;
  `0d...` and a decimal one with `.b64`), whose bits are the operand: `0.0` and `-0.0`
  among them;
* a guard that holds and one that does not, with a source that is zero and one that is
  not, and a component of a vector register as destination, with a guard and without;
* the destination as the source.

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-07, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  cnot.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  cnot.py --record   print what the device gives beside what the section says
  cnot.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

WIDTH = {"b16": 16, "b32": 32, "b64": 64}
# The types of the registers an instruction of the type is run with: the first is the
# default. "The size of the operands must match, but not necessarily the type."
REGS = {"b16": ["b16", "u16", "s16", "f16"], "b32": ["b32", "u32", "s32", "f32", "f16x2"],
        "b64": ["b64", "u64", "s64", "f64"]}


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
def f64(bits): return ("f64", bits)  # `0d` and sixteen hex digits
def dec(text): return ("dec", text)  # a decimal floating-point constant
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, dst="reg", guard=None, regs=None):
    """One instruction: `cnot.t dst, a`. `dst` is a register (`reg`), the second component
    of a `.v2` register (`comp`), its first component (`first`), or the register of the
    source (`same`). `guard` is None, True (a guard that holds) or False (one that does
    not). `regs` are the types of the registers of `dst` and `a`."""
    return {"t": t, "a": a, "dst": dst, "guard": guard, "regs": regs or (REGS[t][0],) * 2}


def bits(t, o):
    """The operand as the instruction of type `t` reads it, by the spec."""
    kind, v = o
    w = WIDTH[t]
    if kind == "reg":
        return v & (2**w - 1)
    if kind in ("int", "warp"):
        # 4.5.1: "converted to the appropriate size".
        return v & (2**w - 1)
    if kind == "f32":
        assert t == "b32"
        return v
    if kind == "f64":
        assert t == "b64"
        return v
    assert kind == "dec" and t == "b64"
    return struct.unpack("<Q", struct.pack("<d", float(v)))[0]


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}",
            "f64": lambda: f"0d{v:016X}", "dec": lambda: v}[kind]()


def name(k):
    t = k["t"]
    fmt = lambda o: f"{bits(t, o):#x}" if o[0] == "reg" else f"const {text(o)}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the source"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (REGS[t][0],) * 2 else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"cnot.{t} {fmt(k['a'])}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction: neither 0 nor 1, so that a write,
    and every bit of it, shows."""
    if k["dst"] == "same":
        return bits(k["t"], k["a"])
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def spec(k):
    """The result the section gives, as the bits of the destination:
    "d = (a==0) ? 1 : 0"."""
    if k["guard"] is False:
        return before(k)
    return 1 if bits(k["t"], k["a"]) == 0 else 0


# 64-bit patterns; a type takes the low bits. Zero, all ones, and patterns whose low 16 or
# 32 bits are zero and whose other bits are not.
PATTERNS = [0, 2**64 - 1, 1, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0x8000000000000000,
            0x0000000100000000, 0x0000000000010000, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFF0000,
            0x0000000080000000, 0x0000000000008000, 0x0123456789ABCDEF, 0xDEADBEEFCAFEF00D,
            0x0000000100000001, 0x7FFFFFFFFFFFFFFF]

CASES = []
for t in ["b16", "b32", "b64"]:
    w = WIDTH[t]
    m = 2**w - 1
    for a in dict.fromkeys(a & m for a in PATTERNS):
        CASES += [case(t, r(a)), case(t, c(a))]
    # Constants that are not of the size of the type: some are zero once cut.
    CASES += [case(t, c(-1)), case(t, c(-2)), case(t, c(-2**(w - 1))), case(t, WARP)]
    if w < 64:
        CASES += [case(t, c(2**w)), case(t, c(2**w + 5)), case(t, c(-2**w)), case(t, c(2**63 + 3)),
                  case(t, c(2**64 - 1)), case(t, c(2**63)), case(t, c(3 * 2**w))]
    else:
        CASES += [case(t, c(2**63 + 3)), case(t, c(2**64 - 2))]
    # Registers of the other types of the size: zero, a value that is not, and the sign bit
    # alone, which is a negative zero for the floating-point types.
    others = REGS[t][1:]
    q = REGS[t][0]
    for v in [0, PATTERNS[12] & m, 1 << (w - 1)]:
        for o in others:
            CASES += [case(t, r(v), regs=(o, o)), case(t, r(v), regs=(o, q)), case(t, r(v), regs=(q, o))]
    for o in others:
        CASES += [case(t, c(0), regs=(o, o)), case(t, c(PATTERNS[12] & m), regs=(o, o))]
    # Guards, components of a vector register, and the destination as the source, with a
    # source that is zero and one that is not.
    for a in [0, PATTERNS[13] & m]:
        CASES += [case(t, r(a), guard=True), case(t, r(a), guard=False),
                  case(t, r(a), dst="comp"), case(t, r(a), dst="first"),
                  case(t, c(a), dst="comp"), case(t, c(a), dst="first"),
                  case(t, r(a), dst="comp", guard=True), case(t, r(a), dst="comp", guard=False),
                  case(t, r(a), dst="first", guard=True), case(t, r(a), dst="first", guard=False),
                  case(t, r(a), dst="same"), case(t, r(a), dst="same", guard=True),
                  case(t, r(a), dst="same", guard=False),
                  case(t, c(a), guard=True), case(t, c(a), guard=False)]
        for o in others:
            if o not in ("f16", "f16x2"):
                CASES += [case(t, r(a), dst="comp", regs=(o, o)),
                          case(t, r(a), dst="comp", guard=False, regs=(o, o))]
# Floating-point constants with the bit-size type of their size: their bits. A negative
# zero is not zero as bits.
CASES += [case("b32", f32(0x3F800000)), case("b32", f32(0xFFC00001)), case("b32", f32(0x80000000)),
          case("b32", f32(0x00000000)), case("b32", f32(0x7F800000)),
          case("b64", f64(0x3FF8000000000000)), case("b64", f64(0x7FF8000000000001)),
          case("b64", f64(0x8000000000000000)), case("b64", f64(0x0000000000000000)),
          case("b64", dec("1.5")), case("b64", dec("0.1")), case("b64", dec("-2.5")),
          case("b64", dec("0.0")), case("b64", dec("-0.0"))]
# The destination as the source with `.f32` registers: a float that is zero, a negative
# zero, and one.
CASES += [case("b32", r(0x00000000), dst="same", regs=("f32", "f32")),
          case("b32", r(0x80000000), dst="same", regs=("f32", "f32")),
          case("b32", r(0x3F800000), dst="same", regs=("f32", "f32"))]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'cnot.b16 0x0 to a component under a false guard': (0x1111, "D1"),
    'cnot.b16 0x0 to a component under a false guard with registers .u16, .u16': (0x1111, "D1"),
    'cnot.b16 0x0 to a component under a false guard with registers .s16, .s16': (0x1111, "D1"),
    'cnot.b16 0xf00d to a component under a false guard': (0x1111, "D1"),
    'cnot.b16 0xf00d to a component under a false guard with registers .u16, .u16': (0x1111, "D1"),
    'cnot.b16 0xf00d to a component under a false guard with registers .s16, .s16': (0x1111, "D1"),
    'cnot.b32 0x0 to a component under a false guard': (0x11111111, "D1"),
    'cnot.b32 0x0 to a component under a false guard with registers .u32, .u32': (0x11111111, "D1"),
    'cnot.b32 0x0 to a component under a false guard with registers .s32, .s32': (0x11111111, "D1"),
    'cnot.b32 0x0 to a component under a false guard with registers .f32, .f32': (0x11111111, "D1"),
    'cnot.b32 0xcafef00d to a component under a false guard': (0x11111111, "D1"),
    'cnot.b32 0xcafef00d to a component under a false guard with registers .u32, .u32': (0x11111111, "D1"),
    'cnot.b32 0xcafef00d to a component under a false guard with registers .s32, .s32': (0x11111111, "D1"),
    'cnot.b32 0xcafef00d to a component under a false guard with registers .f32, .f32': (0x11111111, "D1"),
    'cnot.b64 0x0 to a component under a false guard': (0x1111111111111111, "D1"),
    'cnot.b64 0x0 to a component under a false guard with registers .u64, .u64': (0x1111111111111111, "D1"),
    'cnot.b64 0x0 to a component under a false guard with registers .s64, .s64': (0x1111111111111111, "D1"),
    'cnot.b64 0x0 to a component under a false guard with registers .f64, .f64': (0x1111111111111111, "D1"),
    'cnot.b64 0xdeadbeefcafef00d to a component under a false guard': (0x1111111111111111, "D1"),
    'cnot.b64 0xdeadbeefcafef00d to a component under a false guard with registers .u64, .u64': (0x1111111111111111, "D1"),
    'cnot.b64 0xdeadbeefcafef00d to a component under a false guard with registers .s64, .s64': (0x1111111111111111, "D1"),
    'cnot.b64 0xdeadbeefcafef00d to a component under a false guard with registers .f64, .f64': (0x1111111111111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector, which the instruction does not name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %x_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []
    for i, k in enumerate(cases):
        t, w = k["t"], WIDTH[k["t"]]
        rd, ra = k["regs"]
        reg, o = f"%x_{ra}", k["a"]
        if o[0] != "reg":
            op = text(o)
        else:
            # A load of the bit-size type goes into a register of any type of the size.
            body.append(f" ld.global.{t} {reg}, [%buf+{8 * len(mem)}];")
            mem.append(o[1] & (2**w - 1))
            op = reg
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": f"%x_{ra}"}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.{t} %v_{rd}.{other}, {FIRST & (2**w - 1)};")
        if k["dst"] != "same":
            body.append(f" mov.{t} {dst}, {before(k)};")
        body.append(f" {guard}cnot.{t} {dst}, {op};")
        body.append(f" mov.{t} %d_{rd}, {dst}; st.global.{t} [%buf+OUT+{16 * i}], %d_{rd};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.{t} %d_{rd}, %v_{rd}.{other}; st.global.{t} [%buf+OUT+{16 * i + 8}], %d_{rd};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "cnot.ptx"), os.path.join(TMP, "cnot.o")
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
        w = WIDTH[k["t"]]
        kept = k["dst"] not in ("comp", "first") or other == FIRST & (2**w - 1)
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
