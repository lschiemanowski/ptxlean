#!/usr/bin/env python3
"""`xor` on the device (PTX ISA 9.7.9.3).

"Compute the bit-wise exclusive-or operation for the bits in a and b": `d = a ^ b`, for the
types `.pred`, `.b16`, `.b32` and `.b64`. "The size of the operands must match, but not
necessarily the type. Allowed types include predicate registers." This runs `xor` on the
local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is of, and
compares every result with what the section says. The reference is computed here, from
the text of the spec and not from the model. What the device gives for the cases in
which the instruction is executed and whose form the model defines is written into
`Tests/Instructions/XorVectors.lean` (`scripts/probes/xor-vectors.py`), where the model's
value is checked against it; so the device is compared with the spec as read here, and
for those cases the model with the device. The cases under a guard that does not hold are
compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* every bit pattern of `PAIRS` for each bit-size type, with two registers, with a constant
  as either source, and with two constants; among them a pattern with itself (the result
  is zero), with zero (the result is the pattern) and with all ones (the complement);
* registers of every type of the size ("not necessarily the type"): `.u16`, `.s16` and
  `.f16` with `.b16`; `.u32`, `.s32`, `.f32` and `.f16x2` with `.b32`; `.u64`, `.s64` and
  `.f64` with `.b64`;
* constants that are not of the size of the type: negative ones, ones with bits above the
  type (an integer constant "is converted to the appropriate size based on the data or
  instruction type at its use", 4.5.1), `WARP_SZ`, and floating-point constants with the
  bit-size type of their size (`0f...` with `.b32`; `0d...` and a decimal one with `.b64`),
  whose bits are the operand;
* `xor.pred`: the four pairs of two registers, and every constant of `PRED` as either
  source and as both: "integer constants are allowed and are interpreted as in C, i.e.,
  zero values are False and non-zero values are True" (4.5). The third source of `setp`
  is not read that way by the device (`docs/deviations.md`, D4); the sources of `xor.pred`
  are;
* a guard that holds and one that does not, and a component of a `.v2` register as
  destination, with a guard and without: under a guard that is false the device leaves
  the value of the first component in the second (`docs/deviations.md`, D1), for `xor` as
  for `mov`, `add`, `sub` and `and`. A `.v4` register is not run here;
* the destination as one of the sources, and one register as the destination and as both
  sources (`xor.t x, x, x`, which is zero).

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-07, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded and the other component of the vector register,
which the instruction does not name, keeps its value; it fails when a later toolkit
changes either, so that the form can then be defined.

  xor.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  xor.py --record   print what the device gives beside what the section says
  xor.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

WIDTH = {"pred": 1, "b16": 16, "b32": 32, "b64": 64}
# The types of the registers an instruction of the type is run with: the first is the
# default. "The size of the operands must match, but not necessarily the type."
REGS = {"pred": ["pred"], "b16": ["b16", "u16", "s16", "f16"],
        "b32": ["b32", "u32", "s32", "f32", "f16x2"], "b64": ["b64", "u64", "s64", "f64"]}


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
def f64(bits): return ("f64", bits)  # `0d` and sixteen hex digits
def dec(text): return ("dec", text)  # a decimal floating-point constant
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, b, dst="reg", guard=None, regs=None):
    """One instruction: `xor.t dst, a, b`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), the register
    of the first source (`same`), or that register as both sources too (`both`). `guard`
    is None, True (a guard that holds) or False (one that does not). `regs` are the types
    of the registers of `dst`, `a` and `b`."""
    return {"t": t, "a": a, "b": b, "dst": dst, "guard": guard,
            "regs": regs or (REGS[t][0],) * 3}


def bits(t, o):
    """The operand as the instruction of type `t` reads it, by the spec."""
    kind, v = o
    w = WIDTH[t]
    if kind == "reg":
        return v & (2**w - 1)
    if kind in ("int", "warp"):
        # 4.5.1: "converted to the appropriate size"; 4.5: for a predicate, zero is False
        # and non-zero is True.
        return (1 if v != 0 else 0) if t == "pred" else v & (2**w - 1)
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
             "same": " to the first source", "both": " to the register of both sources"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (REGS[t][0],) * 3 else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"xor.{t} {fmt(k['a'])}, {fmt(k['b'])}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction. For a predicate under a guard
    that does not hold: the complement of the result, so that a write would show."""
    if k["dst"] in ("same", "both"):
        return bits(k["t"], k["a"])
    if k["t"] == "pred":
        return 1 - (bits("pred", k["a"]) ^ bits("pred", k["b"]))
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def spec(k):
    """The result the section gives, as the bits of the destination: "d = a ^ b"."""
    if k["guard"] is False:
        return before(k)
    return bits(k["t"], k["a"]) ^ bits(k["t"], k["b"])


def signed(v, w=64):
    """The bit pattern `v` as a constant that `ptxas` cuts to the same bits."""
    return v - 2**w if v >= 2**63 else v


# Pairs of 64-bit patterns; a type takes the low bits.
PAIRS = [(0, 0), (2**64 - 1, 2**64 - 1), (2**64 - 1, 0), (0xAAAAAAAAAAAAAAAA, 0x5555555555555555),
         (0xAAAAAAAAAAAAAAAA, 2**64 - 1), (0xFF00FF00FF00FF00, 0x0FF00FF00FF00FF0),
         (0x8000800080008000, 0x8000800080008000), (0x8000800080008000, 0x7FFF7FFF7FFF7FFF),
         (0x0123456789ABCDEF, 0xFEDCBA9876543210), (0xDEADBEEFCAFEF00D, 0x3C3C5A5AA5A5C3C3),
         (0x0000000100000001, 0xFFFFFFFEFFFFFFFF), (0x7FFFFFFFFFFFFFFF, 0x8000000000000001)]

CASES = []
for t in ["b16", "b32", "b64"]:
    w = WIDTH[t]
    m = 2**w - 1
    for a, b in PAIRS:
        a, b = a & m, b & m
        CASES += [case(t, r(a), r(b)), case(t, r(a), c(b)), case(t, c(a), r(b)), case(t, c(a), c(b))]
    # Constants that are not of the size of the type.
    x = 0x0123456789ABCDEF & m
    CASES += [case(t, r(x), c(-1)), case(t, c(-2), r(x)), case(t, r(m), c(-2**(w - 1))),
              case(t, c(-1), c(-1)), case(t, r(m), WARP), case(t, WARP, r(m))]
    if w < 64:
        CASES += [case(t, r(m), c(2**w)), case(t, r(m), c(2**w + 5)), case(t, c(2**w + 5), r(m)),
                  case(t, r(m), c(-2**w)), case(t, r(m), c(2**63 + 3)), case(t, c(2**64 - 1), r(x)),
                  case(t, c(2**w + 5), c(2**(w + 1) + 7))]
    else:
        CASES += [case(t, r(m), c(2**63 + 3)), case(t, c(2**64 - 1), r(x)), case(t, c(2**64 - 2), c(2**63 + 3))]
    # Registers of the other types of the size.
    others = REGS[t][1:]
    a, b = PAIRS[8][0] & m, PAIRS[9][0] & m
    for i, o in enumerate(others):
        p, q = others[(i + 1) % len(others)], REGS[t][0]
        CASES += [case(t, r(a), r(b), regs=(o, o, o)), case(t, r(a), r(b), regs=(o, p, q)),
                  case(t, r(a), r(b), regs=(q, o, p)), case(t, r(a), c(b), regs=(p, o, o))]
    # Guards, components of a vector register, and the destination as a source.
    a, b = PAIRS[8][0] & m, PAIRS[5][0] & m
    CASES += [case(t, r(a), r(b), guard=True), case(t, r(a), r(b), guard=False),
              case(t, r(a), r(b), dst="comp"), case(t, r(a), r(b), dst="first"),
              case(t, r(a), c(b), dst="comp"), case(t, c(a), c(b), dst="first"),
              case(t, r(a), r(b), dst="comp", guard=True), case(t, r(a), r(b), dst="comp", guard=False),
              case(t, r(a), r(b), dst="first", guard=True), case(t, r(a), r(b), dst="first", guard=False),
              case(t, r(a), r(b), dst="same"), case(t, r(a), c(b), dst="same"),
              case(t, r(a), r(a), dst="same"), case(t, r(a), r(a), dst="both"),
              case(t, r(a), r(a), dst="both", guard=False),
              case(t, r(a), r(b), dst="same", guard=True), case(t, r(a), r(b), dst="same", guard=False)]
    for o in others:
        if o not in ("f16", "f16x2"):
            CASES += [case(t, r(a), r(b), dst="comp", regs=(o, o, o)),
                      case(t, r(a), r(b), dst="comp", guard=False, regs=(o, o, o))]
# Floating-point constants with the bit-size type of their size: their bits.
CASES += [case("b32", r(0xFFFFFFFF), f32(0x3F800000)), case("b32", f32(0xFFC00001), r(0xFFFFFFFF)),
          case("b32", f32(0x7FFFFFFF), f32(0xBF800000)), case("b32", r(0x80000000), f32(0x80000000)),
          case("b64", r(2**64 - 1), f64(0x3FF8000000000000)), case("b64", f64(0x7FF8000000000001), r(2**64 - 1)),
          case("b64", f64(0xFFFFFFFFFFFFFFFF), f64(0x7FF0000000000000)),
          case("b64", r(2**64 - 1), dec("1.5")), case("b64", dec("0.1"), r(2**64 - 1)),
          case("b64", dec("1.5"), dec("2.5")), case("b64", r(2**64 - 1), f64(0x8000000000000000))]
# The second example of the section, `xor.b16 d,x,0x0001;`, and the sign of a single
# changed, with `.f32` registers.
CASES += [case("b16", r(0xFFFE), c(1)), case("b16", r(0x0001), c(1)),
          case("b32", r(0xBF800000), c(0x80000000), regs=("f32", "f32", "f32")),
          case("b32", r(0x3F800000), c(0x80000000), regs=("f32", "f32", "f32"))]

# Constants where a predicate is read: those of `scripts/probes/pred-const.ptx`.
PRED = [0, 1, 2, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x100000001, 0x200000000,
        0x8000000000000000, -1, -0x100000000, 0xFFFFFFFF00000000]
for a in (0, 1):
    for b in (0, 1):
        CASES += [case("pred", r(a), r(b)), case("pred", r(a), r(b), guard=True),
                  case("pred", r(a), r(b), guard=False), case("pred", r(a), r(b), dst="same"),
                  case("pred", r(a), r(b), dst="same", guard=False)]
    CASES += [case("pred", r(a), r(a), dst="both")]
    for k in PRED:
        CASES += [case("pred", r(a), c(k)), case("pred", c(k), r(a))]
    CASES += [case("pred", r(a), WARP), case("pred", r(a), c(0), guard=False),
              case("pred", r(a), c(0x100000000), guard=True)]
CASES += [case("pred", c(a), c(b)) for a in PRED for b in PRED]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'xor.b16 0xcdef, 0xff00 to a component under a false guard': (0x1111, "D1"),
    'xor.b16 0xcdef, 0xff00 to a component under a false guard with registers .u16, .u16, .u16': (0x1111, "D1"),
    'xor.b16 0xcdef, 0xff00 to a component under a false guard with registers .s16, .s16, .s16': (0x1111, "D1"),
    'xor.b32 0x89abcdef, 0xff00ff00 to a component under a false guard': (0x11111111, "D1"),
    'xor.b32 0x89abcdef, 0xff00ff00 to a component under a false guard with registers .u32, .u32, .u32': (0x11111111, "D1"),
    'xor.b32 0x89abcdef, 0xff00ff00 to a component under a false guard with registers .s32, .s32, .s32': (0x11111111, "D1"),
    'xor.b32 0x89abcdef, 0xff00ff00 to a component under a false guard with registers .f32, .f32, .f32': (0x11111111, "D1"),
    'xor.b64 0x123456789abcdef, 0xff00ff00ff00ff00 to a component under a false guard': (0x1111111111111111, "D1"),
    'xor.b64 0x123456789abcdef, 0xff00ff00ff00ff00 to a component under a false guard with registers .u64, .u64, .u64': (0x1111111111111111, "D1"),
    'xor.b64 0x123456789abcdef, 0xff00ff00ff00ff00 to a component under a false guard with registers .s64, .s64, .s64': (0x1111111111111111, "D1"),
    'xor.b64 0x123456789abcdef, 0xff00ff00ff00ff00 to a component under a false guard with registers .f64, .f64, .f64': (0x1111111111111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector, which the instruction does not name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %t; .reg .pred %p, %q;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %x_{t}, %y_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []
    for i, k in enumerate(cases):
        t, w = k["t"], WIDTH[k["t"]]
        rd, ra, rb = k["regs"]
        ops = []
        for reg, o in ((f"%x_{ra}", k["a"]), (f"%y_{rb}", k["b"])):
            if o[0] != "reg":
                ops.append(text(o))
            elif t == "pred":
                body.append(f" ld.global.u32 %t, [%buf+{8 * len(mem)}]; setp.ne.u32 {reg}, %t, 0;")
                mem.append(o[1])
                ops.append(reg)
            else:
                # A load of the bit-size type goes into a register of any type of the size.
                body.append(f" ld.global.{t} {reg}, [%buf+{8 * len(mem)}];")
                mem.append(o[1] & (2**w - 1))
                ops.append(reg)
        if k["dst"] == "both":
            assert k["a"] == k["b"] and k["a"][0] == "reg" and ra == rb
            ops[1] = ops[0]
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": f"%x_{ra}", "both": f"%x_{ra}"}.get(k["dst"], f"%v_{rd}.{written}")
        if t == "pred":
            if k["dst"] not in ("same", "both"):
                body.append(f" mov.pred {dst}, {before(k)};")
            body.append(f" {guard}xor.pred {dst}, {ops[0]}, {ops[1]};")
            body.append(f" selp.u32 %t, 1, 0, {dst}; st.global.u32 [%buf+OUT+{16 * i}], %t;")
            continue
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.{t} %v_{rd}.{other}, {FIRST & (2**w - 1)};")
        if k["dst"] not in ("same", "both"):
            body.append(f" mov.{t} {dst}, {before(k)};")
        body.append(f" {guard}xor.{t} {dst}, {ops[0]}, {ops[1]};")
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
    src, image = os.path.join(TMP, "xor.ptx"), os.path.join(TMP, "xor.o")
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
        mask = 2**(32 if k["t"] == "pred" else WIDTH[k["t"]]) - 1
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
