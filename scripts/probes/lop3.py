#!/usr/bin/env python3
"""`lop3` on the device (PTX ISA 9.7.9.6).

    lop3.b32 d, a, b, c, immLut;
    lop3.BoolOp.b32 d|p, a, b, c, immLut, q;        .BoolOp = { .or, .and }

"Compute bitwise logical operation on inputs a, b, c and store the result in destination
d", the operation given by the look-up table `immLut`: for `F`, "immLut = F(ta, tb, tc)"
with `ta = 0xF0`, `tb = 0xCC`, `tc = 0xAA`. With `.BoolOp`, "p = (d != 0) BoolOp q", and
"the sink symbol '_' may be used in place of the destination operand d". This runs `lop3`
on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is
of, and compares every result with what the section says. The reference is computed here,
from the text of the spec and not from the model: bit `i` of `d` is bit `4·aᵢ + 2·bᵢ + cᵢ`
of `immLut`, which is what `immLut = F(0xF0, 0xCC, 0xAA)` says bit by bit. What the device
gives for the cases in which the instruction is executed and whose form the model defines
is written into `Tests/Instructions/Lop3Vectors.lean` (`scripts/probes/lop3-vectors.py`),
where the model's value is checked against it; so the device is compared with the spec as
read here, and for those cases the model with the device. The cases under a guard that
does not hold are compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* every one of the 256 values of `immLut`, each with three triples of sources: the bits
  of `0xF0`, `0xCC` and `0xAA` repeated (so that `d` is `immLut` four times over), and two
  triples of other patterns;
* `immLut` written in other ways: decimal, octal, binary, with the suffix `U`, as a
  constant expression, and as `WARP_SZ`;
* registers of every type of the size of `.b32`: `.u32`, `.s32`, `.f32`, `.f16x2`;
* constants as sources: negative ones, ones with bits above 32 (an integer constant "is
  converted to the appropriate size based on the data or instruction type at its use",
  4.5.1), `WARP_SZ`, `0f` constants, and all three sources constants;
* the destination as a source; a guard that holds and one that does not; a component of a
  vector register as destination, with a guard and without: under a guard that is false
  the device leaves the value of the first component in the second (`docs/deviations.md`,
  D1), for `lop3` as for `mov`, `add`, `sub` and `and`;
* `.BoolOp`, `.and` and `.or`, with `d` zero and not zero, and `q` a predicate register
  that is true or false, the register `p` itself, and the constants of `PRED` ("integer
  constants are allowed and are interpreted as in C, i.e., zero values are False and
  non-zero values are True", 4.5), among them ones whose low 32 bits are zero; `d` a
  register or the bit bucket; under a guard that holds and one that does not. Both `d`
  and `p` are read back and compared.

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-07, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it.

  lop3.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  lop3.py --record   print what the device gives beside what the section says
  lop3.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
M32 = 2**32 - 1

# The types of the registers the instruction is run with: the first is the default. A
# `.b32` operand is a register of any type of the size.
REGS = ["b32", "u32", "s32", "f32", "f16x2"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(lut, a, b, cc, op=None, q=None, dst="reg", guard=None, regs=("b32", "b32"), lut_text=None):
    """One instruction: `lop3.b32 dst, a, b, c, lut`, or with `op` (`and`, `or`)
    `lop3.op.b32 dst|p, a, b, c, lut, q`. `dst` is a register (`reg`), the second component
    of a `.v2` register (`comp`), its first component (`first`), the register of the source
    `a` (`same`), or with `op` the bit bucket (`bucket`). `q` is a register `r(0)` or `r(1)`,
    a constant, or `("p", v)`: the register `p` itself, holding `v`. `guard` is None, True
    (a guard that holds) or False (one that does not). `regs` are the types of the
    registers of `dst` and of the sources. `lut_text` is how `immLut` is written, if not in
    hexadecimal."""
    return {"lut": lut, "lut_text": lut_text or f"{lut:#x}", "a": a, "b": b, "c": cc, "op": op,
            "q": q, "dst": dst, "guard": guard, "regs": regs}


def bits(o):
    """A source as the instruction reads it, by the spec: 32 bits."""
    kind, v = o
    if kind in ("reg", "int", "warp"):
        return v & M32      # 4.5.1: "converted to the appropriate size"
    assert kind == "f32"
    return v


def pred(o):
    """`q` as a predicate, by the spec: a constant is true if it is not zero (4.5)."""
    kind, v = o
    return v != 0


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}"}[kind]()


def lop3(lut, x, y, z):
    """The section's operation: bit i of the result is bit (4·xᵢ + 2·yᵢ + zᵢ) of immLut."""
    out = 0
    for i in range(32):
        k = 4 * (x >> i & 1) + 2 * (y >> i & 1) + (z >> i & 1)
        out |= (lut >> k & 1) << i
    return out


def name(k):
    fmt = lambda o: f"{bits(o):#x}" if o[0] == "reg" else f"const {text(o)}"
    opn = f".{k['op']}" if k["op"] else ""
    lut = k["lut_text"]
    s = f"lop3{opn}.b32 {lut} {fmt(k['a'])} {fmt(k['b'])} {fmt(k['c'])}"
    if k["op"]:
        q = k["q"]
        s += " q " + ({"reg": lambda: f"reg {q[1]}", "p": lambda: f"p itself {q[1]}"}.get(q[0], lambda: f"const {text(q)}")())
    s += {"reg": "", "comp": " to a component", "first": " to the first component",
          "same": " to the source", "bucket": " to the bit bucket"}[k["dst"]]
    s += {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    if k["regs"] != ("b32", "b32"):
        s += " with registers " + ", ".join("." + x for x in k["regs"])
    return s


# What a destination holds before the instruction, and the other component of a vector
# register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A, 0x11111111


def value(k):
    return lop3(k["lut"], bits(k["a"]), bits(k["b"]), bits(k["c"]))


def p_result(k):
    """"p = (d != 0) BoolOp q"."""
    d, q = value(k) != 0, pred(k["q"])
    return int(d and q) if k["op"] == "and" else int(d or q)


def before(k):
    """What `d` holds before the instruction."""
    if k["dst"] == "same":
        return bits(k["a"])
    return BEFORE


def p_before(k):
    """What `p` holds before the instruction: the complement of the result, so that a
    write, or no write under a false guard, shows; where `p` is `q`, the value of `q`."""
    if k["q"][0] == "p":
        return k["q"][1]
    return 1 - p_result(k)


def spec(k):
    """What the section gives: `d` (None for the bit bucket), and `p` (None without
    `.BoolOp`)."""
    d = None if k["dst"] == "bucket" else (before(k) if k["guard"] is False else value(k))
    p = None if not k["op"] else (p_before(k) if k["guard"] is False else p_result(k))
    return d, p


TA, TB, TC = 0xF0F0F0F0, 0xCCCCCCCC, 0xAAAAAAAA
PATTERNS = [0, M32, 0xAAAAAAAA, 0x55555555, 0xFF00FF00, 0x80000001, 0x7FFFFFFF, 0x01234567,
            0x89ABCDEF, 0xDEADBEEF, 0xCAFEF00D, 0x0000FFFF]
TRIPLES = [(TA, TB, TC), (0x01234567, 0x89ABCDEF, 0xDEADBEEF), (0xCAFEF00D, 0x0000FFFF, 0x80000001)]

CASES = []
# Every immLut, with each triple of registers.
for lut in range(256):
    for (x, y, z) in TRIPLES:
        CASES.append(case(lut, r(x), r(y), r(z)))
# immLut written in other ways.
CASES += [case(0x40, r(TA), r(TB), r(TC), lut_text="64"),
          case(0x40, r(TA), r(TB), r(TC), lut_text="0100"),
          case(0x96, r(TA), r(TB), r(TC), lut_text="0b10010110"),
          case(0x80, r(TA), r(TB), r(TC), lut_text="0x80U"),
          case(0xFF, r(TA), r(TB), r(TC), lut_text="255"),
          case(0, r(TA), r(TB), r(TC), lut_text="0"),
          case(0x1A, r(TA), r(TB), r(TC), lut_text="((0xF0 & 0xCC) | 0xAA) ^ 0xF0"),
          case(0x40, r(TA), r(TB), r(TC), lut_text="0xF0 & 0xCC & ~0xAA"),
          case(0x20, r(TA), r(TB), r(TC), lut_text="WARP_SZ")]
# Constants as sources.
CONSTS = [c(0), c(1), c(-1), c(-2), c(0x80000000), c(2**32), c(2**32 + 5), c(-2**32),
          c(2**63 + 3), c(2**64 - 1), WARP, f32(0x3F800000), f32(0xFFC00001), f32(0x80000000)]
for i, k in enumerate(CONSTS):
    lut = [0x96, 0xE8, 0x80, 0xFE, 0x1A, 0xCA][i % 6]
    CASES += [case(lut, k, r(0x01234567), r(0xCAFEF00D)),
              case(lut, r(0x89ABCDEF), k, r(0x0000FFFF)),
              case(lut, r(0xDEADBEEF), r(0x7FFFFFFF), k)]
CASES += [case(0x96, c(0x12345678), c(0x0F0F0F0F), c(0xFF00FF00)),
          case(0xE8, c(-1), WARP, f32(0x3F800000)),
          case(0x6A, c(TA), c(TB), c(TC))]
# Registers of the other types of the size.
for t in REGS[1:]:
    CASES += [case(0x96, r(0x01234567), r(0x89ABCDEF), r(0xDEADBEEF), regs=(t, t)),
              case(0xCA, r(0x01234567), r(0x89ABCDEF), r(0xDEADBEEF), regs=("b32", t)),
              case(0xCA, r(0x01234567), r(0x89ABCDEF), r(0xDEADBEEF), regs=(t, "b32"))]
# Guards, components of a vector register, and the destination as a source.
x, y, z = 0x01234567, 0x89ABCDEF, 0xCAFEF00D
for lut in (0x96, 0xE8):
    CASES += [case(lut, r(x), r(y), r(z), guard=True), case(lut, r(x), r(y), r(z), guard=False),
              case(lut, r(x), r(y), r(z), dst="comp"), case(lut, r(x), r(y), r(z), dst="first"),
              case(lut, c(x), c(y), c(z), dst="comp"), case(lut, c(x), c(y), c(z), dst="first"),
              case(lut, r(x), r(y), r(z), dst="comp", guard=True),
              case(lut, r(x), r(y), r(z), dst="comp", guard=False),
              case(lut, r(x), r(y), r(z), dst="first", guard=True),
              case(lut, r(x), r(y), r(z), dst="first", guard=False),
              case(lut, r(x), r(y), r(z), dst="same"), case(lut, r(x), r(y), r(z), dst="same", guard=True),
              case(lut, r(x), r(y), r(z), dst="same", guard=False)]
for t in ("u32", "s32", "f32"):
    CASES += [case(0x96, r(x), r(y), r(z), dst="comp", regs=(t, t)),
              case(0x96, r(x), r(y), r(z), dst="comp", guard=False, regs=(t, t))]

# `.BoolOp`. Constants where a predicate is read: those of `scripts/probes/pred-const.ptx`.
PRED = [0, 1, 2, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x100000001, 0x200000000,
        0x8000000000000000, -1, -0x100000000, 0xFFFFFFFF00000000]
# Sources and tables for which `d` is zero and for which it is not.
ZERO = (0x00, r(x), r(y), r(z))
NONZERO = [(0x96, r(x), r(y), r(z)), (0x80, r(TA), r(TB), r(TC)), (0x01, r(0), r(0), r(M32 - 1))]
for op in ("and", "or"):
    for (lut, a, b, cc) in [ZERO] + NONZERO:
        for q in (r(0), r(1)):
            for dst in ("reg", "bucket"):
                CASES.append(case(lut, a, b, cc, op=op, q=q, dst=dst))
        CASES += [case(lut, a, b, cc, op=op, q=("p", 0)), case(lut, a, b, cc, op=op, q=("p", 1))]
    # Each constant `q` where it decides `p`: with `.and` where d is not zero, with `.or`
    # where it is.
    lut, a, b, cc = NONZERO[0] if op == "and" else ZERO
    for k in PRED:
        CASES += [case(lut, a, b, cc, op=op, q=c(k)), case(lut, a, b, cc, op=op, q=c(k), dst="bucket")]
    CASES.append(case(lut, a, b, cc, op=op, q=WARP))
    # Under guards, with registers and with the bit bucket.
    for (lut, a, b, cc) in (ZERO, NONZERO[0]):
        for g in (True, False):
            for dst in ("reg", "bucket"):
                CASES.append(case(lut, a, b, cc, op=op, q=r(1), dst=dst, guard=g))
            CASES.append(case(lut, a, b, cc, op=op, q=r(0), dst="same", guard=g))
    # `d` a register of each type of the size, constants as sources, `d` one of the sources.
    for t in REGS[1:]:
        CASES.append(case(0xE8, r(x), r(y), r(z), op=op, q=r(1), regs=(t, t)))
    CASES += [case(0xFE, c(0), c(0), c(0), op=op, q=r(1)), case(0x96, c(-1), WARP, f32(0x3F800000), op=op, q=r(0)),
              case(0x96, r(x), r(y), r(z), op=op, q=r(0), dst="same")]

# name -> (what the device gives for d, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'lop3.b32 0x96 0x1234567 0x89abcdef 0xcafef00d to a component under a false guard': (0x11111111, "D1"),
    'lop3.b32 0xe8 0x1234567 0x89abcdef 0xcafef00d to a component under a false guard': (0x11111111, "D1"),
    'lop3.b32 0x96 0x1234567 0x89abcdef 0xcafef00d to a component under a false guard with registers .u32, .u32': (0x11111111, "D1"),
    'lop3.b32 0x96 0x1234567 0x89abcdef 0xcafef00d to a component under a false guard with registers .s32, .s32': (0x11111111, "D1"),
    'lop3.b32 0x96 0x1234567 0x89abcdef 0xcafef00d to a component under a false guard with registers .f32, .f32': (0x11111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: `d`, and `p` with `.BoolOp` or for
    a component the other component of its vector, which the instruction does not name."""
    types = sorted({t for k in cases for t in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %t; .reg .pred %p, %q, %pp, %pq;"]
    for t in types:
        lines.append(f" .reg .{t} %d_{t}, %x_{t}, %y_{t}, %z_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def load_pred(reg, v):
        body.append(f" ld.global.u32 %t, [%buf+{8 * len(mem)}]; setp.ne.u32 {reg}, %t, 0;")
        mem.append(v)

    for i, k in enumerate(cases):
        rd, rs = k["regs"]
        ops = []
        for reg, o in ((f"%x_{rs}", k["a"]), (f"%y_{rs}", k["b"]), (f"%z_{rs}", k["c"])):
            if o[0] == "reg":
                body.append(f" ld.global.b32 {reg}, [%buf+{8 * len(mem)}];")
                mem.append(o[1])
                ops.append(reg)
            else:
                ops.append(text(o))
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": f"%x_{rs}", "bucket": "_"}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %v_{rd}.{other}, {FIRST};")
        if k["dst"] in ("reg", "comp", "first"):
            body.append(f" mov.b32 {dst}, {before(k)};")
        if k["op"]:
            q = k["q"]
            if q[0] == "p":
                load_pred("%pp", q[1])
                qop = "%pp"
            else:
                load_pred("%pp", p_before(k))
                if q[0] == "reg":
                    load_pred("%pq", q[1])
                    qop = "%pq"
                else:
                    qop = text(q)
            body.append(f" {guard}lop3.{k['op']}.b32 {dst}|%pp, {', '.join(ops)}, {k['lut_text']}, {qop};")
            body.append(f" selp.u32 %t, 1, 0, %pp; st.global.u32 [%buf+OUT+{16 * i + 8}], %t;")
        else:
            body.append(f" {guard}lop3.b32 {dst}, {', '.join(ops)}, {k['lut_text']};")
        if k["dst"] != "bucket":
            body.append(f" mov.b32 %d_{rd}, {dst}; st.global.b32 [%buf+OUT+{16 * i}], %d_{rd};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %d_{rd}, %v_{rd}.{other}; st.global.b32 [%buf+OUT+{16 * i + 8}], %d_{rd};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: `d`, and `p` or the other component."""
    src, image = os.path.join(TMP, "lop3.ptx"), os.path.join(TMP, "lop3.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v & (2**64 - 1)) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, k in enumerate(cases):
        d, second = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((None if k["dst"] == "bucket" else d & M32, second & M32))
    return got


def observe(opt="-O0"):
    """Every case with what the device gives: `d` (None for the bit bucket), and the second
    value read back: `p`, or the other component of the vector register."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    return list(zip(CASES, run(CASES, runner, opt)))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail, used, seen_names = 0, set(), set()
    for k, (d, second) in observe(opt):
        n = name(k)
        want_d, want_p = spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        # The second value: `p` with `.BoolOp`; the other component, which keeps its value,
        # where the destination is a component; nothing to compare otherwise.
        if k["op"]:
            second_ok, second_want = second == want_p, want_p
        elif k["dst"] in ("comp", "first"):
            second_ok, second_want = second == FIRST, FIRST
        else:
            second_ok, second_want = True, None
        d_ok = d == want_d
        fmt = lambda v: "-" if v is None else f"{v:#x}"
        if "--record" in sys.argv:
            mark = "" if d_ok and second_ok else "   <-- differs"
            print(f"    {n!r}: d {fmt(d)}, second {fmt(second)};   the section gives d {fmt(want_d)}, "
                  f"second {fmt(second_want)}{mark}")
        elif n in DEVIATES:
            used.add(n)
            seen, entry = DEVIATES[n]
            # `d` is what was recorded, and the second value is what the section gives: a
            # deviation is the one that was seen, and no more.
            if d == seen and d != want_d and second_ok:
                print(f"ok    {n}   (the device gives d {fmt(d)}, the section {fmt(want_d)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives d {fmt(d)}, second {fmt(second)}; recorded was d "
                      f"{fmt(seen)}; the section gives d {fmt(want_d)}, second {fmt(second_want)}")
                fail = 1
        elif d_ok and second_ok:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives d {fmt(d)}, second {fmt(second)}; the section gives "
                  f"d {fmt(want_d)}, second {fmt(second_want)}")
            fail = 1
    if "--record" not in sys.argv:
        for n in sorted(set(DEVIATES) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
