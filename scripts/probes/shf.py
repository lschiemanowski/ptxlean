#!/usr/bin/env python3
"""`shf` on the device (PTX ISA 9.7.9.7).

"Shift the 64-bit value formed by concatenating operands a and b left or right by the
amount specified by the unsigned 32-bit value in c. Operand b holds bits 63:32 and operand
a holds bits 31:0 of the 64-bit source value. The source is shifted left or right by the
clamped or wrapped value in c. For shf.l, the most-significant 32-bits of the result are
written into d; for shf.r, the least-significant 32-bits of the result are written into
d." The semantics of the section, in code:

    u32  n = (.mode == .clamp) ? min(c, 32) : c & 0x1f;
    shf.l:  u32  d = (b << n)      | (a >> (32-n));
    shf.r:  u32  d = (b << (32-n)) | (a >> n);

A shift of a 32-bit value by 32 is read as giving 0: the description says the result is
the upper or the lower half of the 64-bit concatenation shifted, and with `n` = 0 or 32
that is `a` or `b` (`spec` below computes both readings and asserts that they agree).

This runs `shf` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the spec and not from the model. What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/ShfVectors.lean`
(`scripts/probes/shf-vectors.py`), where the model's value is checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* the edges of the shift amount, in both directions and both modes: 0, 1, 15, 16, 31,
  32, 33, 48, 63, 64, 65, 256, 287, 0x7FFFFFFF, 0x80000000, 0x80000020, 0xFFFFFFE0 and
  0xFFFFFFFF, from a register and as a constant, for several pairs of sources;
* the shift amount as a constant that is not of 32 bits: negative ones, ones with bits
  above bit 31 (an integer constant "is converted to the appropriate size based on the
  data or instruction type at its use", 4.5.1), and `WARP_SZ`;
* `a` and `b` as constants: integers, negative ones, ones wider than 32 bits, and the bits
  of a single (`0f...`); all three sources constants;
* registers of every type `ptxas` takes: `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2` as
  `d`, `a` and `b`; `.b32`, `.u32` and `.s32` as `c`;
* a rotate, the same register as `a` and `b` ("use funnel shift to perform 32-bit left or
  right rotate by supplying the same value for source arguments a and b"), and the
  destination as each of the sources;
* a component of a vector register as `a`, `b` and `c`;
* a guard that holds and one that does not, and a component of a vector register as
  destination, with a guard and without: under a guard that is false the device leaves
  the value of the first component in the second (`docs/deviations.md`, D1), for `shf` as
  for `mov`, `add`, `sub` and `and`.

A register operand is loaded from memory, so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-07, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  shf.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  shf.py --record   print what the device gives beside what the section says
  shf.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
M32 = 2**32 - 1

# The types of the registers `ptxas` takes: for `d`, `a` and `b` every 32-bit type but a
# predicate; for `c`, the shift amount, the integer ones.
DATA_REGS = ["b32", "u32", "s32", "f32", "f16x2"]
AMOUNT_REGS = ["b32", "u32", "s32"]


def r(v): return ("reg", v)
def k(v): return ("int", v)          # an integer constant, written in decimal
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(left, clamp, a, b, c, dst="reg", guard=None, regs=None, comp=None):
    """One instruction: `shf.{l,r}.{clamp,wrap}.b32 dst, a, b, c`. `dst` is a register
    (`reg`), the second component of a `.v2` register (`comp`), its first component
    (`first`), or the register of a source (`same-a`, `same-b`, `same-c`). `a` and `b`
    may be one register (`b` is `"a"`). `guard` is None, True (a guard that holds) or
    False (one that does not). `regs` are the types of the registers of `dst`, `a`, `b`
    and `c`. `comp` names the sources that are read from a component of a `.v4 .b32`
    register instead."""
    return {"left": left, "clamp": clamp, "a": a, "b": b, "c": c, "dst": dst, "guard": guard,
            "regs": regs or ("b32",) * 4, "comp": comp or ()}


def bits(o):
    """The operand as the instruction reads it, by the spec: 32 bits."""
    kind, v = o
    if kind in ("reg", "int", "warp"):
        # 4.5.1: an integer constant is "converted to the appropriate size".
        return v & M32
    assert kind == "f32"
    return v


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ", "f32": lambda: f"0f{v:08X}"}[kind]()


def sources(c):
    """The bits of `a`, `b` and `c`."""
    a = bits(c["a"])
    b = a if c["b"] == "a" else bits(c["b"])
    return a, b, bits(c["c"])


def name(c):
    a, b, n = sources(c)
    fmt = lambda o, x: f"{x:#x}" if o == "a" or o[0] == "reg" else f"const {text(o)}"
    ops = f"a={fmt(c['a'], a)} b={'a' if c['b'] == 'a' else fmt(c['b'], b)} c={fmt(c['c'], n)}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same-a": " to a", "same-b": " to b", "same-c": " to c"}[c["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[c["guard"]]
    types = "" if c["regs"] == ("b32",) * 4 else " with registers " + ", ".join("." + x for x in c["regs"])
    comps = "" if not c["comp"] else " with " + ", ".join(c["comp"]) + " from a component"
    mode = "clamp" if c["clamp"] else "wrap"
    return f"shf.{'l' if c['left'] else 'r'}.{mode}.b32 {ops}{where}{g}{types}{comps}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A, 0x11111111


def before(c):
    """What the destination holds before the instruction."""
    a, b, n = sources(c)
    return {"same-a": a, "same-b": b, "same-c": n}.get(c["dst"], BEFORE)


def spec(c):
    """The result the section gives, as the bits of the destination."""
    if c["guard"] is False:
        return before(c)
    a, b, amount = sources(c)
    n = min(amount, 32) if c["clamp"] else amount & 0x1F
    # The code of the section, a shift by 32 of a 32-bit value giving 0.
    if c["left"]:
        code = ((b << n) & M32) | (a >> (32 - n))
    else:
        code = ((b << (32 - n)) & M32) | (a >> n)
    # The description: the 64-bit value `b:a` shifted, its upper or its lower half.
    x = (b << 32) | a
    told = ((x << n) >> 32) & M32 if c["left"] else (x >> n) & M32
    assert code == told, name(c)
    return code


AMOUNTS = [0, 1, 15, 16, 31, 32, 33, 48, 63, 64, 65, 256, 287, 0x7FFFFFFF, 0x80000000,
           0x80000020, 0xFFFFFFE0, 0xFFFFFFFF]
PAIRS = [(0x01234567, 0x89ABCDEF), (0xDEADBEEF, 0xCAFEF00D), (0xFFFFFFFF, 0),
         (0, 0xFFFFFFFF), (0x80000001, 0x80000001)]
DIRS = [(left, clamp) for left in (True, False) for clamp in (True, False)]

CASES = []
for left, clamp in DIRS:
    for a, b in PAIRS:
        for n in AMOUNTS:
            CASES.append(case(left, clamp, r(a), r(b), r(n)))
    a, b = PAIRS[0]
    for n in AMOUNTS:
        CASES.append(case(left, clamp, r(a), r(b), k(n)))
    # The shift amount as a constant that is not of 32 bits.
    for n in [-1, -31, -32, -33, 2**32, 2**32 + 33, 2**32 + 16, 2**64 - 1, 2**63 + 17]:
        CASES.append(case(left, clamp, r(a), r(b), k(n)))
    CASES.append(case(left, clamp, r(a), r(b), WARP))
    # `a` and `b` as constants.
    for x, y in [(k(0x01234567), r(b)), (r(a), k(0x89ABCDEF)), (k(-1), r(b)), (r(a), k(-2)),
                 (k(2**32 + 5), r(b)), (r(a), k(2**40 + 0x1234)), (f32(0x3F800000), r(b)),
                 (r(a), f32(0xBF800000)), (f32(0x7FC00000), f32(0x80000000)),
                 (k(0xDEADBEEF), k(0xCAFEF00D))]:
        for n in (r(4), r(36)):
            CASES.append(case(left, clamp, x, y, n))
    for n in (0, 8, 32, 40):
        CASES.append(case(left, clamp, k(0xDEADBEEF), k(0xCAFEF00D), k(n)))
    # Registers of the other types.
    for t in DATA_REGS[1:]:
        CASES += [case(left, clamp, r(a), r(b), r(12), regs=(t, t, t, "b32")),
                  case(left, clamp, r(a), r(b), r(12), regs=(t, "b32", "b32", "b32")),
                  case(left, clamp, r(a), r(b), r(12), regs=("b32", t, "b32", "b32")),
                  case(left, clamp, r(a), r(b), r(12), regs=("b32", "b32", t, "b32"))]
    for t in AMOUNT_REGS[1:]:
        for n in (12, 0xFFFFFFE1):
            CASES.append(case(left, clamp, r(a), r(b), r(n), regs=("b32", "b32", "b32", t)))
    CASES.append(case(left, clamp, r(a), r(b), r(0x80000003), regs=("f32", "f16x2", "s32", "s32")))
    # A rotate: one register as `a` and `b`.
    for n in (0, 1, 13, 31, 32, 33, 0xFFFFFFFF):
        CASES.append(case(left, clamp, r(0x80000001), "a", r(n)))
    CASES.append(case(left, clamp, r(0xF000000F), "a", k(4)))
    # The destination as a source, and the sources from components.
    a, b = PAIRS[1]
    for dst in ("same-a", "same-b", "same-c"):
        CASES += [case(left, clamp, r(a), r(b), r(9), dst=dst),
                  case(left, clamp, r(a), r(b), r(9), dst=dst, guard=True),
                  case(left, clamp, r(a), r(b), r(9), dst=dst, guard=False)]
    CASES += [case(left, clamp, r(a), r(b), r(33), comp=("a", "b", "c")),
              case(left, clamp, r(a), r(b), r(7), comp=("c",))]
    # Guards, and components of a vector register as destination.
    CASES += [case(left, clamp, r(a), r(b), r(20), guard=True),
              case(left, clamp, r(a), r(b), r(20), guard=False),
              case(left, clamp, r(a), r(b), r(20), dst="comp"),
              case(left, clamp, r(a), r(b), r(20), dst="first"),
              case(left, clamp, r(a), r(b), r(20), dst="comp", guard=True),
              case(left, clamp, r(a), r(b), r(20), dst="comp", guard=False),
              case(left, clamp, r(a), r(b), r(20), dst="first", guard=True),
              case(left, clamp, r(a), r(b), r(20), dst="first", guard=False)]
    for t in ("u32", "s32", "f32"):
        CASES += [case(left, clamp, r(a), r(b), r(20), dst="comp", regs=(t, "b32", "b32", "b32")),
                  case(left, clamp, r(a), r(b), r(20), dst="comp", guard=False,
                       regs=(t, "b32", "b32", "b32"))]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'shf.l.clamp.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard': (0x11111111, "D1"),
    'shf.l.clamp.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .u32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.l.clamp.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .s32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.l.clamp.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .f32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.l.wrap.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard': (0x11111111, "D1"),
    'shf.l.wrap.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .u32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.l.wrap.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .s32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.l.wrap.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .f32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.r.clamp.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard': (0x11111111, "D1"),
    'shf.r.clamp.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .u32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.r.clamp.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .s32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.r.clamp.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .f32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.r.wrap.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard': (0x11111111, "D1"),
    'shf.r.wrap.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .u32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.r.wrap.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .s32, .b32, .b32, .b32': (0x11111111, "D1"),
    'shf.r.wrap.b32 a=0xdeadbeef b=0xcafef00d c=0x14 to a component under a false guard with registers .f32, .b32, .b32, .b32': (0x11111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector, which the instruction does not name."""
    types = sorted({x for c in cases for x in c["regs"]})
    vecs = sorted({c["regs"][0] for c in cases if c["dst"] in ("comp", "first")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .b32 %t; .reg .pred %p, %q; .reg .v4 .b32 %s;"]
    for t in types:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %c_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []
    for i, c in enumerate(cases):
        rd, ra, rb, rc = c["regs"]
        ops = []
        for slot, (o, t, x) in enumerate([(c["a"], ra, "a"), (c["b"], rb, "b"), (c["c"], rc, "c")]):
            if o == "a":
                ops.append(ops[0])
            elif o[0] != "reg":
                ops.append(text(o))
            else:
                if x in c["comp"]:
                    # A component is loaded through a scalar register: `ptxas -O0` makes a
                    # load straight into components of a `.v4` register with a memory
                    # descriptor that changes from one assembly to the next, and the
                    # load then at times stops the kernel ("an illegal instruction was
                    # encountered"; seen 2026-12-07, CUDA 13.2, for `ld`, not `shf`).
                    reg = f"%s.{'xyz'[slot]}"
                    body.append(f" ld.global.b32 %t, [%buf+{8 * len(mem)}]; mov.b32 {reg}, %t;")
                else:
                    reg = f"%{x}_{t}"
                    body.append(f" ld.global.b32 {reg}, [%buf+{8 * len(mem)}];")
                mem.append(o[1])
                ops.append(reg)
        guard = {None: "", True: "@%p ", False: "@%q "}[c["guard"]]
        written, other = ("x", "y") if c["dst"] == "first" else ("y", "x")
        same = {"same-a": 0, "same-b": 1, "same-c": 2}
        if c["dst"] in same:
            dst = ops[same[c["dst"]]]
            assert dst.startswith("%")
        else:
            dst = {"reg": f"%d_{rd}"}.get(c["dst"], f"%v_{rd}.{written}")
        if c["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %v_{rd}.{other}, {FIRST};")
        if c["dst"] not in same:
            body.append(f" mov.b32 {dst}, {before(c)};")
        mode = "clamp" if c["clamp"] else "wrap"
        body.append(f" {guard}shf.{'l' if c['left'] else 'r'}.{mode}.b32 {dst}, {', '.join(ops)};")
        body.append(f" st.global.b32 [%buf+OUT+{16 * i}], {dst};")
        if c["dst"] in ("comp", "first"):
            body.append(f" st.global.b32 [%buf+OUT+{16 * i + 8}], %v_{rd}.{other};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "shf.ptx"), os.path.join(TMP, "shf.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    done = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                          capture_output=True, text=True)
    if done.returncode != 0:
        # The runner says on stderr which call of the driver failed: show it.
        sys.exit(f"FAIL  kernelrun exited with {done.returncode}: {done.stderr.strip()}")
    res = done.stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, c in enumerate(cases):
        d, other = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((d & M32, other & M32))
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
    for c, (d, other) in observe(opt):
        n, want = name(c), spec(c)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        kept = c["dst"] not in ("comp", "first") or other == FIRST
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
