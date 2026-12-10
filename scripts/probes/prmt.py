#!/usr/bin/env python3
"""`prmt` on the device (PTX ISA 9.7.10.7).

```
prmt.b32{.mode}  d, a, b, c;

.mode = { .f4e, .b4e, .rc8, .ecl, .ecr, .rc16 };
```

"Pick four arbitrary bytes from two 32-bit registers, and reassemble them into a 32-bit
destination register." The bytes are numbered `{b, a} = {{b7, b6, b5, b4}, {b3, b2, b1,
b0}}`. In the generic form `c[15:0]` holds four 4-bit selection values, `c[4i+3:4i]` for
`d.b[i]`: the 3 lsbs pick the source byte, the msb copies it (0) or replicates its sign (1).
With a mode `c[1:0]` picks a row of the mode's table, and the byte is copied.

This runs `prmt` on the local GPU and compares every result with what the section says,
computed here (`spec`) from the Description and the two tables, and not from the model. The
module is assembled by `ptxas -O0`, which is the toolchain the model is of; `-O3` runs the
same cases with the optimizer of the assembler on, which is not the model's.

**The section contradicts itself** for the modes: its semantics block calls
`ReadByte( mode, ctl[i], tmp64 )` with `ctl[0] = ctl[1] = ctl[2] = ctl[3] = c & 0x3`, the
same arguments for the four bytes of `d`, so whatever `ReadByte` is (the section does not
define it), the four bytes are the same; the tables give them different sources in 18 of
their 24 rows. The device follows the tables; `spec` is the tables, and the probe counts
the rows in which the device gives four bytes that are not all the same (`block`).

Two parts:

* **the sweeps**: one kernel, one thread, a loop over `i` from 0 to 65535 for each sweep,
  `c` computed in a register from `i` and `a`, `b` loaded from memory, so that the
  assembler knows none of them. The pairs of sources, whose eight bytes are all different
  and of both signs (the top bit of `b1`, `b3`, `b5`, `b7` is set in the first, of `b0`,
  `b2`, `b4`, `b6` in the second, which also has `0x7f` and `0x80`):
  `P1` = (`0xe57c9a12`, `0xf64db831`) and `P2` = (`0x6b8e05c3`, `0x7f8029a7`). The sweeps:
  the generic form with `c = i`, every value of `c[15:0]`, on `P1` and on `P2`; the
  generic form with `c = i | (i ^ 0xffff) << 16` on `P1`, so that every bit of `c[31:16]`
  is set in half of the values and clear in the other half; each mode with `c = i` and with
  `c = i | (i ^ 0xffff) << 16` on `P1`, and with `c = i` on `P2`: every value of
  `c[15:0]`, so each of the four values of `c[1:0]` 16,384 times with the bits above it
  clear and set: 21 sweeps of 65,536 results, 1,376,256 in all;
* **the cases**: one instruction each (`case`), in one kernel run by one thread; their list
  is below (`CASES`) and its length is printed at the end. A register operand is loaded
  from memory, and a component through a scalar register and a `mov`, so that the
  assembler does not know its value. They have: `c` values with the selection values at
  the edges (copy and sign of each byte, `0x3210`, `0x7654`, `0xffff`, `0x8888`) and with
  bits above them set, with each mode and each value of `c[1:0]` with bits above it (`4`,
  `0xfffffffc`, `0x80000000`, `0x12345678`); every operand kind as `a`, `b` and `c` in each
  of the eight combinations of a register and a constant, with and without a mode:
  registers of `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2`, components of `.v2` and `.v4`
  registers of `.u32`, `.s32`, `.b32` and `.f32` (each component), integer constants
  (negative ones, ones with bits above 32), the bits of a single (`0f...`), `WARP_SZ`;
  `a`, `b` or `c` in an `.f32` register that `add.f32` wrote; the destination a register
  of each of those types, a component (the first and the second of a `.v2`), and each
  source; one register as `a` and `b`, as `a` and `c`; guards that hold and that do not,
  with a register and with a component as destination (D1); 600 random cases from a fixed
  seed, `a`, `b` and `c` registers.

**Where the device does not do what the section says**, the case is in `DEVIATES` with
what was observed and the entry of `docs/deviations.md`; such a case is `ok` while the
device gives what was recorded, and fails when a later toolkit changes it.
`DEVIATES_O3` lists what differs with the optimizer of the assembler on only (outside the
model); `-O3` compares with both lists.

  prmt.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  prmt.py --record   print what the device gives beside what the section says, for the cases
  prmt.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
M32 = 0xFFFFFFFF

MODES = ["f4e", "b4e", "rc8", "ecl", "ecr", "rc16"]
# The tables of the section: for `c[1:0]` = 0 to 3, the source bytes of d.b3, d.b2, d.b1, d.b0.
TABLE = {
    "f4e":  [[3, 2, 1, 0], [4, 3, 2, 1], [5, 4, 3, 2], [6, 5, 4, 3]],
    "b4e":  [[5, 6, 7, 0], [6, 7, 0, 1], [7, 0, 1, 2], [0, 1, 2, 3]],
    "rc8":  [[0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 3, 3]],
    "ecl":  [[3, 2, 1, 0], [3, 2, 1, 1], [3, 2, 2, 2], [3, 3, 3, 3]],
    "ecr":  [[0, 0, 0, 0], [1, 1, 1, 0], [2, 2, 1, 0], [3, 2, 1, 0]],
    "rc16": [[1, 0, 1, 0], [3, 2, 3, 2], [1, 0, 1, 0], [3, 2, 3, 2]],
}
P1 = (0xE57C9A12, 0xF64DB831)
P2 = (0x6B8E05C3, 0x7F8029A7)


def spec(mode, a, b, c):
    """What the section gives: `tmp64 = (b<<32) | a`, and each byte of `d` from the
    Description (generic form) or from the table of the mode."""
    tmp64 = (b << 32) | a
    byte = lambda k: (tmp64 >> (8 * k)) & 0xFF
    d = 0
    for i in range(4):
        if mode is None:
            ctl = (c >> (4 * i)) & 0xF
            x = byte(ctl & 7)
            if ctl & 8:
                x = 0xFF if x & 0x80 else 0
        else:
            x = byte(TABLE[mode][c & 3][3 - i])
        d |= x << (8 * i)
    return d


# The sweeps: (mode, pair, upper), with `c = i` or, with `upper`, `c = i | (i ^ 0xffff) << 16`.
SWEEPS = [(None, P1, False), (None, P2, False), (None, P1, True)]
for m in MODES:
    SWEEPS += [(m, P1, False), (m, P1, True), (m, P2, False)]
N = 65536


def c_of(upper, i):
    return i | ((i ^ 0xFFFF) << 16) if upper else i


def sweep_kernel():
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf, %o, %off; .reg .b32 %a, %b, %c, %d, %i, %t; .reg .pred %p;",
             " ld.param.u64 %buf, [pbuf];"]
    for s, (mode, pair, upper) in enumerate(SWEEPS):
        pi = 0 if pair == P1 else 1
        mod = "" if mode is None else "." + mode
        lines += [f" ld.global.b32 %a, [%buf+{8 * pi}];", f" ld.global.b32 %b, [%buf+{8 * pi + 4}];",
                  " mov.b32 %i, 0;", f"L{s}:"]
        if upper:
            lines += [" xor.b32 %t, %i, 0xffff;", " shl.b32 %t, %t, 16;", " or.b32 %c, %t, %i;"]
        else:
            lines += [" mov.b32 %c, %i;"]
        lines += [f" prmt.b32{mod} %d, %a, %b, %c;",
                  " cvt.u64.u32 %off, %i;", f" mad.lo.u64 %o, %off, 4, {16 + 4 * N * s};",
                  " add.u64 %o, %o, %buf;", " st.global.b32 [%o], %d;",
                  " add.u32 %i, %i, 1;", f" setp.lt.u32 %p, %i, {N};", f" @%p bra L{s};"]
    lines += [" ret;", "}"]
    return "\n".join(lines) + "\n"


# --- The cases -----------------------------------------------------------------------------

def r(v, t="b32"): return ("reg", v & M32, t)              # a register of type `t`
def comp(v, n, k, t="u32"): return ("comp", v & M32, n, k, t)  # component `k` of a `.vn .t`
def c(v): return ("int", v)                                 # an integer constant
def f32(bits): return ("f32", bits)                         # `0fXXXXXXXX`
WARP = ("warp", 32)                                         # `WARP_SZ`
def fl(v): return ("fl", v & M32)                            # an `.f32` register `add.f32` wrote

SOURCES = ("a", "b", "c")


def case(mode, a, b, cc, dst=("reg", "b32"), guard=None):
    """`prmt.b32{.mode} d, a, b, c`. A source may name an earlier one (`"a"`, `"b"`), whose
    register it is. `dst` is `("reg", t)`, `("comp", k)` (component `k` of a `.v2 .b32`),
    or `("src", which)`. `guard` is None, True (holds) or False (does not)."""
    return {"mode": mode, "a": a, "b": b, "c": cc, "dst": dst, "guard": guard}


def bits(o):
    kind = o[0]
    if kind in ("reg", "comp", "fl"):
        return o[1]
    if kind == "warp":
        return 32
    return o[1] & M32  # 4.5.1: an integer constant is cut to the size; `0f` is its bits


def value_of(k, which):
    o = k[which]
    while isinstance(o, str):
        o = k[o]
    return bits(o)


def text(o):
    kind = o[0]
    if kind == "int":
        return str(o[1])
    if kind == "f32":
        return f"0f{o[1]:08X}"
    assert kind == "warp"
    return "WARP_SZ"


def name(k):
    def op(which):
        o = k[which]
        if isinstance(o, str):
            return o
        if o[0] == "reg":
            return f"{o[1]:#x}" + ("" if o[2] == "b32" else f" in a .{o[2]}")
        if o[0] == "comp":
            return f"{o[1]:#x} in .{o[3]} of a .v{o[2]} .{o[4]}"
        if o[0] == "fl":
            return f"{o[1]:#x} in an .f32 add.f32 wrote"
        return f"const {text(o)}"
    dst = k["dst"]
    where = {"reg": "" if dst[-1] == "b32" else f" to a .{dst[-1]}",
             "comp": f" to component .{dst[-1]}", "src": f" to {dst[-1]}"}[dst[0]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    mod = "" if k["mode"] is None else "." + k["mode"]
    return f"prmt.b32{mod} a={op('a')} b={op('b')} c={op('c')}{where}{g}"


BEFORE, OTHER = 0x0D0C0B0A, 0x11111111


def before(k):
    if k["dst"][0] == "src":
        return value_of(k, k["dst"][1])
    return BEFORE


def want(k):
    if k["guard"] is False:
        return before(k)
    return spec(k["mode"], value_of(k, "a"), value_of(k, "b"), value_of(k, "c"))


def defined(k):
    """The model defines the form: not a component as destination under a guard (D1)."""
    return not (k["dst"][0] == "comp" and k["guard"] is not None)


A1, B1 = P1
CASES = []
# Selection values at the edges, with and without bits above c[15:0].
GENERIC_C = [0x3210, 0x7654, 0x0000, 0x7777, 0x4567, 0x0123, 0xFFFF, 0x8888, 0xBA98, 0xFEDC,
             0x89AB, 0xCDEF, 0x0F1E, 0x2D3C, 0x4B5A, 0x6978, 0xFFFF3210, 0x80007654, 0x12348888,
             0xFFFFFFFF, 0x00010000, 0xA5A5BA98]
for pa, pb in (P1, P2):
    for cv in GENERIC_C:
        CASES.append(case(None, r(pa), r(pb), r(cv)))
MODE_C = [0, 1, 2, 3, 4, 5, 6, 7, 0xFFFFFFFC, 0xFFFFFFFD, 0xFFFFFFFE, 0xFFFFFFFF, 0x80000000,
          0x80000003, 0x12345678, 0x3210]
for m in MODES:
    for pa, pb in (P1, P2):
        for cv in MODE_C:
            CASES.append(case(m, r(pa), r(pb), r(cv)))
# Constants as sources, in each combination; the selectors as constants with every mode.
CONSTS_AB = [c(0x11223344), c(-1), c(-0x7F), c(0x1F2E3D4C5B), f32(0xBF800000), WARP, c(0)]
CONSTS_C = [c(0x3210), c(0x8BA9), c(-2), c(0x100004567), f32(0x3F807654), WARP, c(0xC0)]
for mode in [None] + MODES:
    for cc in ([r(0x6745)] + CONSTS_C if mode is None else [r(2)] + [c(s) for s in range(4)] +
               [c(0xFFFFFFFD), c(-4), c(0x100000001), WARP, f32(0x3F800002)]):
        for a in (r(A1), CONSTS_AB[0], CONSTS_AB[1], WARP):
            for b in (r(B1), CONSTS_AB[3], CONSTS_AB[4], WARP):
                CASES.append(case(mode, a, b, cc))
for a in CONSTS_AB:
    for b in CONSTS_AB:
        CASES.append(case(None, a, b, c(0x7531)))
        CASES.append(case(None, a, b, c(0xFC9D)))
# Registers of the 32-bit types, as each operand.
for t in ("u32", "s32", "f32", "f16x2"):
    for mode in (None, "f4e", "rc16"):
        cv = 0xB3E1 if mode is None else 0x2
        CASES += [case(mode, r(A1, t), r(B1), r(cv)), case(mode, r(A1), r(B1, t), r(cv)),
                  case(mode, r(A1), r(B1), r(cv, t)), case(mode, r(A1, t), r(B1, t), r(cv, t), ("reg", t)),
                  case(mode, r(A1), r(B1), r(cv), ("reg", t))]
# Components of vector registers, as each source.
for t in ("u32", "s32", "b32", "f32"):
    for n, ks in ((2, "xy"), (4, "xyzw")):
        for kk in ks:
            for mode in (None, "b4e"):
                cv = 0x9F1C if mode is None else 0xFFFFFFFE
                CASES += [case(mode, comp(A1, n, kk, t), r(B1), r(cv)),
                          case(mode, r(A1), comp(B1, n, kk, t), r(cv)),
                          case(mode, r(A1), r(B1), comp(cv, n, kk, t))]
# A register that add.f32 wrote.
for mode, cv in ((None, 0x40A0E3C1), ("ecl", 0x3F800001)):
    CASES += [case(mode, fl(0x40490FDB), r(B1), r(cv)), case(mode, r(A1), fl(0xC2F6E979), r(cv)),
              case(mode, r(A1), r(B1), fl(cv))]
# The destination: a component, each source; one register as two sources.
for mode, cv in ((None, 0x5E72), ("ecr", 1), ("rc8", 3)):
    CASES += [case(mode, r(A1), r(B1), r(cv), ("comp", "x")), case(mode, r(A1), r(B1), r(cv), ("comp", "y")),
              case(mode, r(A1), r(B1), r(cv), ("src", "a")), case(mode, r(A1), r(B1), r(cv), ("src", "b")),
              case(mode, r(A1), r(B1), r(cv), ("src", "c")), case(mode, r(A1), "a", r(cv)),
              case(mode, r(cv), r(B1), "a")]
# Guards.
for mode, cv in ((None, 0x1B6F), ("f4e", 3), ("b4e", 0xFFFFFFFD)):
    for g in (True, False):
        for dst in (("reg", "b32"), ("comp", "x"), ("comp", "y"), ("src", "a"), ("src", "c")):
            CASES.append(case(mode, r(A1), r(B1), r(cv), dst, g))
# Random operands.
rng = random.Random(97107)
for _ in range(600):
    mode = rng.choice([None, None, None] + MODES)
    CASES.append(case(mode, r(rng.getrandbits(32)), r(rng.getrandbits(32)), r(rng.getrandbits(32))))
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md), at -O0
# (2026-12-10, RTX 5090, CUDA 13.2). Under a guard that does not hold, the second component
# of a `.v2` register gets the value of the first; the first keeps its value. The model
# refuses every guarded write to a component (D1).
DEVIATES = {
    'prmt.b32 a=0xe57c9a12 b=0xf64db831 c=0x1b6f to component .y under a false guard': (0x11111111, "D1"),
    'prmt.b32.f4e a=0xe57c9a12 b=0xf64db831 c=0x3 to component .y under a false guard': (0x11111111, "D1"),
    'prmt.b32.b4e a=0xe57c9a12 b=0xf64db831 c=0xfffffffd to component .y under a false guard': (0x11111111, "D1"),
}
# The same, with the optimizer of the assembler on only (`prmt.py -O3`).
DEVIATES_O3 = {
}


def case_kernel(cases):
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o;",
             " .reg .v2 .b32 %vd;"]
    for t in ("b32", "u32", "s32", "f32", "f16x2"):
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %c_{t};")
    for t in ("u32", "s32", "b32", "f32"):
        lines.append(f" .reg .v2 .{t} %v2a_{t}, %v2b_{t}, %v2c_{t};")
        lines.append(f" .reg .v4 .{t} %v4a_{t}, %v4b_{t}, %v4c_{t};")
    lines.append(" .reg .f32 %fa, %fb, %fc;")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(which, o):
        kind = o[0]
        if kind in ("int", "f32", "warp"):
            return text(o)
        if kind == "reg":
            reg = f"%{which}_{o[2]}"
            body.append(f" ld.global.b32 {reg}, [%buf+{slot(o[1])}];")
            return reg
        if kind == "fl":
            reg = f"%f{which}"
            body.append(f" ld.global.f32 {reg}, [%buf+{slot(o[1])}]; add.f32 {reg}, {reg}, 0f00000000;")
            return reg
        _, v, n, kk, t = o
        reg, vec = f"%{which}_{t}", f"%v{n}{which}_{t}"
        body.append(f" ld.global.b32 {reg}, [%buf+{slot(v)}];")
        body.append(" " + " ".join(f"mov.b32 {vec}.{x}, 0x55;" for x in "xyzw"[:n] if x != kk) +
                    f" mov.b32 {vec}.{kk}, {reg};")
        return f"{vec}.{kk}"

    for i, k in enumerate(cases):
        ops = {}
        for which in SOURCES:
            o = k[which]
            ops[which] = ops[o] if isinstance(o, str) else source(which, o)
        dst = k["dst"]
        if dst[0] == "reg":
            d = f"%d_{dst[1]}"
            body.append(f" mov.b32 {d}, {BEFORE};")
        elif dst[0] == "comp":
            other = "y" if dst[1] == "x" else "x"
            d = f"%vd.{dst[1]}"
            body.append(f" mov.b32 %vd.{other}, {OTHER}; mov.b32 {d}, {BEFORE};")
        else:
            d = ops[dst[1]]
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        mod = "" if k["mode"] is None else "." + k["mode"]
        body.append(f" {guard}prmt.b32{mod} {d}, {ops['a']}, {ops['b']}, {ops['c']};")
        body.append(f" mov.b32 %o, {d}; st.global.b32 [%buf+OUT+{8 * i}], %o;")
        if dst[0] == "comp":
            other = "y" if dst[1] == "x" else "x"
            body.append(f" mov.b32 %o, %vd.{other}; st.global.b32 [%buf+OUT+{8 * i + 4}], %o;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def launch(runner, code, hexin, size, opt, tag):
    src, image = os.path.join(TMP, f"{tag}.ptx"), os.path.join(TMP, f"{tag}.o")
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    return bytes.fromhex("".join(res.split()))


def build_runner():
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    return runner


def observe_sweeps(runner, opt="-O0"):
    """For each sweep, the 65,536 results."""
    hexin = struct.pack("<IIII", *P1, *P2).hex()
    data = launch(runner, sweep_kernel(), hexin, 16 + 4 * N * len(SWEEPS), opt, "sweep")
    return [struct.unpack_from(f"<{N}I", data, 16 + 4 * N * s) for s in range(len(SWEEPS))]


def observe_cases(runner, opt="-O0"):
    """Each case with what the device gives: the destination, and the other component."""
    code, mem, out = case_kernel(CASES)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    data = launch(runner, code, hexin, out + 8 * len(CASES), opt, "cases")
    return [(k, struct.unpack_from("<II", data, out + 8 * i)) for i, k in enumerate(CASES)]


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
    runner = build_runner()
    fail = 0
    # The sweeps.
    block = 0
    for (mode, pair, upper), got in zip(SWEEPS, observe_sweeps(runner, opt)):
        bad = [(c_of(upper, i), d) for i, d in enumerate(got) if d != spec(mode, *pair, c_of(upper, i))]
        label = (f"prmt.b32{'' if mode is None else '.' + mode} on ({pair[0]:#x}, {pair[1]:#x}), "
                 f"c = i{' | (i ^ 0xffff) << 16' if upper else ''} for i < 65536")
        if bad:
            fail = 1
            for cv, d in bad[:8]:
                print(f"FAIL  {label}: c = {cv:#x}: the device gives {d:#x}, the section {spec(mode, *pair, cv):#x}")
            print(f"FAIL  {label}: {len(bad)} of {N} differ")
        else:
            print(f"ok    {label}: {N} results")
        if mode is not None:
            block += sum(1 for d in got if len({(d >> s) & 0xFF for s in (0, 8, 16, 24)}) > 1)
    print(f"ok    the block's reading of the modes (one byte four times) is not what the device gives "
          f"in {block} of {N * 18} results of the modes; the tables are")
    # The cases.
    used = set()
    for k, (d, other) in observe_cases(runner, opt):
        n, w = name(k), want(k)
        kept = k["dst"][0] != "comp" or other == OTHER
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {w:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") +
                  ("" if d == w and kept else "   <-- differs"))
        elif n in deviates:
            used.add(n)
            seen, entry = deviates[n]
            if d == seen and (d != w or not kept):
                print(f"ok    {n}   (the device gives {d:#x}, the section {w:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {seen:#x}, the section gives {w:#x}")
                fail = 1
        elif d == w and kept:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {w:#x}" +
                  ("" if kept else f"; the other component is {other:#x}"))
            fail = 1
    if not record:
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
        print(f"ok    cases: {len(CASES)}, of which {sum(1 for k in CASES if k['mode'] is None)} generic; "
              f"sweeps: {len(SWEEPS)} of {N}")
    return fail


if __name__ == "__main__":
    sys.exit(main())
