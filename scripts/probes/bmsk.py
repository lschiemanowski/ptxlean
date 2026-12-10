#!/usr/bin/env python3
"""`bmsk` on the device (PTX ISA 9.7.1.23).

```
bmsk.mode.b32  d, a, b;      .mode = { .clamp, .wrap };
```

"Generates a 32-bit mask starting from the bit position specified in operand a, and of the
width specified in operand b." The semantics block:

```
a1    = a & 0x1f;
mask0 = (~0) << a1;
b1    = b & 0x1f;
sum   = a1 + b1;
mask1 = (~0) << sum;

sum-overflow          = sum >= 32 ? true : false;
bit-position-overflow = false;
bit-width-overflow    = false;

if (.mode == .clamp) {
    if (a >= 32) {
        bit-position-overflow = true;
        mask0 = 0;
    }
    if (b >= 32) {
        bit-width-overflow = true;
    }
}

if (sum-overflow || bit-position-overflow || bit-width-overflow) {
    mask1 = 0;
} else if (b1 == 0) {
    mask1 = ~0;
}
d = mask0 & ~mask1;
```

This runs `bmsk` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with the semantics block, computed
here line by line (`block`), not with the model. `a` and `b` are read as the 32 bits of the
operand, and `a >= 32` and `b >= 32` compare those bits as an unsigned number: a `.s32`
register that holds -1 is `0xffffffff`, which is 32 or higher. The probe checks that reading
against the other one, the bits as a signed number (`signed`), on every case where the two
differ, and prints how many there are. What the device gives for the cases in which the
instruction is executed and whose form the model defines is written into
`Tests/Instructions/BmskVectors.lean` (`scripts/probes/bmsk-vectors.py`), where the model's
value is checked against it; the cases under a guard that does not hold are compared with
the spec only.

The grid, for each of the two modes:

* every pair `(a, b)` with both in 0..40, with `a` and `b` in `.b32` registers, `a` a
  constant, `b` a constant, and both constants: 4 x 41 x 41 = 6,724 cases;
* every pair of 26 edge values of 32 bits (`EDGES`: 0, 1, 2, 15, 16, 30, 31, 32, 33, 63,
  64, 65, 255, 256, `0x11f`, `0x120`, `0x7fffffff`, `0x80000000`, `0x80000001`,
  `0x8000001f`, `0x80000020`, `0xffffffe0`, `0xffffffe1`, `0xfffffffe`, `0xffffffff`,
  `0x12345678`), registers and constants in the same four combinations: 4 x 26 x 26 cases;
* negative numbers: `a` and `b` in `.s32` registers holding -1, -2, -31, -32, -33 and
  -2147483648, and as negative constants written so, each with the other operand 0, 1, 5,
  31 and 32;
* constants with bits above the low 32: `0x100000005`, `0x100000020`, `0x10000001f`,
  `0x7fffffffffffffff`, `-9223372036854775808`, `18446744073709551615`, written in hex or
  decimal, as `a` and as `b`, and `WARP_SZ`, `5U`, `(1<<3)`, `~0` and `-0`;
* random operands, from a fixed seed: 300 pairs of 32-bit values and 300 pairs from 0..63;
* registers of `.b32`, `.u32` and `.s32` as `d`, `a` and `b`, each combination;
* `a` or `b` in a `.b32` register that `ld.global.f32` wrote, or `add.f32` of zero to that,
  with the bits of 3, 5, 1.0, 31.0, 40.0, -1.0 and a NaN (not after `add.f32`);
* `a` and `b` in each component of a `.v2` and a `.v4` register of `.u32`, `.s32` and
  `.b32`, with five pairs of values, the other operand a register and a constant, and `a`
  and `b` in two components of one vector register;
* a guard that holds and one that does not, and a component of a vector register as
  destination, the first and the second, with a guard and without (D1 for a guard that does
  not hold); the destination as `a` and as `b`, with a guard and without; `a` and `b` one
  register;
* the example of the section, `bmsk.wrap.b32 rd, 1, 2`, which is in the grid of constants.

How many cases there are is printed at the end (`cases`); a case that the lists give twice
is taken once.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed and the entry of `docs/deviations.md`; the model does not define
those forms (D1). Such a case is `ok` as long as the device gives what was recorded, and
fails when a later toolkit changes it. `DEVIATES_O3` lists what differs with the optimizer
of the assembler on only, which is outside the model; `-O3` compares with both lists.

  bmsk.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  bmsk.py --record   print what the device gives beside what the section says
  bmsk.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

MODES = ["clamp", "wrap"]
M = 0xFFFFFFFF
# The types of a register that `bmsk` takes: those of 32 bits that are not floating-point
# (`ptxas` refuses `.f32` and `.f16x2`).
REGS = ["b32", "u32", "s32"]
SOURCES = ("a", "b")


def r(v): return ("reg", v & M)
def ck(v, comp, n, vt="u32"): return ("cregk", v & M, comp, n, vt)  # `comp` of a `.vn .vt` register
def c(v): return ("int", v)          # an integer constant, written in decimal
def h(v): return ("hex", v)          # an integer constant, written in hex
def lit(s, v, term): return ("lit", v, s, term)  # a constant written as `s`, of value `v`; `term` in Lean

WARP = lit("WARP_SZ", 32, "w")


def case(mode, a, b, dst="reg", guard=None, regs=("b32", "b32", "b32"), fl=None):
    """One instruction: `bmsk.mode.b32 d, a, b`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), or the register
    of a source (`same_a`, `same_b`). `b` may be `"a"`: the register of `a`. `guard` is None,
    True (a guard that holds) or False (one that does not). `regs` are the types of the
    registers of `d`, `a` and `b`. `fl` is `(which, instruction)`: the floating-point
    instruction, `ld.f32` or `add.f32`, that writes the source `which`."""
    return {"mode": mode, "a": a, "b": b, "dst": dst, "guard": guard, "regs": regs, "fl": fl}


def value_of(k, which):
    """The 32 bits of a source as the instruction reads it. An integer constant is
    "converted to the appropriate size" (4.5.1): its low 32 bits."""
    o = k[which]
    if isinstance(o, str):
        o = k[o]
    return o[1] & M


def text(o):
    kind, v = o[0], o[1]
    if kind == "int":
        return str(v)
    if kind == "hex":
        return f"{v:#x}"
    assert kind == "lit"
    return o[2]


def name(k):
    def op(which):
        o = k[which]
        if isinstance(o, str):
            return "the register of " + o
        kind = o[0]
        if kind == "reg":
            s = f"{o[1]:#x}"
            rt = k["regs"][1 + SOURCES.index(which)]
            if rt != "b32":
                s += f" in a .{rt}"
            if k["fl"] and k["fl"][0] == which:
                s += f" written by {k['fl'][1]}"
            return s
        if kind == "cregk":
            return f"{o[1]:#x} in component .{o[2]} of a .v{o[3]} .{o[4]}"
        return f"const {text(o)}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same_a": " to a", "same_b": " to b"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    d = "" if k["regs"][0] == "b32" else f" into a .{k['regs'][0]}"
    pair = " (one vector register)" if k.get("pair") else ""
    return f"bmsk.{k['mode']} {op('a')}, {op('b')}{pair}{d}{where}{g}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A, 0x11111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"].startswith("same_"):
        return value_of(k, k["dst"][-1])
    return BEFORE


def block(mode, a, b, signed=False):
    """The semantics block, line by line, on 32-bit values. `a >= 32` and `b >= 32` compare
    the bits as an unsigned number, or with `signed` as a signed one (the reading the probe
    checks against)."""
    a1 = a & 0x1F
    mask0 = (M << a1) & M
    b1 = b & 0x1F
    s = a1 + b1
    mask1 = (M << s) & M          # 0 where `sum` is 32 or more; it is then set to 0 anyway
    sum_overflow = s >= 32
    position_overflow = False
    width_overflow = False
    num = (lambda x: x - (1 << 32) if x >> 31 else x) if signed else (lambda x: x)
    if mode == "clamp":
        if num(a) >= 32:
            position_overflow = True
            mask0 = 0
        if num(b) >= 32:
            width_overflow = True
    if sum_overflow or position_overflow or width_overflow:
        mask1 = 0
    elif b1 == 0:
        mask1 = M
    return mask0 & ~mask1 & M


def spec(k, signed=False):
    """The result the section gives, as the bits of the destination."""
    if k["guard"] is False:
        return before(k)
    return block(k["mode"], value_of(k, "a"), value_of(k, "b"), signed)


def defined(k):
    """The model defines the form: not a component as destination under a guard (D1)."""
    return not (k["dst"] in ("comp", "first") and k["guard"] is not None)


GRID = range(41)
EDGES = [0, 1, 2, 15, 16, 30, 31, 32, 33, 63, 64, 65, 255, 256, 0x11F, 0x120, 0x7FFFFFFF,
         0x80000000, 0x80000001, 0x8000001F, 0x80000020, 0xFFFFFFE0, 0xFFFFFFE1, 0xFFFFFFFE,
         0xFFFFFFFF, 0x12345678]
NEG = [-1, -2, -31, -32, -33, -2147483648]
WIDE = [h(0x100000005), h(0x100000020), h(0x10000001F), h(0x7FFFFFFFFFFFFFFF),
        c(-9223372036854775808), c(18446744073709551615), WARP, lit("5U", 5, ".const (.int 5 true)"),
        lit("(1<<3)", 8, ".const (.bin .shl (.int 1) (.int 3))"),
        lit("~0", 2**64 - 1, ".const (.un .compl (.int 0))"), lit("-0", 0, "m 0")]

CASES = []
rng = random.Random(97123)
for mode in MODES:
    def four(x, y):
        global CASES
        CASES += [case(mode, r(x), r(y)), case(mode, c(x), r(y)), case(mode, r(x), c(y)),
                  case(mode, c(x), c(y))]
    # Every pair in 0..40, and every pair of edges.
    for x in GRID:
        for y in GRID:
            four(x, y)
    for x in EDGES:
        for y in EDGES:
            four(x, y)
    # Negative numbers in `.s32` registers and as constants.
    for v in NEG:
        for o in (0, 1, 5, 31, 32):
            CASES += [case(mode, r(v), r(o), regs=("b32", "s32", "s32")),
                      case(mode, r(o), r(v), regs=("b32", "s32", "s32")),
                      case(mode, c(v), r(o)), case(mode, r(o), c(v)),
                      case(mode, c(v), c(o)), case(mode, c(o), c(v))]
        CASES += [case(mode, r(v), r(v), regs=("s32", "s32", "s32")), case(mode, c(v), c(v))]
    # Constants with bits above the low 32, and constants written otherwise.
    for v in WIDE:
        for o in (0, 3, 31, 32):
            CASES += [case(mode, v, r(o)), case(mode, r(o), v), case(mode, v, c(o)), case(mode, c(o), v)]
    # Random operands.
    for _ in range(300):
        CASES.append(case(mode, r(rng.getrandbits(32)), r(rng.getrandbits(32))))
    for _ in range(300):
        CASES.append(case(mode, r(rng.randrange(64)), r(rng.randrange(64))))
    # Registers of the three types.
    for d in REGS:
        for ta in REGS:
            for tb in REGS:
                for x, y in [(4, 9), (0x80000004, 9), (20, 0xFFFFFFF0)]:
                    CASES.append(case(mode, r(x), r(y), regs=(d, ta, tb)))
    # `a` or `b` in a `.b32` register that a floating-point instruction wrote.
    fvals = [3, 5, 0x3F800000, 0x41F80000, 0x42200000, 0xBF800000, 0x7FC00000]
    for fl in ("ld.f32", "add.f32"):
        for v in fvals:
            if fl == "add.f32" and v == 0x7FC00000:
                continue
            CASES += [case(mode, r(v), r(9), fl=("a", fl)), case(mode, r(2), r(v), fl=("b", fl))]
    # Components of vector registers as `a` and `b`.
    for vt in REGS:
        for comp, vn in [("x", 2), ("y", 2), ("x", 4), ("y", 4), ("z", 4), ("w", 4)]:
            for x, y in [(3, 8), (0, 32), (8, 0x25), (33, 4), (28, 0xFFFFFFFF)]:
                CASES += [case(mode, ck(x, comp, vn, vt), r(y)), case(mode, ck(x, comp, vn, vt), c(y)),
                          case(mode, r(x), ck(y, comp, vn, vt)), case(mode, c(x), ck(y, comp, vn, vt))]
    for comp in "xyz":
        for x, y in [(3, 8), (0, 32), (40, 3)]:
            CASES.append(case(mode, ck(x, comp, 4), ("pair", y)))
    # Guards, components of a vector register as destination, the destination as a source.
    for x, y in [(r(5), r(11)), (c(5), c(11)), (r(36), r(3))]:
        CASES += [case(mode, x, y, guard=True), case(mode, x, y, guard=False),
                  case(mode, x, y, dst="comp"), case(mode, x, y, dst="first"),
                  case(mode, x, y, dst="comp", guard=True), case(mode, x, y, dst="comp", guard=False),
                  case(mode, x, y, dst="first", guard=True), case(mode, x, y, dst="first", guard=False)]
        if x[0] == "reg":
            CASES += [case(mode, x, y, dst=s, guard=g) for s in ("same_a", "same_b")
                      for g in (None, True, False)]
    for v in (3, 16, 31, 32, 40):
        CASES += [case(mode, r(v), "a"), case(mode, r(v), "a", dst="same_a")]
    for d in ("u32", "s32"):
        CASES += [case(mode, r(5), r(11), dst="comp", regs=(d, "b32", "b32")),
                  case(mode, r(5), r(11), dst="comp", guard=False, regs=(d, "b32", "b32"))]


def expand(k):
    """A `pair` as `b`: the component after that of `a`, in the same vector register."""
    if isinstance(k["b"], tuple) and k["b"][0] == "pair":
        o = k["a"]
        nxt = "xyzw"["xyzw".index(o[2]) + 1]
        k = dict(k, b=ck(k["b"][1], nxt, o[3], o[4]), pair=True)
    return k


CASES = [expand(k) for k in CASES]
# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that does not hold, the second component of a `.v2` register as
    # destination gets the value of the first.
    'bmsk.clamp 0x5, 0xb to a component under a false guard': (0x11111111, "D1"),
    'bmsk.clamp const 5, const 11 to a component under a false guard': (0x11111111, "D1"),
    'bmsk.clamp 0x24, 0x3 to a component under a false guard': (0x11111111, "D1"),
    'bmsk.clamp 0x5, 0xb into a .u32 to a component under a false guard': (0x11111111, "D1"),
    'bmsk.clamp 0x5, 0xb into a .s32 to a component under a false guard': (0x11111111, "D1"),
    'bmsk.wrap 0x5, 0xb to a component under a false guard': (0x11111111, "D1"),
    'bmsk.wrap const 5, const 11 to a component under a false guard': (0x11111111, "D1"),
    'bmsk.wrap 0x24, 0x3 to a component under a false guard': (0x11111111, "D1"),
    'bmsk.wrap 0x5, 0xb into a .u32 to a component under a false guard': (0x11111111, "D1"),
    'bmsk.wrap 0x5, 0xb into a .s32 to a component under a false guard': (0x11111111, "D1"),
}

# What differs with `ptxas -O3` only, outside the model.
DEVIATES_O3 = {
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (4 bytes each),
    and where the results begin. A result has 8 bytes: the destination, and for a component
    the other component of its vector register, which the instruction does not name."""
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o;"]
    for t in REGS:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
        lines.append(f" .reg .v2 .{t} %vd_{t}, %k2a_{t}, %k2b_{t};")
        lines.append(f" .reg .v4 .{t} %k4a_{t}, %k4b_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        """Where the value is in memory: each value is there once."""
        if v not in mem:
            mem.append(v)
        return 4 * mem.index(v)

    def source(k, which, rt, vec_written):
        """The operand text of a source, and the lines that load it."""
        o = k[which]
        if o[0] in ("int", "hex", "lit"):
            return text(o)
        reg = f"%{which}_{rt}"
        if o[0] == "cregk":
            # The other components are written first, then the one that is read; for `b`
            # in the vector register of `a`, only its own component.
            _, v, comp, n, vt = o
            reg = f"%{which}_{vt}"
            body.append(f" ld.global.b32 {reg}, [%buf+{slot(v)}];")
            vec = f"%k{n}a_{vt}" if k.get("pair") else f"%k{n}{which}_{vt}"
            others = [x for x in "xyzw"[:n] if x != comp] if vec not in vec_written else []
            vec_written.add(vec)
            body.append(" " + " ".join(f"mov.b32 {vec}.{x}, 0x55;" for x in others) +
                        f" mov.b32 {vec}.{comp}, {reg};")
            return f"{vec}.{comp}"
        if k["fl"] and k["fl"][0] == which:
            fl = k["fl"][1]
            body.append(f" ld.global.f32 {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                body.append(f" add.f32 {reg}, {reg}, 0f00000000;")
            return reg
        body.append(f" ld.global.b32 {reg}, [%buf+{slot(o[1])}];")
        return reg

    for i, k in enumerate(cases):
        rd, ra, rb = k["regs"]
        written = set()
        ops = {}
        ops["a"] = source(k, "a", ra, written)
        ops["b"] = ops["a"] if k["b"] == "a" else source(k, "b", rb, written)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        put, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        if k["dst"].startswith("same_"):
            dst = ops[k["dst"][-1]]
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
        else:
            dst = f"%vd_{rd}.{put}"
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %vd_{rd}.{other}, {FIRST};")
        if not k["dst"].startswith("same_"):
            body.append(f" mov.b32 {dst}, {before(k)};")
        body.append(f" {guard}bmsk.{k['mode']}.b32 {dst}, {ops['a']}, {ops['b']};")
        body.append(f" mov.b32 %o, {dst}; st.global.b32 [%buf+OUT+{8 * i}], %o;")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %o, %vd_{rd}.{other}; st.global.b32 [%buf+OUT+{8 * i + 4}], %o;")
    out = 4 * len(mem)
    out += out % 8
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "bmsk.ptx"), os.path.join(TMP, "bmsk.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 8 * len(cases)
    hexin = b"".join(struct.pack("<I", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return [struct.unpack_from("<II", data, out + 8 * i) for i in range(len(cases))]


def observe(opt="-O0"):
    """Every case with what the device gives: the destination, and the other component of
    the vector register where the destination is a component. The cases are run in a few
    modules, so that none is too large for the assembler to take quickly."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(CASES), 2000):
        got += run(CASES[i:i + 2000], runner, opt)
    return list(zip(CASES, got))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    deviates = DEVIATES if opt == "-O0" else {**DEVIATES, **DEVIATES_O3}
    fail, used, seen_names, readings = 0, set(), set(), 0
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        if spec(k, signed=True) != want and d == want:
            readings += 1
        kept = k["dst"] not in ("comp", "first") or other == FIRST
        if record:
            mark = "" if d == want and kept else "   <-- differs"
            alt = spec(k, signed=True)
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if alt == want else f" (read as signed {alt:#x})") +
                  ("" if kept else f"; the other component is {other:#x}") + mark)
        elif n in deviates:
            used.add(n)
            seen, entry = deviates[n]
            # The destination is what was recorded: a deviation is the one that was seen.
            if d == seen and (d != want or not kept):
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}" +
                      ("" if kept else f", the other component is {other:#x}") + f": {entry})")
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
    if not record:
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
        print(f"ok    readings: in {readings} cases a and b read as signed numbers give another result "
              "than read as unsigned ones, and the device gives the unsigned one")
        print(f"ok    cases: {len(CASES)}, {sum(1 for k in CASES if k['mode'] == 'clamp')} of .clamp and "
              f"{sum(1 for k in CASES if k['mode'] == 'wrap')} of .wrap")
    return fail


if __name__ == "__main__":
    sys.exit(main())
