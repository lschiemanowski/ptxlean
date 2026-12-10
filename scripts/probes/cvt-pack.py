#!/usr/bin/env python3
"""What does `cvt.pack` (9.7.10.25) do on the device?

The section, read in Python line by line (`section`), against an RTX 5090 (CUDA 13.2,
`ptxas -O0`, `sm_120`):

* **The values.** Every one of the eight forms on the same operands: each pair of 61 values
  at the edges of the types (the limits of every `.convertType` and their neighbours, 0, -1,
  the limits of `.s32`) as `a` and `b`, with `c` taken in turn from eight values, and 6,000
  random triples. Thread `i` reads the `i`-th triple from an array of the module.
* **Two readings of the semantics block.** It clamps `a` and `b` twice, and its second line
  starts again from `a`: `ta = a < MIN ? MIN : a; ta = a > MAX ? MAX : a;`. Read literally
  (`literal`) a value below `MIN` is not limited and its low bits are packed; the Description
  ("converted ... with saturation") and the note on `.sat` ("limits the converted values to
  MIN(convertType)..MAX(convertedType)") limit it (`section`). The probe counts the cases in
  which the two readings differ and says which one the device gives.
* **The operands** (`SHAPES`): destinations of 32 bits of the integer and bit-size types;
  sources `a`, `b` and `c` in 64-bit registers and `c` in a 128-bit one, of which the low 32
  bits are read; constants
  as `a`, `b` and `c`, also with more than 32 bits; components of vector registers as
  destination and as sources; `.u32`, `.b32` and `.f32` registers as `c`; and a guard, true
  and false, with a register and with a component as destination (D1).
* **Where the device differs** (`DEVICE`, recorded as it gives them; the model refuses these
  forms). D37: a destination of 64 or 128 bits whose old value is live (a branch around the
  instruction keeps it so) is not zero-extended, as 9.4.1 says the result of type `.u32` is:
  the bits above 32 keep the old value (here all ones). Without the branch the assembler
  finds the old value dead and the bits come out 0, which is why the cases have it. D38: a
  `.b128` register as `a` or `b` makes the device read the operands shifted: its 32-bit
  words take the place of the source and the next (`a` = -1, `b` = -1 and `c` = -300 for
  `%q, %a, %c`; `b` = -1 and `c` = -1 for `%a, %q, %c`). As `c` it is read as its low 32 bits,
  as 9.4.1 says.

  cvt-pack.py           compare; exit status 1 on a difference
  cvt-pack.py --count   also print how many cases the two readings differ in, per form
  cvt-pack.py --optimized   the same with `ptxas -O3`, where D37 gives other bits above 32
                        (`OPTIMIZED`, checked under a mask); D38 is the same as with `-O0`
"""
import os, random, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
M32 = 0xffffffff
# `--optimized`: assemble with the optimizer (`-O3`) instead of `-O0`.
OPT = "-O3" if "--optimized" in sys.argv else "-O0"

# convertType: (bits, signed); the forms in the order of the syntax.
TYPES = {"u16": (16, False), "s16": (16, True), "u2": (2, False), "s2": (2, True),
         "u4": (4, False), "s4": (4, True), "u8": (8, False), "s8": (8, True)}


def limits(t):
    n, signed = TYPES[t]
    return (-(1 << (n - 1)), (1 << (n - 1)) - 1) if signed else (0, (1 << n) - 1)


def s32(x):
    x &= M32
    return x - (1 << 32) if x >> 31 else x


def section(t, a, b, c, literal=False):
    """The semantics block of 9.7.10.25. `a` and `b` are `.s32` numbers, `c` the 32 bits of
    `c` (ignored for 16-bit types). With `literal` the second line of each clamp starts from
    the source again, as it is written; otherwise the value is limited to MIN..MAX."""
    lo, hi = limits(t)
    if literal:
        ta = hi if a > hi else a
        tb = hi if b > hi else b
    else:
        ta = min(hi, max(lo, a))
        tb = min(hi, max(lo, b))
    size = TYPES[t][0]
    m = (1 << size) - 1
    td = (tb & m) | ((ta & m) << size)       # td = tb; td[size..2size-1] = ta[0..size-1]
    if size == 16:
        return td & M32
    return (td & ((1 << (2 * size)) - 1)) | ((c << (2 * size)) & M32)


def values():
    v = {0, 1, -1, 2, -2, -(1 << 31), (1 << 31) - 1, -(1 << 31) + 1, (1 << 31) - 2,
         0x10000, -0x10000, 0x12345678, -0x12345678}
    for t in TYPES:
        lo, hi = limits(t)
        for e in (lo, hi):
            v |= {e - 2, e - 1, e, e + 1, e + 2}
    return sorted(v)


CS = [0, M32, 0x12345678, 0x80000001, 0xdeadbeef, 0x0f0f0f0f, 0xf0f0f0f0, 0x55555555]


def triples():
    vs = values()
    out = []
    k = 0
    for a in vs:
        for b in vs:
            out.append((a, b, CS[k % len(CS)]))
            k += 1
    rnd = random.Random(925)
    for _ in range(6000):
        sel = rnd.randrange(3)
        if sel == 0:
            a, b = rnd.randrange(-(1 << 31), 1 << 31), rnd.randrange(-(1 << 31), 1 << 31)
        elif sel == 1:
            a, b = rnd.randrange(-300, 300), rnd.randrange(-300, 300)
        else:
            a, b = rnd.randrange(-70000, 70000), rnd.randrange(-70000, 70000)
        out.append((a, b, rnd.randrange(1 << 32)))
    return out


def form_text(t, d, a, b, c):
    if TYPES[t][0] == 16:
        return f"cvt.pack.sat.{t}.s32 {d}, {a}, {b};"
    return f"cvt.pack.sat.{t}.s32.b32 {d}, {a}, {b}, {c};"


def build_runner():
    runner = os.path.join(TMP, "ptxrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "ptxrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    return runner


def run(runner, code, size, blocks=1, threads=1):
    src, image = os.path.join(TMP, "p.ptx"), os.path.join(TMP, "p.o")
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", OPT, "-arch=sm_120", "-o", image, src], check=True)
    out = subprocess.run([runner, image, "k", "", str(size), str(blocks), "1", "1",
                          str(threads), "1", "1"], capture_output=True, text=True,
                         timeout=60, check=True).stdout
    return bytes.fromhex("".join(out.split()))


def bulk(runner, ts):
    n = len(ts)
    data = [x & M32 for tr in ts for x in tr]
    forms = list(TYPES)
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             f".global .align 4 .b32 inp[{3 * n}] = {{" + ", ".join(map(str, data)) + "};",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf, %in, %i64, %ia, %io; .reg .u32 %i, %t, %c32;",
             " .reg .s32 %a, %b; .reg .b32 %c; .reg .u32 %d; .reg .pred %p;",
             " ld.param.u64 %buf, [pbuf]; mov.u64 %in, inp;",
             " mov.u32 %t, %tid.x; mov.u32 %c32, %ctaid.x; mad.lo.u32 %i, %c32, 256, %t;",
             f" setp.ge.u32 %p, %i, {n}; @%p bra done;",
             " mul.wide.u32 %i64, %i, 12; add.u64 %ia, %in, %i64;",
             " ld.global.s32 %a, [%ia]; ld.global.s32 %b, [%ia+4]; ld.global.b32 %c, [%ia+8];",
             " mul.wide.u32 %i64, %i, 4;"]
    for j, t in enumerate(forms):
        lines += [f" {form_text(t, '%d', '%a', '%b', '%c')}",
                  f" add.u64 %io, %buf, {4 * n * j}; add.u64 %io, %io, %i64;",
                  " st.global.u32 [%io], %d;"]
    lines += ["done:", " ret;", "}"]
    buf = run(runner, "\n".join(lines) + "\n", 4 * n * len(forms), (n + 255) // 256, 256)
    return {t: struct.unpack_from(f"<{n}I", buf, 4 * n * j) for j, t in enumerate(forms)}


# One thread. Registers: %a = -300 (.s32), %b = 70000 (.s32), %c = 0xdeadbeef (.b32),
# %ad = 0x00000005fffffed4 (.u64: low 32 bits -300), %cd = 0x12345678deadbeef (.u64),
# %v = .v4 .s32 (-300, 70000, 0xdeadbeef, 0x44444444), %p true, %f false; destinations
# start as all ones. Stored: 16 bytes of the destination (`%q`, or the register
# zero-extended by the st of its width), and the four components of `%v`.
HEAD = """.version 9.2
.target sm_120
.address_size 64
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %ad, %cd, %ud; .reg .s64 %sd; .reg .b64 %bd; .reg .b128 %q;
 .reg .s32 %a, %b, %s; .reg .b32 %c, %br; .reg .u32 %u, %u2; .reg .f32 %fc; .reg .v4 .s32 %v;
 .reg .pred %p, %f; .reg .v2 .u64 %vd; .reg .u64 %t;
 ld.param.u64 %buf, [pbuf];
 mov.s32 %a, -300; mov.s32 %b, 70000; mov.b32 %c, 0xdeadbeef;
 mov.u64 %ad, 0x00000005fffffed4; mov.u64 %cd, 0x12345678deadbeef;
 mov.s32 %v.x, -300; mov.s32 %v.y, 70000; mov.s32 %v.z, 0xdeadbeef; mov.s32 %v.w, 0x44444444;
 mov.u32 %u, 0xdeadbeef; mov.b32 %fc, 0xdeadbeef;
 mov.u64 %ud, -1; mov.s64 %sd, -1; mov.b64 %bd, -1; mov.b32 %br, -1; mov.s32 %s, -1;
 mov.u32 %u2, -1; mov.b128 %q, {%ud, %ud}; mov.u64 %vd.x, -1; mov.u64 %vd.y, -1;
 setp.eq.u32 %p, %u, %u; setp.ne.u32 %f, %u, %u;
"""
TAIL = """ st.global.v4.s32 [%buf+16], %v;
 ret;
}
"""
V0 = [s32(-300) & M32, 70000, 0xdeadbeef, 0x44444444]


def st(reg):
    if reg == "%q":
        return " st.global.b128 [%buf], %q;"
    w = {"%ud": "u64", "%sd": "s64", "%bd": "b64"}.get(reg, "u32")
    return f" st.global.{w} [%buf], {reg};"


def shape(t, d, a, b, c, guard=""):
    return f" {guard}{form_text(t, d, a, b, c)}" + ("" if d.startswith("%v") else st(d))


A, B, C = -300, 70000, 0xdeadbeef
SHAPES = {
  # name: (statement, expected destination as 128 bits (None for a component), expected %v)
  "d: u32": (shape("s8", "%u2", "%a", "%b", "%c"), section("s8", A, B, C), V0),
  "d: s32": (shape("u4", "%s", "%a", "%b", "%c"), section("u4", A, B, C), V0),
  "d: b32": (shape("s16", "%br", "%a", "%b", "%c"), section("s16", A, B, C), V0),
  "a: u64 low bits": (shape("s16", "%u2", "%ad", "%b", "%c"), section("s16", A, B, C), V0),
  "b: u64 low bits": (shape("s8", "%u2", "%b", "%ad", "%c"), section("s8", B, A, C), V0),
  "c: u64 low bits": (shape("u4", "%u2", "%a", "%b", "%cd"), section("u4", A, B, C), V0),
  "c: b128 low bits": (shape("u4", "%u2", "%a", "%b", "%q"), section("u4", A, B, M32), V0),
  "c: u32": (shape("s2", "%u2", "%a", "%b", "%u"), section("s2", A, B, C), V0),
  "c: f32": (shape("u8", "%u2", "%a", "%b", "%fc"), section("u8", A, B, C), V0),
  "a, b: constants": (shape("s8", "%u2", "-300", "70000", "%c"), section("s8", A, B, C), V0),
  "a: constant of 33 bits": (shape("s16", "%u2", "0x1fffffed4", "%b", "%c"),
                             section("s16", A, B, C), V0),
  "c: constant": (shape("s4", "%u2", "%a", "%b", "0xdeadbeef"), section("s4", A, B, C), V0),
  "c: constant -1": (shape("u2", "%u2", "%a", "%b", "-1"), section("u2", A, B, M32), V0),
  "c: constant of 33 bits": (shape("u8", "%u2", "%a", "%b", "0x1deadbeef"),
                             section("u8", A, B, C), V0),
  "sources: components": (shape("s8", "%u2", "%v.x", "%v.y", "%v.z"), section("s8", A, B, C), V0),
  "d: component": (shape("s8", "%v.w", "%a", "%b", "%c"), None,
                   V0[:3] + [section("s8", A, B, C)]),
  "d: component, a: same": (shape("u16", "%v.x", "%v.x", "%v.y", "%c"), None,
                            [section("u16", A, B, C)] + V0[1:]),
  "guard true": (shape("s4", "%u2", "%a", "%b", "%c", "@%p "), section("s4", A, B, C), V0),
  "guard false": (shape("s4", "%u2", "%a", "%b", "%c", "@%f "), M32, V0),
  "guard true, component": (shape("u8", "%v.y", "%a", "%b", "%c", "@%p "), None,
                            [V0[0], section("u8", A, B, C)] + V0[2:]),
}
# D1: a guarded write to a component whose guard is false leaves %v.x there; not defined in
# the model, recorded as the device gives it.
D1 = {"guard false, component (D1)": (shape("u8", "%v.y", "%a", "%b", "%c", "@%f "), None,
                                      [V0[0], V0[0]] + V0[2:])}


def live(t, d, c="%c"):
    """`cvt.pack` into `d` behind a branch that is not taken, so that the old value of `d`
    is live at the instruction."""
    return f" @!%p bra skip; {form_text(t, d, '%a', '%b', c)} skip:" + st(d)


def vlive(t, comp):
    """The same into a component of the `.v2 .u64` register `%vd`, stored through `%t`."""
    return (f" @!%p bra skip; {form_text(t, '%vd.' + comp, '%a', '%b', '%c')} skip:"
            f" mov.u64 %t, %vd.{comp}; st.global.u64 [%buf], %t;")


# The controls of D37 and D38, as the section says: 32-bit destinations of other types in
# the same shape, `cvt` (9.7.10.24) into a 64-bit register in the same shape, and a `.b64`
# register as `a`.
CONTROLS = {
  "live: d u32": (live("s8", "%u2"), section("s8", A, B, C), V0),
  "live: d s32": (live("u4", "%s"), section("u4", A, B, C), V0),
  "live: d b32": (live("s16", "%br"), section("s16", A, B, C), V0),
  "live: cvt.u64.u32 into u64": (" @!%p bra skip; cvt.u64.u32 %ud, %u; skip:" + st("%ud"), 0xdeadbeef, V0),
  "a: b64 low bits": (shape("s16", "%u2", "%bd", "%b", "%c"), section("s16", -1, B, C), V0),
  "b: b64 low bits": (shape("u8", "%u2", "%a", "%bd", "%c"), section("u8", A, -1, C), V0),
  # A `.b128` register as `b` of the forms without `c`, where no operand follows it.
  "b: b128 low bits, s16": (shape("s16", "%u2", "%a", "%q", "%c"), section("s16", A, -1, 0), V0),
  "b: b128 low bits, u16": (shape("u16", "%u2", "%b", "%q", "%c"), section("u16", B, -1, 0), V0),
}

ONES32 = M32 << 32
DEVICE = {
  # name: (statement, what the device gives as 128 bits, %v)
  "D37: d u64, old value live": (live("s8", "%ud"), ONES32 | section("s8", A, B, C), V0),
  "D37: d s64, old value live": (live("s16", "%sd"), ONES32 | section("s16", A, B, C), V0),
  "D37: d b64, old value live": (live("u2", "%bd"), ONES32 | section("u2", A, B, C), V0),
  "D37: d b128, old value live": (live("u8", "%q"), ((1 << 128) - 1 - M32) | section("u8", A, B, C), V0),
  "D38: a b128": (shape("s8", "%u2", "%q", "%a", "%c"), 0xfed4ffff, V0),
  "D38: b b128": (shape("s8", "%u2", "%a", "%q", "%c"), 0xffff80ff, V0),
  "D37: d component of .v2 .u64, old value live": (vlive("s8", "y"), ONES32 | section("s8", A, B, C), V0),
  "D37: d component of .v2 .u64, old value live, s16": (vlive("s16", "x"), ONES32 | section("s16", A, B, C), V0),
  # The control without the branch: the old value is dead, and the bits above 32 come out 0.
  "D37: d u64, old value dead": (shape("s8", "%ud", "%a", "%b", "%c"), section("s8", A, B, C), V0),
  "D38: a b128, s16": (shape("s16", "%u2", "%q", "%a", "%c"), 0xffffffff, V0),
  "D38: a b128, u16": (shape("u16", "%u2", "%q", "%b", "%c"), 0x0, V0),
}

# With `--optimized` (`ptxas -O3`) these cases give something else, checked under a mask:
# the bits above 32 of a register destination of D37 are other values from run to run
# (neither the old value nor 0), so only the low 32 bits (and, of `.b128`, the old upper
# half) are checked; a component of `%vd` gave the section's zero-extended result.
LOW = M32
NOT_32_63 = ((1 << 128) - 1) ^ ONES32
OPTIMIZED = {
  "D37: d u64, old value live": (LOW, section("s8", A, B, C)),
  "D37: d s64, old value live": (LOW, section("s16", A, B, C)),
  "D37: d b64, old value live": (LOW, section("u2", A, B, C)),
  "D37: d b128, old value live": (NOT_32_63, ((1 << 128) - 1 - ((1 << 64) - 1)) | section("u8", A, B, C)),
  "D37: d component of .v2 .u64, old value live": (LOW, section("s8", A, B, C)),
  "D37: d component of .v2 .u64, old value live, s16": (LOW, section("s16", A, B, C)),
}


def run_shape(runner, stmt):
    buf = run(runner, HEAD + stmt + "\n" + TAIL, 64)
    lo, hi = struct.unpack_from("<2Q", buf, 0)
    return (hi << 64) | lo, list(struct.unpack_from("<4I", buf, 16))


def main():
    runner = build_runner()
    fail = 0
    ts = triples()
    got = bulk(runner, ts)
    for t, res in got.items():
        bad = [(tr, r) for tr, r in zip(ts, res) if r != section(t, *tr)]
        lit = sum(1 for tr, r in zip(ts, res) if section(t, *tr, literal=True) != r)
        if bad:
            fail = 1
            tr, r = bad[0]
            print(f"FAIL  {t}: {len(bad)} of {len(ts)} differ from the section, e.g. a={tr[0]} "
                  f"b={tr[1]} c={tr[2]:#x}: device {r:#010x}, section {section(t, *tr):#010x}")
        else:
            print(f"ok    {t}: {len(ts)} cases as the section (saturating); "
                  f"the literal reading differs in {lit}")
    for name, (stmt, want_d, want_v) in {**SHAPES, **CONTROLS, **D1, **DEVICE}.items():
        d, v = run_shape(runner, stmt)
        mask = (1 << 128) - 1
        if OPT == "-O3" and name in OPTIMIZED:
            mask, want_d = OPTIMIZED[name]
        ok = v == want_v and (want_d is None or d & mask == want_d)
        print(("ok    " if ok else "FAIL  ") + f"{name}: d {d:#x} v " +
              " ".join(hex(x) for x in v))
        fail |= not ok
    return fail


if __name__ == "__main__":
    sys.exit(main())
