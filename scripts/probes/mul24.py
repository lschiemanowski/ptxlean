#!/usr/bin/env python3
"""`mul24` on the device (PTX ISA 9.7.1.6).

```
mul24.mode.type  d, a, b;     .mode = { .hi, .lo }
                              .type = { .u32, .s32 }
```

"Compute the product of two 24-bit integer values held in 32-bit source registers, and
return either the high or low 32-bits of the 48-bit result": `t = a * b`, `d = t<47..16>`
for `.hi`, `d = t<31..0>` for `.lo`. This runs `mul24` on the local GPU, the module
assembled by `ptxas -O0`, which is the toolchain the model is of, and compares every result
with the section as read here, in Python, and not with the model.

**Which operands the section gives a result for.** A source holds a 24-bit integer value
of the type: for `.u32` a number 0..2^24-1, whose bits 31..24 are 0; for `.s32` a number
-2^23..2^23-1, whose bits 31..24 are copies of the bit 23. For those the reference is the
exact product of the two numbers as 48 bits, two's complement for `.s32`, and its bits
47..16 or 31..0, and those cases are checked. A source that holds anything else is not a
24-bit value, and the text does not say what the instruction makes of it; the model does
not define those cases (a register stops the program as unsupported, a constant is refused
by the decoder: `Mul24.is24`, `Mul24.constant24`). They (`beyond`) are observations: each is
printed with what the device gives and what the reading the device was seen to follow
gives, bits 23..0 of each source as a number of the type (sign-extended from the bit 23 for
`.s32`), and nothing is asserted of them. An instruction under a guard that does not hold
is not executed and shows nothing of how its sources are read: such a case is checked (the
destination keeps its value) whatever its sources, and is no observation.

What the device gives for the cases in which the instruction is executed and whose form
and operands the model defines is written into `Tests/Instructions/Mul24Vectors.lean`
(`scripts/probes/mul24-vectors.py`), where the model's value is checked against it, and of
the cases beyond 24 bits that file checks that the model refuses them.

The grid, for each of the four forms (`.hi` and `.lo` by `.u32` and `.s32`):

* every pair of the sixteen 24-bit values of `edges(t)`, from registers: 0, 1, 2, 3,
  2^12 - 1, 2^12, 2^12 + 1, 2^23 - 1, 2^23, 2^23 + 1, 2^24 - 1, 2^24 - 2, 0xaaaaaa,
  0x555555, 0xcafef0, 0xabcdef, as their 24 bits are a value of the type (for `.s32` those
  with the bit 23 set are negative, `0xff800000` for -2^23); among them `0x7fffff *
  0x7fffff`, `-0x800000 * -0x800000`, `-0x800000 * 0x7fffff` and `-1 * 1` (256 pairs);
* each of the eight values of `wides(t)`, which are not 24-bit values of the type, with
  each of the sixteen as `a` and as `b`, and every pair of the eight (320 pairs);
* 64 random pairs of 24-bit values and 64 random pairs of 32-bit values (`random.Random`
  with the seed 9716, the same on every run);
* constants as either source and as both: 24-bit values, constants that are not
  (`2^24`, `-2^23 - 1`, `2^32 - 1`, `2^32 + 5`, of which the instruction reads the low 32
  bits), and `WARP_SZ`;
* registers of the three types of the size (`.u32`, `.s32`, `.b32`) as the sources and
  as the destination;
* a guard that holds and one that does not; a component of a `.v2` register as
  destination, the first and the second, with a guard and without; each component of a
  `.v2` and of a `.v4` register as `a` and as `b` (the units of `bfe` and `bfi` found
  faults of the device there, `docs/deviations.md`, D20 and D26); the destination as a
  source; one register as both sources;
* the grid that was run first to see what the device makes of a source beyond 24 bits
  (`GRID`, its cases named `[grid]`): eighteen values, every ordered pair, from two
  registers, two constants, and a register and a constant either way (5,184 cases for the
  four forms).

The last two lines `main` prints are the counts: the cases, those checked against the
section (and of them those with a source beyond 24 bits under a guard that does not hold),
those executed with a source beyond 24 bits and observed, and how many of them follow the
reading above; and the same of the grid. A register operand is loaded from memory, and a
component through a scalar register and a `mov`, so that the assembler does not know its
value; a constant it knows, and with `-O3` it may fold the instruction.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-09, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it.

  mul24.py            compare; exit status 1 on a difference
  mul24.py --record   print what the device gives beside the reference
  mul24.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["u32", "s32"]
MODES = ["hi", "lo"]
M32 = 2**32 - 1


def r(v): return ("reg", v & M32)
def c(v): return ("int", v)          # an integer constant, written in decimal
def comp(n, i, v): return ("creg", v & M32, n, "xyzw"[i])   # component i of a .vn register
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(mode, t, a, b, dst="reg", guard=None, regs=None, grid=False):
    """One instruction: `mul24.mode.t dst, a, b`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), or the register
    of `a` (`same`). `b` may be `"a"`: the register of `a`. `guard` is None, True or
    False. `regs` are the types of the registers of `dst`, `a` and `b`. `grid` marks a case of
    `GRID`."""
    return {"mode": mode, "t": t, "a": a, "b": b, "dst": dst, "guard": guard,
            "regs": regs or (t, t, t), "grid": grid}


def bits(o):
    """A source as 32 bits: a register's, or the low 32 bits of an integer constant
    ("converted to the appropriate size", 4.5.1)."""
    return o[1] & M32


def low24(t, v):
    """The number the bits 23..0 of `v` are, signed for `.s32`."""
    v &= 0xFFFFFF
    return v - 2**24 if t == "s32" and v >= 2**23 else v


def is24(t, v):
    """`v` is a 24-bit integer value of the type: its bits are those of `low24`."""
    return (low24(t, v) & M32) == v


def srcs(k):
    return [k["a"], k["a"] if k["b"] == "a" else k["b"]]


def beyond(k):
    """A source is not a 24-bit value of the type: the section does not say."""
    return not all(is24(k["t"], bits(o)) for o in srcs(k))


def text(o):
    kind, v = o[0], o[1]
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def name(k):
    t, mode = k["t"], k["mode"]

    def op(o):
        if o == "a":
            return "itself"
        if o[0] == "reg":
            return f"{bits(o):#x}"
        if o[0] == "creg":
            return f"{bits(o):#x} in .v{o[2]}.{o[3]}"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the source"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (t, t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    tag = " [grid]" if k["grid"] else ""
    return f"mul24.{mode}.{t} {op(k['a'])} by {op(k['b'])}{where}{g}{types}{tag}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A, 0x11111111


def before(k):
    return bits(k["a"]) if k["dst"] == "same" else BEFORE


def reference(k):
    """The result: the section's for 24-bit values; beyond them the reading the device was
    seen to follow, bits 23..0 as a number of the type."""
    if k["guard"] is False:
        return before(k)
    x, y = (low24(k["t"], bits(o)) for o in srcs(k))
    full = (x * y) & (2**48 - 1)
    return (full >> 16) & M32 if k["mode"] == "hi" else full & M32


def values(t, vs):
    """The 24 bits as a register of the type holds the value: sign-extended for `.s32`."""
    return list(dict.fromkeys(low24(t, v) & M32 for v in vs))


def edges(t):
    return values(t, [0, 1, 2, 3, 2**12 - 1, 2**12, 2**12 + 1, 2**23 - 1, 2**23, 2**23 + 1,
                      2**24 - 1, 2**24 - 2, 0xAAAAAA, 0x555555, 0xCAFEF0, 0xABCDEF])


def wides(t):
    """Registers that do not hold a 24-bit value of the type: bits above 23 that are not
    the extension of the bit 23 as the type reads it."""
    vs = [0x01000000, 0xFF000000, 0x80000000, 0xFFFFFFFF, 0xFF7FFFFF, 0x7FFFFFFF,
          0x12345678, 0xDEADBEEF] if t == "u32" else \
         [0x00800000, 0x00FFFFFF, 0x01000000, 0xFF7FFFFF, 0x80000000, 0x7FFFFFFF,
          0x12345678, 0xDEADBEEF]
    assert not any(is24(t, v) for v in vs)
    return vs


def consts(t):
    """Constants: 24-bit values of the type, and ones that are not."""
    within = [0, 1, 7, 2**23 - 1, 2**24 - 1] if t == "u32" else [0, 1, -1, 7, -7, 2**23 - 1, -2**23]
    return within + [2**24, -2**23 - 1, 2**32 - 1, 2**32 + 5]


CASES = []
rng = random.Random(9716)
for t in TYPES:
    E, W = edges(t), wides(t)
    for mode in MODES:
        for x in E:
            for y in E:
                CASES.append(case(mode, t, r(x), r(y)))
        for w in W:
            for x in E:
                CASES += [case(mode, t, r(w), r(x)), case(mode, t, r(x), r(w))]
            for w2 in W:
                CASES.append(case(mode, t, r(w), r(w2)))
        for _ in range(64):
            x, y = rng.getrandbits(24), rng.getrandbits(24)
            CASES.append(case(mode, t, r(low24(t, x)), r(low24(t, y))))
        for _ in range(64):
            CASES.append(case(mode, t, r(rng.getrandbits(32)), r(rng.getrandbits(32))))
        mid, neg = (0x123456, 0xABCDEF) if t == "u32" else (0x123456, 0xFFABCDEF)
        for k in consts(t):
            CASES += [case(mode, t, r(neg), c(k)), case(mode, t, c(k), r(mid))]
        for k in consts(t):
            for k2 in (5, -3, 2**23 - 1, 2**24):
                CASES.append(case(mode, t, c(k), c(k2)))
        CASES += [case(mode, t, WARP, r(neg)), case(mode, t, r(mid), WARP)]
        for o in ("u32", "s32", "b32"):
            for d in ("u32", "s32", "b32"):
                if (d, o) != (t, t):
                    CASES.append(case(mode, t, r(neg), r(mid), regs=(d, o, o)))
            if o != t:
                CASES += [case(mode, t, r(neg), r(mid), regs=(t, o, t)),
                          case(mode, t, r(mid), r(neg), regs=(t, t, o))]
        CASES += [case(mode, t, r(neg), r(mid), guard=True),
                  case(mode, t, r(neg), r(mid), guard=False),
                  case(mode, t, c(-3), c(7), guard=True), case(mode, t, c(-3), c(7), guard=False),
                  case(mode, t, r(neg), r(mid), dst="comp"), case(mode, t, r(neg), r(mid), dst="first"),
                  case(mode, t, r(neg), r(mid), dst="comp", guard=True),
                  case(mode, t, r(neg), r(mid), dst="comp", guard=False),
                  case(mode, t, r(neg), r(mid), dst="first", guard=True),
                  case(mode, t, r(neg), r(mid), dst="first", guard=False),
                  case(mode, t, r(neg), "a"), case(mode, t, r(mid), "a"),
                  case(mode, t, r(neg), r(mid), dst="same"),
                  case(mode, t, r(neg), r(mid), dst="same", guard=True),
                  case(mode, t, r(neg), r(mid), dst="same", guard=False)]
        # Each component of a `.v2` and a `.v4` register as `a` and as `b`.
        for n in (2, 4):
            for i in range(n):
                CASES += [case(mode, t, comp(n, i, neg), r(mid)), case(mode, t, r(neg), comp(n, i, mid))]
        # A component beyond 24 bits, as either source.
        CASES += [case(mode, t, comp(4, 3, 0xDEADBEEF), r(mid)), case(mode, t, r(neg), comp(2, 1, 0x80000000))]
# The grid that was run first, to see what the device makes of a source beyond 24 bits:
# eighteen values, within 24 bits and beyond, every ordered pair, for each form, from two
# registers, from two constants, and from a register and a constant either way.
GRID = [0, 1, 3, 0x7FFFFF, 0x800000, 0xFFFFFF, 0x123456, 0xABCDEF, 0x01000000, 0xFF800000,
        0xFF7FFFFF, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFF, 0x7F800000, 0xFF000001, 0x12345678,
        0xFEDCBA98]
for t in TYPES:
    for mode in MODES:
        for x in GRID:
            for y in GRID:
                for fa, fb in ((r, r), (c, c), (r, c), (c, r)):
                    CASES.append(case(mode, t, fa(x), fb(y), grid=True))
# The example of the section: `mul24.lo.s32 d,a,b;`.
CASES += [case("lo", "s32", r(0xFF800001), r(0x7FFFFF))]

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first.
    'mul24.hi.u32 0xabcdef by 0x123456 to a component under a false guard': (0x11111111, "D1"),
    'mul24.lo.u32 0xabcdef by 0x123456 to a component under a false guard': (0x11111111, "D1"),
    'mul24.hi.s32 0xffabcdef by 0x123456 to a component under a false guard': (0x11111111, "D1"),
    'mul24.lo.s32 0xffabcdef by 0x123456 to a component under a false guard': (0x11111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 8 bytes: the destination, and for a component
    the other component of its vector register."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o, %s;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %w2_{t}; .reg .v4 .{t} %w4_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(o, which, rt):
        if o[0] in ("int", "warp"):
            return text(o)
        reg = f"%{which}_{rt}"
        body.append(f" ld.global.b32 {reg}, [%buf+{slot(bits(o))}];")
        if o[0] == "creg":
            n, cx = o[2], o[3]
            vec = f"%w{n}_{rt}"
            # The other components hold a value of their own, so that a read of the wrong
            # one shows.
            for other in "xyzw"[:n]:
                if other != cx:
                    body.append(f" mov.b32 {vec}.{other}, 0x55;")
            body.append(f" mov.b32 {vec}.{cx}, {reg};")
            return f"{vec}.{cx}"
        return reg

    for i, k in enumerate(cases):
        rd, ra, rb = k["regs"]
        a = source(k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k["b"], "b", rb)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": a}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %v_{rd}.{other}, {FIRST};")
        if k["dst"] != "same":
            body.append(f" mov.b32 {dst}, {before(k)};")
        body.append(f" {guard}mul24.{k['mode']}.{k['t']} {dst}, {a}, {b};")
        body.append(f" mov.b32 %o, {dst}; st.global.b32 [%buf+OUT+{8 * i}], %o;")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %o, %v_{rd}.{other}; st.global.b32 [%buf+OUT+{8 * i + 4}], %o;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    src, image = os.path.join(TMP, "mul24.ptx"), os.path.join(TMP, "mul24.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 8 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return [struct.unpack_from("<II", data, out + 8 * i) for i in range(len(cases))]


def observe(opt="-O0"):
    """Every case with what the device gives: the destination, and the other component of
    the vector register where the destination is a component."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    return list(zip(CASES, run(CASES, runner, opt)))


def main():
    """A case whose sources are 24-bit values of the type is checked against the section (or
    against a recorded deviation), and so is a case under a guard that does not hold, whatever
    its sources: the destination keeps its value. A case that is executed with a source beyond
    24 bits is an observation: it is printed with what the device gives and what the reading
    the device was seen to follow gives, and nothing is asserted of it; the model refuses
    those cases."""
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, used, seen = 0, set(), set()
    count = {"checked": 0, "observed": 0, "reading": 0, "skipped": 0}
    grid = {"checked": 0, "observed": 0, "reading": 0, "skipped": 0}
    for k, (d, other) in observe(opt):
        n, want = name(k), reference(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        kept = k["dst"] not in ("comp", "first") or other == FIRST
        tally = [count] + ([grid] if k["grid"] else [])
        # Under a guard that does not hold the instruction is not executed, and shows nothing of
        # how an operand is read: the case is checked against the section (the destination
        # keeps its value) whatever its sources, and not counted as an observation.
        if beyond(k) and k["guard"] is False:
            for c_ in tally:
                c_["skipped"] += 1
        if beyond(k) and k["guard"] is not False:
            same = d == want and kept
            for c_ in tally:
                c_["observed"] += 1
                c_["reading"] += same
            print(f"{'    ' if record else 'ok  '}  observed  {n}: the device gives {d:#x}; bits 23..0 of each "
                  f"source as a number of the type give {want:#x}" + ("" if same else ", NOT that reading"))
            continue
        for c_ in tally:
            c_["checked"] += 1
        if record:
            mark = "" if d == want and kept else "   <-- differs"
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") + mark)
        elif n in DEVIATES:
            used.add(n)
            got, entry = DEVIATES[n]
            if d == got and d != want and kept:
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {got:#x}, the section gives {want:#x}" +
                      ("" if kept else f"; the other component is {other:#x}"))
                fail = 1
        elif d == want and kept:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}"))
            fail = 1
    if not record:
        for n in sorted(set(DEVIATES) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
        lead = "FAIL" if fail else "ok  "
        print(f"{lead}  {len(CASES)} cases ({opt}): {count['checked']} checked against the section "
              f"({count['checked'] - count['skipped']} with 24-bit values, and {count['skipped']} with a source "
              f"beyond 24 bits under a guard that does not hold, which keep the destination); "
              f"{count['observed']} executed with a source beyond 24 bits, observed, of which "
              f"{count['reading']} give bits 23..0 of each source as a number of the type")
        print(f"{lead}  of them the grid of {len(GRID)} values ({opt}): {grid['checked'] + grid['observed']} cases, "
              f"{grid['checked']} checked, {grid['observed']} observed, of which {grid['reading']} give that reading")
    return fail


if __name__ == "__main__":
    sys.exit(main())
