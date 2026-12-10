#!/usr/bin/env python3
"""`sad` on the device (PTX ISA 9.7.1.8).

```
sad.type  d, a, b, c;      .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
```

"Adds the absolute value of a-b to c and writes the resulting value into d":
`d = c + ((a<b) ? b-a : a-b);`. This runs `sad` on the local GPU and compares every result
with what the section says. The reference is computed here, from the semantics block and
not from the model (`spec`): `a<b` compared in the type, as signed numbers for a signed type
and as unsigned ones for an unsigned type, the difference and the sum modulo `2^n`. What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/SadVectors.lean` (`scripts/probes/sad-vectors.py`),
where the model's value is checked against it; so the device is compared with the spec as
read here, and for those cases the model with the device. The cases under a guard that does
not hold are compared with the spec only.

**How it is run.** `sad.py` assembles each module with `ptxas -O0 -arch=sm_120` (the toolchain
the model is of), loads the image with the driver (`kernelrun.c`) and launches one thread; this
is what the gate runs. `sad.py -O3` does the same with `ptxas -O3`, the optimizer on, which is
not the model's: it compares with the same lists, and a case that differs only there is listed
in `DEVIATES_O3`, recorded and outside the model. Both are run by hand through
`scripts/gpu.sh`, which holds the lock of the GPU.

The grid, for each of the six types (`n` is the width; `edges(n)` are the 13 values 0, 1, 2,
`2^(n-1) - 2`, `2^(n-1) - 1` (the largest signed number), `2^(n-1)` (the smallest), `2^(n-1) + 1`,
`2^n - 2`, `2^n - 1` (the largest unsigned number, -1 signed), `0xaaaa...`, `0x5555...` and the
low `n` bits of `0xdeadbeefcafef00d` and `0x0123456789abcdef`):

* every triple of the edges as `a`, `b` and `c`, from registers: 13^3 = 2,197 cases, among them
  every pair of the smallest and largest numbers and their neighbours as `a` and `b`, where for
  a signed type `a - b` does not fit the type;
* 200 random triples of the width, from a fixed seed;
* constants as `a`, as `b` and as `c`, each with the other two from registers: values of the
  type, at its edges, and ones that are not values of the type, of which an integer constant
  gives its low bits ("converted to the appropriate size", 4.5.1); 48 triples of constants;
  `WARP_SZ` as each source;
* registers of the three integer and bit-size types of the size (`.u`, `.s`, `.b`) as each
  source and as the destination;
* a source in a register of the bit-size type that a floating-point instruction wrote
  (`add.rn.f16` with 16 bits, `ld.global.f32` and `add.f32` with 32, `ld.global.f64` and
  `add.f64` with 64), as `a`, as `b` and as `c`;
* a guard that holds and one that does not, with registers and with constants; a component of
  a `.v2` register as destination, the first and the second, with a guard that holds, one that
  does not and none (D1 for a guard); components of `.v2` registers as the sources;
* the destination as `a`, as `b` and as `c`, with a guard and without (`sad.u32 d,a,b,d;`, the
  running sum of the section), and one register as both `a` and `b`;
* the two examples of the section, `sad.s32 d,a,b,c;` and `sad.u32 d,a,b,d;`, on the same
  inputs as their examples in `Tests/Instructions/Sad.lean`.

How many cases there are is printed at the end (`cases`).

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed and the entry of `docs/deviations.md`; the model does not define
those forms. Such a case is `ok` as long as the device gives what was recorded, and fails
when a later toolkit changes it, so that the form can then be defined.

  sad.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  sad.py --record   print what the device gives beside what the section says
  sad.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, random, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["u16", "u32", "u64", "s16", "s32", "s64"]
WIDTH = {t: int(t[1:]) for t in TYPES}


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"u{w}", f"s{w}", f"b{w}"]


def r(v): return ("reg", v)
def cr(v): return ("creg", v)        # a component of a `.v2` register
def c(v): return ("int", v)          # an integer constant, written in decimal
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, b, cc, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `sad.t dst, a, b, c`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), or the register of
    `a`, `b` or `c` (`same_a`, `same_b`, `same_c`). `a`, `b` and `cc` are registers,
    components (`cr`) or constants, or `b` is `"a"`: the register of `a`. `guard` is None,
    True (a guard that holds) or False (one that does not). `regs` are the types of the
    registers of `dst`, `a`, `b` and `c`. `fl` is `(which, instruction)`: the floating-point
    instruction that writes the source `which` (a register of the bit-size type)."""
    return {"t": t, "a": a, "b": b, "c": cc, "dst": dst, "guard": guard,
            "regs": regs or (t, t, t, t), "fl": fl}


def bits(w, o):
    """A source as an instruction of width `w` reads it, by the spec, as bits."""
    kind, v = o
    assert kind in ("reg", "creg", "int", "warp")
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**w - 1)


def signed(w, v):
    return v - 2**w if v >= 2**(w - 1) else v


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def name(k):
    w = WIDTH[k["t"]]

    def op(o, which):
        if o == "a":
            return "itself"
        kind = o[0]
        if kind == "reg":
            s = f"{bits(w, o):#x}"
            if k["fl"] and k["fl"][0] == which:
                s += f" written by {k['fl'][1]}"
            return s
        if kind == "creg":
            return f"{bits(w, o):#x} in a component"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same_a": " to a", "same_b": " to b", "same_c": " to c"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    t = k["t"]
    types = "" if k["regs"] == (t, t, t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"sad.{t} {op(k['a'], 'a')} and {op(k['b'], 'b')} plus {op(k['c'], 'c')}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    w = WIDTH[k["t"]]
    if k["dst"].startswith("same_"):
        return bits(w, k[k["dst"][-1]])
    return BEFORE & (2**w - 1)


def spec(k):
    """The result the section gives, as the bits of the destination:
    `d = c + ((a<b) ? b-a : a-b)`, `a<b` in the type, the rest modulo `2^n`."""
    if k["guard"] is False:
        return before(k)
    t, w = k["t"], WIDTH[k["t"]]
    m = 2**w - 1
    b = k["a"] if k["b"] == "a" else k["b"]
    x, y, z = bits(w, k["a"]), bits(w, b), bits(w, k["c"])
    lt = signed(w, x) < signed(w, y) if t[0] == "s" else x < y
    return (z + ((y - x) if lt else (x - y))) & m


def edges(w):
    """The values of a type of width `w` the forms are run with."""
    m = 2**w - 1
    return list(dict.fromkeys(v & m for v in [
        0, 1, 2, 2**(w - 1) - 2, 2**(w - 1) - 1, 2**(w - 1), 2**(w - 1) + 1, 2**w - 2, 2**w - 1,
        0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0xDEADBEEFCAFEF00D, 0x0123456789ABCDEF]))


def consts(w):
    """Constants for a type of width `w`: values of the type, and ones whose low `w` bits
    are taken."""
    out = [0, 1, 2, -1, -2, 7, 2**(w - 1) - 1, 2**(w - 1), -2**(w - 1), -2**(w - 1) + 1, 2**w - 1]
    if w < 64:
        out += [2**w, 2**w + 3, 2**w + 2**(w - 1), -2**w - 1, -2**(w - 1) - 1, 2**63, 2**64 - 1]
    else:
        out += [-2**63 + 1, 2**63 + 5]
    return list(dict.fromkeys(out))


CASES = []
rng = random.Random(9718)
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    big, odd, cbig = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m, 0x0123456789ABCDEF & m
    E = edges(w)
    # Every triple of the edges.
    for x in E:
        for y in E:
            for z in E:
                CASES.append(case(t, r(x), r(y), r(z)))
    # Random triples.
    for _ in range(200):
        CASES.append(case(t, r(rng.getrandbits(w)), r(rng.getrandbits(w)), r(rng.getrandbits(w))))
    # Constants as each source, and as all three.
    for k in consts(w):
        CASES += [case(t, c(k), r(odd), r(cbig)), case(t, r(big), c(k), r(cbig)),
                  case(t, r(big), r(odd), c(k))]
    for k in (-1, 3, 2**(w - 1)) + ((2**w + 5,) if w < 64 else (2**63 + 5,)):
        for k2 in (-1, 5, 2**(w - 1), 2**(w - 1) - 1):
            for k3 in (-1, 7, 2**(w - 1) - 1):
                CASES.append(case(t, c(k), c(k2), c(k3)))
    CASES += [case(t, WARP, r(big), r(cbig)), case(t, r(odd), WARP, r(cbig)),
              case(t, r(odd), r(big), WARP)]
    # Registers of the other integer and bit-size types of the size.
    for o in same_size(w):
        if o != t:
            CASES += [case(t, r(m), r(odd), r(cbig), regs=(o, t, t, t)),
                      case(t, r(m), r(odd), r(cbig), regs=(t, o, t, t)),
                      case(t, r(odd), r(m), r(cbig), regs=(t, t, o, t)),
                      case(t, r(big), r(odd), r(cbig), regs=(t, t, t, o)),
                      case(t, r(big), r(odd), r(cbig), regs=(o, o, o, o))]
    # A source that a floating-point instruction wrote, in a register of the bit-size type:
    # its bits are the value.
    fls = {16: ["add.f16"], 32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}
    vals = {16: [0x4200, 0xBC00, 0x3C00], 32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000],
            64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000]}
    for fl in fls[w]:
        for v in vals[w]:
            CASES += [case(t, r(v), r(odd), r(cbig), regs=(t, f"b{w}", t, t), fl=("a", fl)),
                      case(t, r(odd), r(v), r(cbig), regs=(t, t, f"b{w}", t), fl=("b", fl)),
                      case(t, r(big), r(odd), r(v), regs=(t, t, t, f"b{w}"), fl=("c", fl))]
    # Guards, components of a vector register, the destination as a source.
    for g in (True, False):
        CASES += [case(t, r(big), r(odd), r(cbig), guard=g), case(t, c(-3), c(7), c(5), guard=g)]
    for dst in ("comp", "first"):
        for g in (None, True, False):
            CASES.append(case(t, r(big), r(odd), r(cbig), dst=dst, guard=g))
    CASES += [case(t, cr(big), cr(odd), cr(cbig)), case(t, cr(2**(w - 1)), r(2**(w - 1) - 1), cr(m)),
              case(t, r(big), "a", r(cbig)), case(t, r(m), "a", r(m))]
    for dst in ("same_a", "same_b", "same_c"):
        for g in (None, True, False):
            CASES.append(case(t, r(big), r(odd), r(cbig), dst=dst, guard=g))
# The examples of the section, `sad.s32 d,a,b,c;` and `sad.u32 d,a,b,d;  // running sum`,
# on the inputs of their examples in `Tests/Instructions/Sad.lean`.
CASES += [case("s32", r(0xFFFFFFF9), r(5), r(100)),
          case("u32", r(3), r(10), r(1000), dst="same_c")]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'sad.u16 0xf00d and 0x8003 plus 0xcdef to a component under a false guard': (0x1111, "D1"),
    'sad.u32 0xcafef00d and 0x80000003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    'sad.u64 0xdeadbeefcafef00d and 0x8000000000000003 plus 0x123456789abcdef to a component under a false guard': (0x1111111111111111, "D1"),
    'sad.s16 0xf00d and 0x8003 plus 0xcdef to a component under a false guard': (0x1111, "D1"),
    'sad.s32 0xcafef00d and 0x80000003 plus 0x89abcdef to a component under a false guard': (0x11111111, "D1"),
    'sad.s64 0xdeadbeefcafef00d and 0x8000000000000003 plus 0x123456789abcdef to a component under a false guard': (0x1111111111111111, "D1"),
}

# What differs with the optimizer of the assembler on only (`sad.py -O3`), which is outside
# the model.
DEVIATES_O3 = {}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %c_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t}, %vc_{t};")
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
            load(w, reg, bits(w, o))
            comp = "x" if which == "b" else "y"
            vec = f"%v{which}_{rt}"
            body.append(f" mov.b{w} {vec}.{comp}, {reg}; mov.b{w} {vec}.{'x' if comp == 'y' else 'y'}, 0x55;")
            return f"{vec}.{comp}"
        if k["fl"] and k["fl"][0] == which:
            fl = k["fl"][1]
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
        load(w, reg, bits(w, o))
        return reg

    for i, k in enumerate(cases):
        t, w = k["t"], WIDTH[k["t"]]
        rd, ra, rb, rc = k["regs"]
        a = source(k, k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k, k["b"], "b", rb)
        cc = source(k, k["c"], "c", rc)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same_a": a, "same_b": b, "same_c": cc}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %v_{rd}.{other}, {FIRST & (2**w - 1)};")
        if not k["dst"].startswith("same_"):
            body.append(f" mov.b{w} {dst}, {before(k)};")
        body.append(f" {guard}sad.{t} {dst}, {a}, {b}, {cc};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{16 * i}], %o{w};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{w} %o{w}, %v_{rd}.{other}; st.global.b{w} [%buf+OUT+{16 * i + 8}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "sad.ptx"), os.path.join(TMP, "sad.o")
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
    fail, used, seen_names = 0, set(), set()
    for k, (d, other) in observe(opt):
        n, want = name(k), spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        w = WIDTH[k["t"]]
        kept = k["dst"] not in ("comp", "first") or other == FIRST & (2**w - 1)
        if record:
            mark = "" if d == want and kept else "   <-- differs"
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") + mark)
        elif n in deviates:
            used.add(n)
            seen, entry = deviates[n]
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
    if not record:
        for n in sorted(set(deviates) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
        print(f"ok    cases: {len(CASES)}, " + ", ".join(
            f"{sum(1 for k in CASES if k['t'] == t)} of .{t}" for t in TYPES))
    return fail


if __name__ == "__main__":
    sys.exit(main())
