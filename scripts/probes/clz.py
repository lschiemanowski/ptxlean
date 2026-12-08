#!/usr/bin/env python3
"""`clz` on the device (PTX ISA 9.7.1.16).

```
clz.type  d, a;          .type = { .b32, .b64 };
```

"Count the number of leading zeros in a starting with the most-significant bit and place
the result in 32-bit destination register d. Operand a has the instruction type, and
destination d has type .u32. For .b32 type, the number of leading zeros is between 0 and
32, inclusively. For .b64 type, the number of leading zeros is between 0 and 64,
inclusively." The semantics block counts `d` up from 0 while `d < max` and the highest bit
of `a` is clear, shifting `a` left by one each time. This runs `clz` on the local GPU, the
module assembled by `ptxas -O0`, which is the toolchain the model is of, and compares every
result with what the section says. The reference is computed here, from the text of the
section and not from the model: the loop of the block, as it is written (`block`). What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/ClzVectors.lean`
(`scripts/probes/clz-vectors.py`), where the model's value is checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each type, the highest set bit at every position, with every bit below it clear and
  with every bit below it set, and zero, from registers; and patterns of alternating bits
  and two of mixed bits;
* constants as the source: within the type, at its edges, and ones that are not values of
  the type (negative ones, ones of `2^n` or more), of which an integer constant gives its
  low `n` bits ("converted to the appropriate size", 4.5.1); `WARP_SZ`; the bits of a
  floating-point constant of the size (`0f...` with `.b32`, `0d...` with `.b64`), which
  `ptxas` takes for a bit-size type; and with `.b64` decimal floating-point constants,
  which are doubles (4.5.2) and which `ptxas` takes with `.b64` and not with `.b32`;
* registers of every integer and bit-size type of the size as the source, and of the
  floating-point type of the size (`.f32`, `.f64`), and of `.f16x2` with `.b32`, which
  5.2.1 makes compatible with `.b32` and `ptxas` takes; registers of the three types `ptxas`
  takes as the destination, `.u32`, `.s32` and `.b32`, with both types;
* a source that a floating-point instruction wrote: a register of the bit-size type and one
  of the floating-point type of the size, written by `ld.global.f32` or `add.f32` (by
  `ld.global.f64` or `add.f64` with `.b64`), whose bits are the value; a count of the
  floating-point number converted to an integer would differ for each of the values (for
  `shl.b64` the assembler converts such a register, `docs/deviations.md`, D17); and with
  `.b32` a register of the bit-size type and one of type `.f16x2` written by
  `add.rn.f16x2`;
* a guard that holds and one that does not, and a component of a `.v2` register as
  destination, first and second, with a guard and without: under a guard that is false the
  device leaves the value of the first component in the second (`docs/deviations.md`, D1);
  a component of a `.v2` register of the type as the source;
* the destination as the source with `.b32`, with a guard and without;
* the two examples of the section.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

After the device, `ptxas` alone is asked whether it takes the two forms under versions and
targets from PTX 7.0, where the range of the project starts, and `sm_75` on (`GATE_AT`):
the section says "introduced in PTX ISA version 2.0" and "requires sm_20 or higher", which
every version and target in that range has.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  clz.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  clz.py --record   print what the device gives beside what the section says
  clz.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "clz"

TYPES = ["b32", "b64"]
WIDTH = {"b32": 32, "b64": 64}
# The destination: "destination d has type .u32", whatever the type.
DW = 32
DSTS = ["u32", "s32", "b32"]


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"u{w}", f"s{w}", f"b{w}"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
def fc(v): return ("flt", v)         # the bits of a floating-point constant: 0f... or 0d...
def dc(s): return ("dec", s)         # a decimal floating-point constant, as it is written
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `clz.t dst, a`. `dst` is a register (`reg`), the second component
    of a `.v2` register (`comp`), its first component (`first`), or the register of `a`
    (`same`). `a` is a register, a constant, or a component of a `.v2` register of the
    type (`("creg", v)`). `guard` is None, True (a guard that holds) or False (one that
    does not). `regs` are the types of the registers of `dst` and `a`. `fl` names the
    floating-point instruction that writes `a`: `ld.f32`, `add.f32`, `ld.f64` or
    `add.f64`."""
    return {"t": t, "a": a, "dst": dst, "guard": guard, "regs": regs or ("u32", t), "fl": fl}


def bits(t, o):
    """The source as an instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o
    assert kind in ("reg", "creg", "int", "warp", "flt", "dec")
    if kind == "dec":
        # A decimal floating-point constant is a double (4.5.2): with `.b64`, its bits.
        assert WIDTH[t] == 64
        return struct.unpack("<Q", struct.pack("<d", float(v)))[0]
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**WIDTH[t] - 1)


def text(t, o):
    kind, v = o
    if kind == "flt":
        return f"0f{v:08X}" if WIDTH[t] == 32 else f"0d{v:016X}"
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ", "dec": lambda: v}[kind]()


def name(k):
    t = k["t"]
    o = k["a"]
    kind = o[0]
    if kind == "reg":
        a = f"{bits(t, o):#x}"
        if k["fl"]:
            a += f" written by {k['fl']}"
    elif kind == "creg":
        a = f"{bits(t, o):#x} in a component"
    else:
        a = f"const {text(t, o)}"
    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the source"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == ("u32", t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"{OP}.{t} {a}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A, 0x11111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"] == "same":
        return bits(k["t"], k["a"]) & (2**DW - 1)
    return BEFORE


def block(t, a):
    """The semantics block of the section, as it is written:

    .u32  d = 0;
    if (.type == .b32)   { max = 32; mask = 0x80000000; }
    else                 { max = 64; mask = 0x8000000000000000; }
    while (d < max && (a&mask == 0) ) { d++; a = a << 1; }
    """
    mx = WIDTH[t]
    mask = 1 << (mx - 1)
    d = 0
    while d < mx and (a & mask) == 0:
        d += 1
        a = (a << 1) & (2**mx - 1)
    return d


def spec(k):
    """The result the section gives, as the bits of the destination."""
    if k["guard"] is False:
        return before(k)
    return block(k["t"], bits(k["t"], k["a"]))


def values(w):
    """The values of the source the forms are run with: zero, and the highest set bit at
    every position with the bits below it clear and with them set; patterns."""
    m = 2**w - 1
    out = [0]
    for p in range(w):
        out += [2**p, 2**(p + 1) - 1]
    out += [0xAAAAAAAAAAAAAAAA & m, 0x5555555555555555 & m, 0xDEADBEEFCAFEF00D & m,
            0x0123456789ABCDEF & m]
    return list(dict.fromkeys(out))


def consts(w):
    """Integer constants for a type of width `w`: values of the type, and ones whose low
    `w` bits are taken."""
    out = [0, 1, 2, 7, -1, -2, 2**(w - 1) - 1, 2**(w - 1), -2**(w - 1), 2**w - 1]
    if w < 64:
        out += [2**w, 2**w + 1, 2**w + 2**(w - 1), -2**w - 1, -2**(w - 1) - 1, 2**63, 2**64 - 1]
    else:
        out += [2**32, 2**32 - 1, -2**63 + 1]
    return list(dict.fromkeys(out))


# The bits of floating-point numbers: 1.0, -1.0, 3.0, 40.0, 1.5, 2^31 (2^63), and for the
# constants zero, negative zero and infinity. A count of the number converted to an integer
# differs from the count of its bits for each of the first six.
FLOATS = {32: [0x3F800000, 0xBF800000, 0x40400000, 0x42200000, 0x3FC00000, 0x4F000000],
          64: [0x3FF0000000000000, 0xBFF0000000000000, 0x4008000000000000,
               0x4044000000000000, 0x3FF8000000000000, 0x43E0000000000000]}
# Pairs of half-precision numbers: 1.0 and -3.0, 2^-24 (the smallest subnormal number) and
# 1.0, 3.0 and 5.0, 0.5 and 0.5.
HALVES = [0x3C00C200, 0x00013C00, 0x42004500, 0x38003800]
# Decimal constants with `.b64`: 1.5 (`0x3ff8000000000000`), 1000.0 (`0x408f400000000000`),
# -2.5 (`0xc004000000000000`) and 0.0.
DECIMALS = ["1.5", "1e3", "-2.5", "0.0"]
FLOAT_CONSTS = {32: [0x3F800000, 0x00000000, 0x80000000, 0x7F800000, 0x00000001],
                64: [0x3FF0000000000000, 0x0000000000000000, 0x8000000000000000,
                     0x7FF0000000000000, 0x0000000000000001]}

CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    big, odd = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m
    mid = 2**(w // 2) + 5
    # The highest set bit at every position, and zero, from a register of the type.
    for v in values(w):
        CASES.append(case(t, r(v)))
    # Constants.
    for k in consts(w):
        CASES.append(case(t, c(k)))
    CASES.append(case(t, WARP))
    for v in FLOAT_CONSTS[w]:
        CASES.append(case(t, fc(v)))
    if w == 64:
        # Decimal floating-point constants: `ptxas` takes them with `.b64` and refuses them
        # with `.b32` (`scripts/probes/instructions.sh`, `clz-decimal-constant`).
        for s in DECIMALS:
            CASES.append(case(t, dc(s)))
    # Registers of the other types of the size as the source, and of the three types
    # `ptxas` takes as the destination.
    for o in same_size(w) + [f"f{w}"] + (["f16x2"] if w == 32 else []):
        for v in (mid, 0, m):
            if o != t:
                CASES.append(case(t, r(v), regs=("u32", o)))
    for d in DSTS:
        for v in (mid, 0, odd):
            if d != "u32":
                CASES.append(case(t, r(v), regs=(d, t)))
                CASES.append(case(t, r(v), regs=(d, f"u{w}")))
    # A source that a floating-point instruction wrote: its bits are the value.
    fls = {32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}[w]
    for fl in fls:
        for v in FLOATS[w]:
            CASES += [case(t, r(v), regs=("u32", f"b{w}"), fl=fl),
                      case(t, r(v), regs=("u32", f"f{w}"), fl=fl)]
    if w == 32:
        # Two half-precision numbers, written by `add.rn.f16x2` of two negative zeros.
        for v in HALVES:
            CASES += [case(t, r(v), regs=("u32", "b32"), fl="add.f16x2"),
                      case(t, r(v), regs=("u32", "f16x2"), fl="add.f16x2")]
    # Guards, components of a vector register, the destination as the source.
    for v in (mid, 0):
        CASES += [case(t, r(v), guard=True), case(t, r(v), guard=False),
                  case(t, r(v), dst="comp"), case(t, r(v), dst="first"),
                  case(t, r(v), dst="comp", guard=True), case(t, r(v), dst="comp", guard=False),
                  case(t, r(v), dst="first", guard=True), case(t, r(v), dst="first", guard=False),
                  case(t, ("creg", v), regs=("u32", f"b{w}"))]
    CASES += [case(t, r(odd), dst="comp", regs=("b32", t)),
              case(t, c(-3), guard=True), case(t, c(-3), guard=False)]
    if w == 32:
        for d in DSTS:
            for v in (mid, 0, 1):
                CASES += [case(t, r(v), dst="same", regs=(d, d))]
            CASES += [case(t, r(mid), dst="same", guard=True, regs=(d, d)),
                      case(t, r(mid), dst="same", guard=False, regs=(d, d))]
# The examples of the section: `clz.b32 d, a;`, `clz.b64 cnt, X;  // cnt is .u32`.
CASES += [case("b32", r(0x00F00000)), case("b64", r(0x00000000F0000000))]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'clz.b32 0x10005 to a component under a false guard': (0x11111111, "D1"),
    'clz.b32 0x0 to a component under a false guard': (0x11111111, "D1"),
    'clz.b64 0x100000005 to a component under a false guard': (0x11111111, "D1"),
    'clz.b64 0x0 to a component under a false guard': (0x11111111, "D1"),
}

# Versions and targets at which `ptxas` is asked the two forms: the section says
# "introduced in PTX ISA version 2.0", "requires sm_20 or higher", so it takes them at each.
GATE_FORMS = ["clz.b32 %r, %x;", "clz.b64 %r, %d;"]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121")]


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; .reg .u32 %r; .reg .b64 %d; "
                         + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    dregs = sorted({k["regs"][0] for k in cases if k["dst"] in ("reg",)})
    aregs = sorted({k["regs"][1] for k in cases if k["a"][0] == "reg"})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")})
    avecs = sorted({k["regs"][1] for k in cases if k["a"][0] == "creg"})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32; .reg .b64 %o64;"]
    for t in dregs:
        lines.append(f" .reg .{t} %d_{t};")
    for t in aregs:
        lines.append(f" .reg .{t} %a_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t};")
    for t in avecs:
        lines.append(f" .reg .v2 .{t} %va_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        """Where the value is in memory: each value is there once."""
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(k):
        """The operand text of the source, and the lines that load it."""
        t, o = k["t"], k["a"]
        w = WIDTH[t]
        rt = k["regs"][1]
        if o[0] in ("int", "warp", "flt", "dec"):
            return text(t, o)
        if o[0] == "creg":
            reg = f"%a_{rt}"
            body.append(f" ld.global.b{w} {reg}, [%buf+{slot(bits(t, o))}];")
            vec = f"%va_{rt}"
            body.append(f" mov.b{w} {vec}.y, {reg}; mov.b{w} {vec}.x, 0x55;")
            return f"{vec}.y"
        reg = f"%a_{rt}"
        fl = k["fl"]
        if fl == "add.f16x2":
            # `ld` has no `.f16x2`: the bits are loaded, and `-0.0` is added to each half.
            body.append(f" ld.global.b32 {reg}, [%buf+{slot(o[1])}];")
            body.append(f" mov.b32 %o32, 0x80008000; add.rn.f16x2 {reg}, {reg}, %o32;")
            return reg
        if fl:
            body.append(f" ld.global.{fl[-3:]} {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                zero = "0f00000000" if fl.endswith("f32") else "0d0000000000000000"
                body.append(f" add.{fl[-3:]} {reg}, {reg}, {zero};")
            return reg
        # A load of the bit-size type goes into a register of any type of the size.
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(bits(t, o))}];")
        return reg

    for i, k in enumerate(cases):
        t = k["t"]
        rd = k["regs"][0]
        a = source(k)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": a}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %v_{rd}.{other}, {FIRST};")
        if k["dst"] != "same":
            body.append(f" mov.b32 {dst}, {before(k)};")
        body.append(f" {guard}{OP}.{t} {dst}, {a};")
        body.append(f" mov.b32 %o32, {dst}; st.global.b32 [%buf+OUT+{16 * i}], %o32;")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b32 %o32, %v_{rd}.{other}; st.global.b32 [%buf+OUT+{16 * i + 8}], %o32;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, f"{OP}.ptx"), os.path.join(TMP, f"{OP}.o")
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
        d, other = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((d & 0xFFFFFFFF, other & 0xFFFFFFFF))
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
        kept = k["dst"] not in ("comp", "first") or other == FIRST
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
    for form in GATE_FORMS:
        for v, tgt in GATE_AT:
            took = takes(form, v, tgt)
            spelling = form.split(" ")[0]
            if took:
                print(f"ok    ptxas, PTX {v}, sm_{tgt}: {spelling}: takes it")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {spelling}: rejects it, and the section says otherwise")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
