#!/usr/bin/env python3
"""`popc` on the device (PTX ISA 9.7.1.15).

```
popc.type  d, a;
.type = { .b32, .b64 };
```

"Count the number of one bits in a and place the resulting population count in 32-bit
destination register d. Operand a has the instruction type and destination d has type
.u32." This runs `popc` on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the section and not from the model. What the
device gives for the cases in which the instruction is executed and whose form the model
defines is written into `Tests/Instructions/PopcVectors.lean`
(`scripts/probes/popc-vectors.py`), where the model's value is checked against it; so the
device is compared with the spec as read here, and for those cases the model with the
device. The cases under a guard that does not hold are compared with the spec only.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does, for each of the two types:

* every single bit, every word with all bits but one, the words of the `k` low bits and of
  the `k` high bits for every `k` (so every count from 0 to the width, zero and all ones
  among them), and patterns of alternating bits, bytes and nibbles, and two of mixed bits,
  from registers;
* constants: within the type, negative ones, ones of `2^n` or more for `.b32` (an integer
  constant "is converted to the appropriate size", 4.5.1: its low `n` bits), `WARP_SZ`, and
  floating-point constants of the size of the type (`0f...` with `.b32`; `0d...` and a
  decimal one with `.b64`), whose bits are the operand;
* registers of every type of the size of the type as `a` (`.b32`, `.u32`, `.s32`, `.f32`
  and `.f16x2`; `.b64`, `.u64`, `.s64` and `.f64`) and of every integer and bit-size type of
  32 bits as `d` (`.u32`, `.s32`, `.b32`), with each type;
* `a` in a register that a floating-point instruction wrote: a `.b32` or `.f32` register
  written by `ld.global.f32` or `add.f32`, a `.b32` register written by `add.rn.f16x2`, a
  `.b64` or `.f64` register written by `ld.global.f64` or `add.f64`; the values are chosen
  so that the count of the bits differs from the count of the float converted to an
  integer (for `shl.b64` the assembler converts such a register, `docs/deviations.md`,
  D17);
* a guard that holds and one that does not, and a component of a `.v2` register as
  destination, the second and the first, with a guard and without: under a guard that is
  false the device leaves the value of the first component in the second
  (`docs/deviations.md`, D1); a component of a vector register as `a`;
* with `.b32`, the destination the same register as `a`, with a guard and without; and the
  two examples of the section.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

After the device, `ptxas` alone is asked whether it takes the two forms under versions
from PTX 7.0 and targets from `sm_75`: the section has `popc` from PTX 2.0 on `sm_20` and
higher, so on every version and target the project knows.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  popc.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  popc.py --record   print what the device gives beside what the section says
  popc.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "popc"

TYPES = ["b32", "b64"]
WIDTH = {"b32": 32, "b64": 64}
# The types of the registers `a` is run with, for each type: the first is the default.
# Every type of the size goes with a bit-size type (5.2.1).
AREGS = {"b32": ["b32", "u32", "s32", "f32", "f16x2"], "b64": ["b64", "u64", "s64", "f64"]}
# The types of the registers `d` is run with: "destination d has type .u32", and an integer
# or bit-size type of 32 bits goes with it.
DREGS = ["u32", "s32", "b32"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
def f32(bits): return ("f32", bits)  # `0f` and eight hex digits
def f64(bits): return ("f64", bits)  # `0d` and sixteen hex digits
def dec(text): return ("dec", text)  # a decimal floating-point constant
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `popc.t dst, a`. `dst` is a register (`reg`), the second component
    of a `.v2` register (`comp`), its first component (`first`), or the register of `a`
    (`same`, with `.b32` only). `a` is a register, a constant, or a component of a `.v2`
    register (`("creg", v)`). `guard` is None, True (a guard that holds) or False (one that
    does not). `regs` are the types of the registers of `d` and `a`. `fl` names the
    floating-point instruction that writes `a`: `ld.f32`, `add.f32`, `add.f16x2`, `ld.f64`
    or `add.f64`."""
    return {"t": t, "a": a, "dst": dst, "guard": guard, "regs": regs or ("u32", t), "fl": fl}


def bits(t, o):
    """`a` as the instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o
    w = WIDTH[t]
    if kind in ("reg", "creg", "int", "warp"):
        # 4.5.1: an integer constant is "converted to the appropriate size".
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
    kind = k["a"][0]
    if kind == "reg":
        a = f"{bits(t, k['a']):#x}" + (f" written by {k['fl']}" if k["fl"] else "")
    elif kind == "creg":
        a = f"{bits(t, k['a']):#x} in a component"
    else:
        a = f"const {text(k['a'])}"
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
        return bits(k["t"], k["a"])
    return BEFORE


def spec(k):
    """The result the section gives, as the bits of the 32-bit destination: the number of
    one bits of `a`. The semantics block of the section, run as it is written."""
    if k["guard"] is False:
        return before(k)
    a, d = bits(k["t"], k["a"]), 0
    while a != 0:
        if a & 0x1:
            d += 1
        a = a >> 1
    return d


def values(w):
    """The values of `a` from registers for a type of width `w`."""
    m = 2**w - 1
    out = []
    out += [1 << i for i in range(w)]                      # every single bit
    out += [m ^ (1 << i) for i in range(w)]                # all bits but one
    out += [2**k - 1 for k in range(w + 1)]                # the k low bits: 0 to all ones
    out += [m ^ (2**(w - k) - 1) for k in range(1, w)]     # the k high bits
    out += [p & m for p in [0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0xFF00FF00FF00FF00,
                            0x00FF00FF00FF00FF, 0xF0F0F0F0F0F0F0F0, 0x0F0F0F0F0F0F0F0F,
                            0xCCCCCCCCCCCCCCCC, 0x3333333333333333, 0x8000000000000001,
                            0x8000000180000001, 0x0000000100000001, 0xDEADBEEFCAFEF00D,
                            0x0123456789ABCDEF]]
    return list(dict.fromkeys(out))


def consts(w):
    """Integer constants for a type of width `w`: values of the type, and ones whose low `w`
    bits are taken."""
    out = [0, 1, 7, 255, -1, -2, 2**(w - 1), -2**(w - 1), 2**w - 1, 0xDEADBEEFCAFEF00D & (2**w - 1)]
    if w < 64:
        out += [2**w, 2**w + 3, 2**w + 2**(w - 1), -2**w - 1, -2**w, 2**63, 2**64 - 1,
                0xDEADBEEFCAFEF00D]
    else:
        out += [-2**63 + 1, 2**63 + 5]
    return list(dict.fromkeys(out))


# Values a floating-point instruction writes, for which the count of the bits and the count
# of the bits of the number converted to an integer differ: 1.0, -1.0, 40.0, 2^31, 1.5,
# the subnormal number 3 and an infinity; and for `add.rn.f16x2` the pair (1.0, -2.0).
FLOATS = {"ld.f32": [0x3F800000, 0xBF800000, 0x42200000, 0x4F000000, 0x3FC00000, 0x00000003,
                     0x7F800000],
          "add.f32": [0x3F800000, 0xBF800000, 0x42200000, 0x4F000000, 0x3FC00000, 0x00000003,
                      0x7F800000],
          "add.f16x2": [0x3C00C000, 0x3C003C00, 0x00030005],
          "ld.f64": [0x3FF0000000000000, 0xBFF0000000000000, 0x4044000000000000,
                     0x43E0000000000000, 0x0000000000000005, 0x7FF0000000000000],
          "add.f64": [0x3FF0000000000000, 0xBFF0000000000000, 0x4044000000000000,
                      0x43E0000000000000, 0x0000000000000005, 0x7FF0000000000000]}

CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    big, odd = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m
    for v in values(w):
        CASES.append(case(t, r(v)))
    for k in consts(w):
        CASES.append(case(t, c(k)))
    CASES.append(case(t, WARP))
    # Registers of every type of the size as `a`, and of 32 bits as `d`.
    for ra in AREGS[t]:
        for rd in DREGS:
            if (rd, ra) != ("u32", t):
                CASES.append(case(t, r(big), regs=(rd, ra)))
        if ra != t:
            CASES.append(case(t, r(odd), regs=("u32", ra)))
    # `a` written by a floating-point instruction.
    fls = ["ld.f32", "add.f32", "add.f16x2"] if w == 32 else ["ld.f64", "add.f64"]
    for fl in fls:
        kinds = [f"b{w}"] + ([] if fl == "add.f16x2" else [f"f{w}"])
        for ra in kinds:
            for v in FLOATS[fl]:
                CASES.append(case(t, r(v), regs=("u32", ra), fl=fl))
    # Guards, components of a vector register, the destination as the source.
    CASES += [case(t, r(big), guard=True), case(t, r(big), guard=False),
              case(t, c(-3), guard=True), case(t, c(-3), guard=False),
              case(t, r(big), dst="comp"), case(t, r(big), dst="first"),
              case(t, r(big), dst="comp", guard=True), case(t, r(big), dst="comp", guard=False),
              case(t, r(big), dst="first", guard=True), case(t, r(big), dst="first", guard=False),
              case(t, ("creg", big)), case(t, ("creg", m)),
              case(t, ("creg", odd), dst="comp")]
    for rd in ("s32", "b32"):
        CASES += [case(t, r(big), dst=dst, guard=g, regs=(rd, t))
                  for dst in ("comp", "first") for g in (None, True, False)]
    if t == "b32":
        CASES += [case(t, r(big), dst="same", regs=("b32", "b32")),
                  case(t, r(m), dst="same", regs=("u32", "u32")),
                  case(t, r(big), dst="same", guard=True, regs=("b32", "b32")),
                  case(t, r(big), dst="same", guard=False, regs=("b32", "b32"))]
# Floating-point constants of the size of the type: their bits.
CASES += [case("b32", f32(0x3F800000)), case("b32", f32(0xFFC00001)), case("b32", f32(0x80000000)),
          case("b32", f32(0x7F800000)),
          case("b64", f64(0x3FF8000000000000)), case("b64", f64(0x7FF8000000000001)),
          case("b64", f64(0x8000000000000000)), case("b64", dec("1.5")), case("b64", dec("0.1")),
          case("b64", dec("-2.5"))]
# The examples of the section: `popc.b32 d, a;` and `popc.b64 cnt, X;  // cnt is .u32`.
CASES += [case("b32", r(0xF0F0F0F1)), case("b64", r(0xFFFF0000FFFF0001))]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'popc.b32 0xcafef00d to a component under a false guard': (0x11111111, "D1"),
    'popc.b32 0xcafef00d to a component under a false guard with registers .s32, .b32': (0x11111111, "D1"),
    'popc.b32 0xcafef00d to a component under a false guard with registers .b32, .b32': (0x11111111, "D1"),
    'popc.b64 0xdeadbeefcafef00d to a component under a false guard': (0x11111111, "D1"),
    'popc.b64 0xdeadbeefcafef00d to a component under a false guard with registers .s32, .b64': (0x11111111, "D1"),
    'popc.b64 0xdeadbeefcafef00d to a component under a false guard with registers .b32, .b64': (0x11111111, "D1"),
}

# Versions and targets `ptxas` is asked about: the oldest version of the project, the
# oldest target this `ptxas` takes, and later ones.
GATE_FORMS = ["popc.b32 %r, %x;", "popc.b64 %r, %y;"]
GATE_AT = [("7.0", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "90a"), ("8.6", "100"),
           ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; .reg .b64 %y; .reg .u32 %r; "
                         + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{tgt}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")} |
                  {k["regs"][1] for k in cases if k["a"][0] == "creg"})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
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

    def source(k, rt):
        """The operand text of `a`, and the lines that load it."""
        o, w = k["a"], WIDTH[k["t"]]
        if o[0] in ("int", "warp", "f32", "f64", "dec"):
            return text(o)
        reg = f"%a_{rt}"
        if o[0] == "creg":
            load(w, reg, bits(k["t"], o))
            vec = f"%va_{rt}"
            body.append(f" mov.b{w} {vec}.y, {reg}; mov.b{w} {vec}.x, 0x55;")
            return f"{vec}.y"
        fl = k["fl"]
        if fl == "add.f16x2":
            # `ld` has no `.f16x2`: the bits are loaded, and two `-0.0` are added to them.
            load(w, reg, o[1])
            body.append(f" mov.b32 %o32, 0x80008000; add.rn.f16x2 {reg}, {reg}, %o32;")
            return reg
        if fl:
            body.append(f" ld.global.{fl[-3:]} {reg}, [%buf+{slot(o[1])}];")
            if fl.startswith("add"):
                zero = "0f00000000" if fl.endswith("f32") else "0d0000000000000000"
                body.append(f" add.{fl[-3:]} {reg}, {reg}, {zero};")
            return reg
        load(w, reg, bits(k["t"], o))
        return reg

    for i, k in enumerate(cases):
        t = k["t"]
        rd, ra = k["regs"]
        a = source(k, ra)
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
                print(f"FAIL  ptxas, PTX {v}, sm_{tgt}: {spelling}: rejects it, and the section has it from PTX 2.0 on sm_20")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
