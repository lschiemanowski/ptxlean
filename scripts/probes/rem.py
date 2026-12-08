#!/usr/bin/env python3
"""Integer `rem` on the device (PTX ISA 9.7.1.10).

```
rem.type  d, a, b;     .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
```

"Divides a by b, store the remainder in d": `d = a % b`. "The behavior for negative
numbers is machine-dependent and depends on whether divide rounds toward zero or negative
infinity. Division by zero yields an unspecified, machine-specific value." This runs `rem`
on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is
of, and compares every result with what the section says. The reference is computed here,
from the text of the spec and not from the model, of the two values read as signed numbers
for a signed type and as unsigned ones for an unsigned type:

* the remainder of the quotient rounded toward zero (`truncated`), the `%` of C, which
  has the sign of the dividend, and that of the quotient rounded toward negative infinity
  (`floored`), which has the sign of the divisor. Where the two are the same value the
  section gives it; where they differ (a signed type, a dividend and a divisor of opposite
  signs, and a remainder that is not zero) the section allows either, and the device must
  give one of them. Which one it gives is an observation and not the section: it is
  compared with `truncated`, what the device was seen to give, so that a later toolkit that
  changes it is noticed (`two_ways`).

What the device gives for the cases in which the instruction is executed, whose form the
model defines and whose result the section determines or leaves between the two
remainders is written into `Tests/Instructions/RemIntVectors.lean`
(`scripts/probes/rem-vectors.py`), where the model is checked to allow it.

**The two cases the section does not determine.** A divisor of zero ("an unspecified,
machine-specific value"), where the model asks the oracle; and for a signed type the
smallest number divided by -1, whose quotient `2^(n-1)` is no value of the type, which has
no defined behaviour in the model (the `/` and `%` of C, 9.6). Here both are compared with
what the device was seen to give (`open_result`, an observation and not the definition):

* a divisor of zero gives all ones (`2^n - 1`), for each of the six types and whatever
  the dividend: for a signed type that is -1, also where the dividend is negative;
* the smallest signed number by -1 gives 0, which both remainders are.

Neither kind is a row of the vectors (`rem-vectors.py`).

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does:

* for each of the six types, every pair of the values of `edges(n)`, from registers: 0,
  1, 2, 3, the largest and the smallest number of the type signed and unsigned and their
  neighbours, the edges of half the width, patterns of alternating bits, and two of mixed
  bits; among them a divisor of zero with every dividend of the list, and the smallest
  signed number by -1;
* every combination of signs: `7`, `-7`, `6`, `-6`, `1`, `-1` by `2`, `-2`, `3`, `-3`,
  `7`, `-7` and `1`, `-1`;
* constants as either source and as both: within the type, at its edges, and ones that are
  not values of the type (negative ones for an unsigned type, ones of `2^n` or more), of
  which an integer constant gives its low `n` bits ("converted to the appropriate size",
  4.5.1); a constant divisor of zero, with a dividend in a register and a constant one;
  `WARP_SZ`;
* registers of every integer and bit-size type of the size as the sources and as the
  destination: the type of the instruction, and not of the register, says whether the
  remainder is signed;
* a source in a register of the bit-size type that a floating-point instruction wrote
  (`ld.global.f32`, `add.f32`, `ld.global.f64`, `add.f64`, and `add.rn.f16` of `-0.0`), as
  the dividend and as the divisor; for `shl.b64` the assembler converts such a register
  (`docs/deviations.md`, D17);
* a guard that holds and one that does not, also with a divisor of zero, and a component
  of a vector register as destination, with a guard and without: under a guard that is
  false the device leaves the value of the first component in the second
  (`docs/deviations.md`, D1); components of a vector register as the sources (with a
  64-bit type `ptxas` takes no component, `scripts/probes/instructions.sh`);
* the destination as the dividend and as the divisor, and one register as both sources.

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-08, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  rem.py            compare with the spec, the rule of the open cases and the recorded deviations; exit status 1 on a difference
  rem.py --record   print what the device gives beside what the section says
  rem.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

TYPES = ["u16", "u32", "u64", "s16", "s32", "s64"]
WIDTH = {t: int(t[1:]) for t in TYPES}


def same_size(w):
    """The integer and bit-size types of the width `w`."""
    return [f"u{w}", f"s{w}", f"b{w}"]


def r(v): return ("reg", v)
def c(v): return ("int", v)          # an integer constant, written in decimal
WARP = ("warp", 32)                  # the predefined constant `WARP_SZ`


def case(t, a, b, dst="reg", guard=None, regs=None, fl=None):
    """One instruction: `rem.t dst, a, b`. `dst` is a register (`reg`), the second
    component of a `.v2` register (`comp`), its first component (`first`), the register of
    `a` (`same`) or that of `b` (`sameb`). `a` and `b` are registers, constants,
    `"comp"`-marked registers (a component of a `.v2` register: `("creg", v)`), or `b` is
    `"a"`: the register of `a`. `guard` is None, True (a guard that holds) or False (one
    that does not). `regs` are the types of the registers of `dst`, `a` and `b`. `fl` is
    `(which, instruction)`: the source `a` or `b`, a register of the bit-size type, is
    written by the floating-point instruction `ld.f32`, `add.f32`, `ld.f64`, `add.f64` or
    `add.f16`."""
    return {"t": t, "a": a, "b": b, "dst": dst, "guard": guard,
            "regs": regs or (t, t, t), "fl": fl}


def bits(t, o):
    """A source as an instruction of type `t` reads it, by the spec, as bits."""
    kind, v = o
    assert kind in ("reg", "creg", "int", "warp")
    # 4.5.1: an integer constant is "converted to the appropriate size".
    return v & (2**WIDTH[t] - 1)


def number(t, o):
    """A source as a number: signed for a signed type."""
    v, w = bits(t, o), WIDTH[t]
    return v - 2**w if t[0] == "s" and v >= 2**(w - 1) else v


def text(o):
    kind, v = o
    return {"int": lambda: str(v), "warp": lambda: "WARP_SZ"}[kind]()


def divisor(k):
    return k["a"] if k["b"] == "a" else k["b"]


def name(k):
    t = k["t"]

    def op(o, which):
        if o == "a":
            return "itself"
        kind = o[0]
        if kind == "reg":
            s = f"{bits(t, o):#x}"
            if k["fl"] and k["fl"][0] == which:
                s += f" written by {k['fl'][1]}"
            return s
        if kind == "creg":
            return f"{bits(t, o):#x} in a component"
        return f"const {text(o)}"

    where = {"reg": "", "comp": " to a component", "first": " to the first component",
             "same": " to the dividend", "sameb": " to the divisor"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (t, t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"rem.{t} {op(k['a'], 'a')} by {op(k['b'], 'b')}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A0D0C0B0A, 0x1111111111111111


def before(k):
    """What the destination holds before the instruction."""
    if k["dst"] == "same":
        return bits(k["t"], k["a"])
    if k["dst"] == "sameb":
        return bits(k["t"], k["b"])
    return BEFORE & (2**WIDTH[k["t"]] - 1)


def is_open(k):
    """The section does not determine the result: a divisor of zero, or the smallest
    signed number divided by -1."""
    t, w = k["t"], WIDTH[k["t"]]
    x, y = number(t, k["a"]), number(t, divisor(k))
    return y == 0 or (t[0] == "s" and x == -2**(w - 1) and y == -1)


def remainders(t, x, y):
    """The two remainders of `x` by `y`, numbers of the type `t`: of the quotient rounded
    toward zero (the sign of the dividend, the `%` of C), and of the quotient rounded toward
    negative infinity (the sign of the divisor), as bits."""
    w = WIDTH[t]
    q = abs(x) // abs(y)
    if (x < 0) != (y < 0):
        q = -q
    truncated = x - q * y
    floored = x - (x // y) * y
    return truncated & (2**w - 1), floored & (2**w - 1)


def spec(k):
    """The results the section allows, as the bits of the destination: `d = a % b`, one of
    the two remainders, which are often one value; None where the section does not
    determine the result."""
    if k["guard"] is False:
        return [before(k)]
    if is_open(k):
        return None
    t = k["t"]
    return list(dict.fromkeys(remainders(t, number(t, k["a"]), number(t, divisor(k)))))


def observed(k):
    """Where the section allows two remainders, the one the device was seen to give
    (2026-12-08, RTX 5090, CUDA 13.2, `ptxas -O0`): that of the quotient rounded toward
    zero, the `%` of C. An observation, not the definition."""
    t = k["t"]
    return remainders(t, number(t, k["a"]), number(t, divisor(k)))[0]


def open_result(k):
    """What the device was seen to give where the section does not determine the result
    (2026-12-08, RTX 5090, CUDA 13.2, `ptxas -O0`): an observation, not the definition."""
    t, w = k["t"], WIDTH[k["t"]]
    x, y = number(t, k["a"]), number(t, divisor(k))
    if y == 0:
        return 2**w - 1
    return 0


def edges(w):
    """The values of a type of width `w` the forms are run with, in pairs."""
    m = 2**w - 1
    return list(dict.fromkeys(v & m for v in [
        0, 1, 2, 3, 2**(w // 2) - 1, 2**(w // 2), 2**(w // 2) + 1, 2**(w - 1) - 1,
        2**(w - 1), 2**(w - 1) + 1, 2**w - 1, 2**w - 2, 0xAAAAAAAAAAAAAAAA,
        0x5555555555555555, 0xDEADBEEFCAFEF00D, 0x0123456789ABCDEF]))


def consts(w):
    """Constants for a type of width `w`: values of the type, and ones whose low `w` bits
    are taken."""
    out = [0, 1, 2, -1, -2, 7, 2**(w - 1) - 1, 2**(w - 1), -2**(w - 1), 2**w - 1]
    if w < 64:
        out += [2**w, 2**w + 3, 2**w + 2**(w - 1), -2**w - 1, -2**(w - 1) - 1, 2**63, 2**64 - 1]
    else:
        out += [-2**63 + 1, 2**63 + 5]
    return list(dict.fromkeys(out))


CASES = []
for t in TYPES:
    w = WIDTH[t]
    m = 2**w - 1
    big, odd = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m
    small = 0x2B5 & m
    # Every pair of the edges, from registers.
    for x in edges(w):
        for y in edges(w):
            CASES.append(case(t, r(x), r(y)))
    # Every combination of signs: where they differ, the two remainders differ too.
    for x in (7, -7, 6, -6, 1, -1):
        for y in (2, -2, 3, -3, 7, -7, 1, -1):
            CASES.append(case(t, r(x & m), r(y & m)))
    # Constants as either source, and as both; a constant divisor of zero.
    for k in consts(w):
        CASES += [case(t, r(big), c(k)), case(t, c(k), r(small))]
    for k in (-1, 3, 2**(w - 1), 2**w - 1, 0) + ((2**w + 5,) if w < 64 else ()):
        for k2 in (-1, 5, 2**(w - 1), 2**w - 1, 0) + ((2**w,) if w < 64 else ()):
            CASES.append(case(t, c(k), c(k2)))
    for x in (0, 1, 7, 2**(w - 1), m):
        CASES.append(case(t, r(x), c(0)))
    CASES += [case(t, c(-7), r(0)), case(t, c(7), r(0)),
              case(t, r(2**(w - 1)), c(-1)), case(t, c(-2**(w - 1)), r(m))]
    CASES += [case(t, WARP, r(small)), case(t, r(big), WARP), case(t, WARP, r(0))]
    # Registers of the other integer and bit-size types of the size.
    for o in same_size(w):
        for d in same_size(w):
            if (d, o) != (t, t):
                CASES.append(case(t, r(m), r(odd), regs=(d, o, o)))
        if o != t:
            CASES += [case(t, r(m), r(odd), regs=(t, o, t)),
                      case(t, r(odd), r(m), regs=(t, t, o)),
                      case(t, r(m), r(0), regs=(t, o, o))]
    # A source that a floating-point instruction wrote, in a register of the bit-size
    # type: its bits are the value, as the dividend and as the divisor.
    fls = {16: ["add.f16"], 32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}[w]
    vals = {16: [0x4200, 0xBC00, 0x3C00], 32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000],
            64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000]}[w]
    for fl in fls:
        for v in vals:
            CASES.append(case(t, r(v), r(small), regs=(t, f"b{w}", t), fl=("a", fl)))
            CASES.append(case(t, r(big), r(v), regs=(t, t, f"b{w}"), fl=("b", fl)))
    # Guards, components of a vector register, the destination as a source.
    CASES += [case(t, r(big), r(odd), guard=True),
              case(t, r(big), r(odd), guard=False),
              case(t, r(big), r(0), guard=True),
              case(t, r(big), r(0), guard=False),
              case(t, c(-3), c(7), guard=True), case(t, c(-3), c(7), guard=False),
              case(t, r(big), "a"), case(t, r(m), "a"), case(t, r(0), "a"),
              case(t, r(big), r(small), dst="same"),
              case(t, r(big), r(small), dst="same", guard=True),
              case(t, r(big), r(small), dst="same", guard=False),
              case(t, r(big), r(small), dst="sameb"),
              case(t, r(big), r(small), dst="sameb", guard=True),
              case(t, r(big), r(small), dst="sameb", guard=False),
              case(t, r(big), r(0), dst="sameb")]
    # A component of a vector register, as destination and as the sources. With a 64-bit
    # type `ptxas` refuses a component as any operand of `rem`, as of `div` ("Parsing error near '.y'"
    # in its `<builtin>`), and the module is not assembled: `scripts/probes/instructions.sh`.
    if w < 64:
        CASES += [case(t, r(big), r(small), dst="comp"), case(t, r(big), r(small), dst="first"),
                  case(t, r(big), r(small), dst="comp", guard=True),
                  case(t, r(big), r(small), dst="comp", guard=False),
                  case(t, r(big), r(small), dst="first", guard=True),
                  case(t, r(big), r(small), dst="first", guard=False),
                  case(t, r(big), r(0), dst="comp"),
                  case(t, ("creg", big), ("creg", small)),
                  case(t, ("creg", m), r(odd)),
                  case(t, r(m), ("creg", 0))]
# The example of the section, `rem.s32 x,x,8;`, with -123, 123 and -128: the destination is
# the dividend, the divisor a constant.
CASES += [case("s32", r(0xFFFFFF85), c(8), dst="same"), case("s32", r(123), c(8), dst="same"),
          case("s32", r(0xFFFFFF80), c(8), dst="same")]

# A case is there once: the lists above meet where a value of one is an edge of another.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says. With a
    # 64-bit type a component is no operand for `ptxas`, so the case is not there.
    'rem.u16 0xf00d by 0x2b5 to a component under a false guard': (0x1111, "D1"),
    'rem.u32 0xcafef00d by 0x2b5 to a component under a false guard': (0x11111111, "D1"),
    'rem.s16 0xf00d by 0x2b5 to a component under a false guard': (0x1111, "D1"),
    'rem.s32 0xcafef00d by 0x2b5 to a component under a false guard': (0x11111111, "D1"),
}


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector register, which the instruction does not
    name."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vecs = sorted({k["regs"][0] for k in cases if k["dst"] in ("comp", "first")} |
                  {k["regs"][1] for k in cases if "creg" in (k["a"][0], k["b"][0] if k["b"] != "a" else "")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
    for t in vecs:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t};")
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
            load(w, reg, bits(k["t"], o))
            comp = "y" if which == "a" else "x"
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
        load(w, reg, bits(k["t"], o))
        return reg

    for i, k in enumerate(cases):
        t = k["t"]
        dw = WIDTH[t]
        rd, ra, rb = k["regs"]
        a = source(k, k["a"], "a", ra)
        b = a if k["b"] == "a" else source(k, k["b"], "b", rb)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = {"reg": f"%d_{rd}", "same": a, "sameb": b}.get(k["dst"], f"%v_{rd}.{written}")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %v_{rd}.{other}, {FIRST & (2**dw - 1)};")
        if k["dst"] not in ("same", "sameb"):
            body.append(f" mov.b{dw} {dst}, {before(k)};")
        body.append(f" {guard}rem.{t} {dst}, {a}, {b};")
        body.append(f" mov.b{dw} %o{dw}, {dst}; st.global.b{dw} [%buf+OUT+{16 * i}], %o{dw};")
        if k["dst"] in ("comp", "first"):
            body.append(f" mov.b{dw} %o{dw}, %v_{rd}.{other}; st.global.b{dw} [%buf+OUT+{16 * i + 8}], %o{dw};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    src, image = os.path.join(TMP, "rem.ptx"), os.path.join(TMP, "rem.o")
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
    the vector register where the destination is a component."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    return list(zip(CASES, run(CASES, runner, opt)))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail, used, seen_names, opened, two = 0, set(), set(), 0, 0
    for k, (d, other) in observe(opt):
        n, allowed = name(k), spec(k)
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        dw = WIDTH[k["t"]]
        kept = k["dst"] not in ("comp", "first") or other == FIRST & (2**dw - 1)
        if allowed is None:
            # The section does not determine the result: what the device was seen to give.
            opened += 1
            allowed, want = [open_result(k)], open_result(k)
            tag = "   (open: the section does not determine it)"
        elif len(allowed) == 2:
            # The section allows either remainder: the device must give one of them, and
            # gave the truncated one when this was written.
            two += 1
            want = observed(k)
            tag = f"   (two ways: the section allows {allowed[0]:#x} and {allowed[1]:#x})"
        else:
            want, tag = allowed[0], ""
        if "--record" in sys.argv:
            mark = "" if d == want and kept else "   <-- differs"
            print(f"    {n!r}: {d:#x},   {'recorded' if tag else 'the section gives'} {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") + mark + tag)
        elif n in DEVIATES:
            used.add(n)
            seen, entry = DEVIATES[n]
            # The destination is what was recorded, and the other component keeps its
            # value: a deviation is the one that was seen, and no more.
            if d == seen and d not in allowed and kept:
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {seen:#x}, the section gives {want:#x}" +
                      ("" if kept else f"; the other component is {other:#x}"))
                fail = 1
        elif d in allowed and d == want and kept:
            print(f"ok    {n}" + (f"   (the device gives {d:#x}, as recorded)" + tag if tag else ""))
        else:
            what = "was recorded" if tag else "the section gives"
            print(f"FAIL  {n}: the device gives {d:#x}, {what} {want:#x}" +
                  ("" if kept else f"; the other component is {other:#x}") + tag)
            fail = 1
    if "--record" not in sys.argv:
        for n in sorted(set(DEVIATES) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
    if "--record" in sys.argv:
        print(f"#     {len(CASES)} cases, of which {opened} the section does not determine and {two} it leaves between two remainders")
    return fail


if __name__ == "__main__":
    sys.exit(main())
