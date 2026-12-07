#!/usr/bin/env python3
"""Integer `sub` on the device, at the edges of its types (PTX ISA 9.7.1.2).

"Performs subtraction and writes the resulting value into a destination register." With
`.sat` the result is limited "to MININT..MAXINT (no overflow) for the size and signedness
of the operation"; for `.u8x4` and `.s8x4` the four quarter words are subtracted "in
parallel". This runs `sub` on the local GPU, the module assembled by `ptxas -O0`, which is
the toolchain the model is of, and compares every result with what the section says. The
reference is computed here, from the text of the section and not from the model. What the
device gives for the cases whose form the model defines is written into
`Tests/Instructions/SubVectors.lean` (`scripts/probes/sub-vectors.py`), where the model's
value is checked against it; so the device is compared with the spec as read here, and
the model with the device.

What random programs (`lake exe instrfuzz`) do not reach, and this does:

* `sub.sat.s32` at the ends of the range, with registers, with a constant as either
  source, and with two constants: every pair of the 11 constants of `GRID`, because the
  device does not give the limited sum for `add.sat.s32` of some pairs of constants
  (`docs/deviations.md`, D14). For `sub` it gives the limited difference for all of them;
* `.sat` and a guard with a component of a vector register as destination, the two kinds
  of write the device does not do as the spec says for `add` (`docs/deviations.md`, D1 and
  D2). The second component and the first are written. Under a guard that is false the
  second gets the value of the first, and the first keeps its value, as the spec says;
  with `.sat` the difference is not limited in either;
* `sub.u8x4`, `sub.s8x4` and their `.sat` forms, which are from PTX 9.2 and "supported on
  following family-specific architectures: `sm_107f` [...], `sm_120f` or higher in the same
  family": the kernel for them has `.target sm_120f`, which the RTX 5090 runs;
* the scalar types at their edges, as a base line.

A register operand is loaded from memory, so that the assembler does not know its value.

After the device, `ptxas` alone is asked from which version and for which targets it takes
the packed forms (`GATE_FORMS`), which is compared with what the section says of them.
`sm_107f`, the other family the section names, this `ptxas` does not know. And it is
asked for `sub.u16x2` and `sub.s16x2`, which the section does not have and `ptxas` takes,
under the versions and targets of `EXTRA_AT`; the model says they are not PTX
(`STRICTER`), and this records how far the assembler's acceptance was seen to go.

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed (2026-12-07, RTX 5090, CUDA 13.2) and the entry of
`docs/deviations.md`; the model does not define those forms. Such a case is `ok` as long
as the device gives what was recorded, and fails when a later toolkit changes it, so that
the form can then be defined.

  sub.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  sub.py --record   print what the device gives beside what the section says
  sub.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
MIN, MAX = -2**31, 2**31 - 1

WIDTH = {"u16": 16, "u32": 32, "u64": 64, "s16": 16, "s32": 32, "s64": 64, "u8x4": 32, "s8x4": 32}
# The type of the registers an instruction of the type takes: "operands d, a and b have
# type .b32" for the packed types.
REG = {t: ("b32" if t.endswith("x4") else t) for t in WIDTH}


def r(v): return ("reg", v)
def c(v): return ("const", v)


def case(t, a, b, sat=False, dst="reg", guard=None, last=False):
    """One instruction: `sub{.sat}.t dst, a, b`, with `.sat` after the type if `last`.
    `dst` is a register (`reg`), the second component of a vector register (`comp`) or
    its first component (`first`);
    `guard` is None, True (a guard that holds) or False (one that does not)."""
    return {"t": t, "a": a, "b": b, "sat": sat, "dst": dst, "guard": guard, "last": last}


def name(k):
    mods = ("sub." + k["t"] + ".sat") if k["sat"] and k["last"] else \
           ("sub.sat." + k["t"]) if k["sat"] else "sub." + k["t"]
    fmt = lambda o: (f"{o[1] & (2**WIDTH[k['t']] - 1):#x}" if o[0] == "reg" else f"const {o[1]}")
    where = {"reg": "", "comp": " to a component", "first": " to the first component"}[k["dst"]]
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    return f"{mods} {fmt(k['a'])}, {fmt(k['b'])}{where}{g}"


# What a destination holds before a guarded instruction, and the other component of the
# vector register: the first where the second is written, the second where the first is.
BEFORE, FIRST = 0x0D0C0B0A, 0x11111111


def spec(k):
    """The result the section gives, as the bits of the destination."""
    w, t = WIDTH[k["t"]], k["t"]
    if k["guard"] is False:
        return BEFORE & (2**w - 1)
    a, b = k["a"][1] & (2**w - 1), k["b"][1] & (2**w - 1)
    signed = lambda v, n: v - 2**n if v >= 2**(n - 1) else v
    if t.endswith("x4"):
        out = 0
        for i in range(4):
            x, y = (a >> 8 * i) & 0xff, (b >> 8 * i) & 0xff
            if not k["sat"]:
                d = (x - y) & 0xff
            elif t == "u8x4":
                d = max(0, min(255, x - y))
            else:
                d = max(-128, min(127, signed(x, 8) - signed(y, 8))) & 0xff
            out |= d << 8 * i
        return out
    if k["sat"]:
        assert t == "s32"
        return max(MIN, min(MAX, signed(a, 32) - signed(b, 32))) & 0xffffffff
    return (a - b) & (2**w - 1)


S32 = [(MAX, -1), (MIN, 1), (MIN, MIN), (0, MIN), (-1, MIN), (MAX, MIN), (MIN, MAX), (5, 7),
       (-2, MAX), (MAX, MAX), (0, 1), (1, MIN), (-2147483647, 2), (2**30, -2**30)]

CASES = []
# The scalar types at their edges, without `.sat`: the difference, cut to the type.
for t in ["u16", "u32", "u64", "s16", "s32", "s64"]:
    w = WIDTH[t]
    for a, b in [(0, 1), (2**(w - 1), 1), (2**(w - 1) - 1, -1), (5, 7), (2**w - 1, 2**w - 1)]:
        CASES += [case(t, r(a), r(b)), case(t, r(a), c(b if b < 2**63 else b - 2**64)),
                  case(t, c(a if a < 2**63 else a - 2**64), r(b))]
    CASES += [case(t, c(1), c(2)), case(t, r(5), r(7), dst="comp"),
              case(t, r(5), r(7), guard=True), case(t, r(5), r(7), guard=False),
              case(t, r(5), r(7), dst="comp", guard=True),
              case(t, r(5), r(7), dst="comp", guard=False),
              case(t, r(5), r(7), dst="first"), case(t, r(5), r(7), dst="first", guard=True),
              case(t, r(5), r(7), dst="first", guard=False)]
# `sub.sat.s32`: registers, a constant as either source, two constants.
for a, b in S32:
    CASES += [case("s32", r(a), r(b), sat=True), case("s32", r(a), c(b), sat=True),
              case("s32", c(a), r(b), sat=True), case("s32", c(a), c(b), sat=True)]
# Two constants: every pair of these.
GRID = [MIN, MIN + 1, -65536, -2, -1, 0, 1, 2, 65536, MAX - 1, MAX]
CASES += [case("s32", c(a), c(b), sat=True) for a in GRID for b in GRID if (a, b) not in S32]
CASES += [case("s32", r(MIN), r(1), sat=True, last=True),
          case("s32", r(MIN), r(1), sat=True, dst="comp"),
          case("s32", r(MAX), r(-1), sat=True, dst="comp"),
          case("s32", r(5), r(7), sat=True, dst="comp"),
          case("s32", r(MIN), r(1), sat=True, dst="first"),
          case("s32", r(MAX), r(-1), sat=True, dst="first"),
          case("s32", r(MIN), r(1), sat=True, guard=True),
          case("s32", r(MIN), r(1), sat=True, guard=False)]
# The packed types: each quarter word alone, no borrow from one into the next.
PACKED = [(0x04030201, 0x01010101), (0x00000000, 0x01010101), (0x00010000, 0x00000100),
          (0x80808080, 0x01010101), (0x7f7f7f7f, 0xffffffff), (0x807f00ff, 0x7f80ff01),
          (0xff00ff00, 0x00ff00ff), (0x10203040, 0x40302010), (0x80000000, 0x00000080),
          (0x7f000000, 0x80000000), (0x12345678, 0x12345678), (0x0180fe7f, 0xff7f0280)]
for t in ["u8x4", "s8x4"]:
    for a, b in PACKED:
        CASES += [case(t, r(a), r(b)), case(t, r(a), r(b), sat=True)]
    a, b = PACKED[5]
    CASES += [case(t, r(a), r(b), sat=True, last=True),
              case(t, r(a), r(b), dst="comp"), case(t, r(a), r(b), sat=True, dst="comp"),
              case(t, r(a), r(b), guard=True), case(t, r(a), r(b), guard=False),
              case(t, r(a), r(b), sat=True, guard=True), case(t, r(a), r(b), sat=True, guard=False),
              case(t, r(a), r(b), dst="comp", guard=True),
              case(t, r(a), r(b), dst="comp", guard=False),
              case(t, r(a), r(b), dst="first"), case(t, r(a), r(b), sat=True, dst="first"),
              case(t, r(a), r(b), dst="first", guard=True),
              case(t, r(a), r(b), dst="first", guard=False)]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, a component other than the first gets the value of
    # the first.
    'sub.u16 0x5, 0x7 to a component under a false guard': (0x1111, "D1"),
    'sub.u32 0x5, 0x7 to a component under a false guard': (0x11111111, "D1"),
    'sub.u64 0x5, 0x7 to a component under a false guard': (0x11111111, "D1"),
    'sub.s16 0x5, 0x7 to a component under a false guard': (0x1111, "D1"),
    'sub.s32 0x5, 0x7 to a component under a false guard': (0x11111111, "D1"),
    'sub.s64 0x5, 0x7 to a component under a false guard': (0x11111111, "D1"),
    'sub.u8x4 0x807f00ff, 0x7f80ff01 to a component under a false guard': (0x11111111, "D1"),
    'sub.s8x4 0x807f00ff, 0x7f80ff01 to a component under a false guard': (0x11111111, "D1"),
    # D2: with a component as destination the difference is cut and not limited.
    'sub.sat.s32 0x80000000, 0x1 to a component': (0x7fffffff, "D2"),
    'sub.sat.s32 0x7fffffff, 0xffffffff to a component': (0x80000000, "D2"),
    'sub.sat.u8x4 0x807f00ff, 0x7f80ff01 to a component': (0x01ff01fe, "D2"),
    'sub.sat.s8x4 0x807f00ff, 0x7f80ff01 to a component': (0x01ff01fe, "D2"),
    # D2 for the first component, which under a false guard keeps its value.
    'sub.sat.s32 0x80000000, 0x1 to the first component': (0x7fffffff, "D2"),
    'sub.sat.s32 0x7fffffff, 0xffffffff to the first component': (0x80000000, "D2"),
    'sub.sat.u8x4 0x807f00ff, 0x7f80ff01 to the first component': (0x01ff01fe, "D2"),
    'sub.sat.s8x4 0x807f00ff, 0x7f80ff01 to the first component': (0x01ff01fe, "D2"),
}

# From which version and for which targets `ptxas` takes a form. The section: "sub.u8x4,
# sub.s8x4 introduced in PTX ISA version 9.2", and "supported on following family-specific
# architectures: sm_107f or higher in the same family, sm_120f or higher in the same
# family"; the rest "introduced in PTX ISA version 1.0" and "supported on all target
# architectures". An architecture-specific target (`sm_120a`) has the features of its
# family (`TargetRule.family`, `PTXLean/Core/Config/Availability.lean`).
GATE_FORMS = ["sub.u8x4 %x, %x, %x;", "sub.sat.s8x4 %x, %x, %x;", "sub.sat.s32 %s, %s, %s;"]
GATE_VERSIONS = ["9.1", "9.2"]
GATE_TARGETS = ["100f", "110f", "120", "120f", "120a", "121", "121f", "121a"]


def gate_spec(form, version, target):
    """Whether the section has the form under the version and for the target."""
    if "x4" not in form:
        return True
    return version == "9.2" and target[:2] == "12" and target[-1] in "fa"


# What `ptxas` takes and the section does not have: the packed types of two half words,
# which `add` has (9.7.1.1). The model says invalid (`STRICTER`). Recorded 2026-12-07:
# `ptxas` takes both under every version and target here, and asks for no feature.
EXTRA_FORMS = ["sub.u16x2 %x, %x, %x;", "sub.s16x2 %x, %x, %x;"]
EXTRA_AT = [("6.3", "75"), ("7.0", "80"), ("7.8", "90"), ("8.0", "80"), ("8.0", "90"),
            ("9.1", "120"), ("9.2", "75"), ("9.2", "120"), ("9.2", "120f"), ("9.2", "121a")]


def takes(form, version, target):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target sm_{target}\n.address_size 64\n"
                         ".visible .entry k() { .reg .b32 %x; .reg .s32 %s; " + form + " ret; }\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{target}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def gates():
    """What `ptxas` says of each form under each version and target."""
    return [(form, v, t, takes(form, v, t))
            for form in GATE_FORMS for v in GATE_VERSIONS for t in GATE_TARGETS]


def kernel(cases, target):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: the destination, and for a
    component the other component of its vector, which the instruction does not name."""
    regs = sorted({REG[k["t"]] for k in cases})
    lines = [".version 9.2", f".target {target}", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {", " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %x_{t}, %y_{t}; .reg .v2 .{t} %v_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []
    for i, k in enumerate(cases):
        t, rt = k["t"], REG[k["t"]]
        w = WIDTH[t]
        ops = []
        for reg, (kind, v) in ((f"%x_{rt}", k["a"]), (f"%y_{rt}", k["b"])):
            if kind == "reg":
                body.append(f" ld.global.{rt} {reg}, [%buf+{8 * len(mem)}];")
                mem.append(v & (2**w - 1))
                ops.append(reg)
            else:
                ops.append(str(v))
        mods = f"{t}.sat" if k["sat"] and k["last"] else f"sat.{t}" if k["sat"] else t
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        written, other = ("x", "y") if k["dst"] == "first" else ("y", "x")
        dst = f"%d_{rt}" if k["dst"] == "reg" else f"%v_{rt}.{written}"
        before, first = BEFORE & (2**w - 1), FIRST & (2**w - 1)
        body.append(f" mov.{rt} %v_{rt}.{other}, {first}; mov.{rt} {dst}, {before};")
        body.append(f" {guard}sub.{mods} {dst}, {ops[0]}, {ops[1]};")
        if k["dst"] != "reg":
            body.append(f" mov.{rt} %d_{rt}, %v_{rt}.{written};")
        body.append(f" st.global.{rt} [%buf+OUT+{16 * i}], %d_{rt};")
        body.append(f" mov.{rt} %d_{rt}, %v_{rt}.{other}; st.global.{rt} [%buf+OUT+{16 * i + 8}], %d_{rt};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re_offsets(l) for l in lines]
    return "\n".join(lines) + "\n", mem, out


def re_offsets(line):
    """`[%buf+A+B]` as one offset."""
    import re
    return re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", line)


def run(cases, target, runner, opt="-O0"):
    """What the device gives for each case: the destination and the other component."""
    text, mem, out = kernel(cases, target)
    src, image = os.path.join(TMP, f"{target}.ptx"), os.path.join(TMP, f"{target}.o")
    open(src, "w").write(text)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, f"-arch={target}", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, k in enumerate(cases):
        mask = 2**WIDTH[k["t"]] - 1
        d, first = struct.unpack_from("<QQ", data, out + 16 * i)
        got.append((d & mask, first & mask))
    return got


def observe(opt="-O0"):
    """Every case with what the device gives: the destination, and the other component of
    the vector register."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    plain = [k for k in CASES if not k["t"].endswith("x4")]
    packed = [k for k in CASES if k["t"].endswith("x4")]
    got = run(plain, "sm_120", runner, opt) + run(packed, "sm_120f", runner, opt)
    return list(zip(plain + packed, got))


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail, used = 0, set()
    for k, (d, first) in observe(opt):
        n, want = name(k), spec(k)
        w = WIDTH[k["t"]]
        kept = first == FIRST & (2**w - 1)
        if "--record" in sys.argv:
            mark = "" if d == want and kept else "   <-- differs"
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {first:#x}") + mark)
        elif n in DEVIATES:
            used.add(n)
            seen, entry = DEVIATES[n]
            if d == seen and d != want and kept:
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {seen:#x}, the section gives {want:#x}" +
                      ("" if kept else f"; the other component is {first:#x}"))
                fail = 1
        elif d == want and kept:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {want:#x}" +
                  ("" if kept else f"; the other component is {first:#x}"))
            fail = 1
    if "--record" not in sys.argv:
        for n in sorted(set(DEVIATES) - used):
            print(f"FAIL  {n}: listed as a deviation, and not a case")
            fail = 1
    for form, v, t, took in gates():
        want = gate_spec(form, v, t)
        says = "takes it" if took else "rejects it"
        if took == want:
            print(f"ok    ptxas, PTX {v}, sm_{t}: {form[:-1].split(' ')[0]}: {says}")
        else:
            print(f"FAIL  ptxas, PTX {v}, sm_{t}: {form[:-1].split(' ')[0]}: {says}, and the section says otherwise")
            fail = 1
    for form in EXTRA_FORMS:
        for v, t in EXTRA_AT:
            spelling = form.split(" ")[0]
            if takes(form, v, t):
                print(f"ok    ptxas, PTX {v}, sm_{t}: {spelling}: takes it   (the section does not have the form)")
            else:
                print(f"FAIL  ptxas, PTX {v}, sm_{t}: {spelling}: rejects it, and was recorded to take it")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
