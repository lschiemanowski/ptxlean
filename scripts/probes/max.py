#!/usr/bin/env python3
"""Integer `max` on the device (PTX ISA 9.7.1.14).

```
max.type1         d, a, b;      .type1 = { .u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64 }
max{.relu}.type2  d, a, b;      .type2 = { .s16x2, .s32, .s8x4 }
```

"Store the maximum of a and b in d": `d = (a > b) ? a : b`, "signed and unsigned differ";
for `.u16x2` and `.s16x2` the two half words, and for `.u8x4` and `.s8x4` the four quarter
words, of `a` and `b` are "processed in parallel", `d[i] = (iA[i] > iB[i]) ? iA[i] : iB[i]`.
"max.relu.{s8x4, s16x2, s32} clamps the result to 0 if negative." This runs `max` on the
local GPU, the module assembled by `ptxas -O0`, and compares every result with what the
section says. The reference (`spec` below) is computed here, from the text of 9.7.1.14 and
not from the model. What the device gives for the cases in which the instruction is
executed and whose form the model defines is written into
`Tests/Instructions/MaxIntVectors.lean` (`scripts/probes/max-vectors.py`), where the model's
value is checked against it. The cases under a guard that does not hold are compared with
the spec only.

**What is `min.py`'s.** The kernel, its run, the names of the cases and the helpers that
build them are those of `scripts/probes/min.py`, which this imports: importing it runs
nothing on the device or the assembler (its `main` is under `__name__`); it makes a
temporary directory and builds its own list of cases. `min.py` is written for one opcode:
its functions read the module's `OP`, `CASES`, `spec`, `DEVIATES` and `GATE_FORMS`, and
this sets those to `max`'s and runs its `main`. `min.py` is not changed.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does, for each of the thirteen forms (the ten types, and `.relu` with its three):

* for a scalar type every pair of the values of `edges(n)` from registers: 0, 1, 2, the
  largest and the smallest number of the type signed and unsigned and their neighbours,
  patterns of alternating bits, and two of mixed bits; so the signed and the unsigned
  comparison meet where they differ, and `.relu.s32` meets pairs of two negative numbers,
  whose maximum is negative and clamped;
* for a packed type every pair of the element values of `lane_edges(w)` in every
  element, the other elements of the word other values; the packed types of four quarter
  words are run with `.target sm_120f`;
* for a scalar type integer constants as either source and as both, within the type and
  not (negative ones for an unsigned type, `2^n` and more, `2^63` and `2^64 - 1` with the
  16- and 32-bit types, 70000 with the 16-bit ones), and `WARP_SZ`. A packed type takes no
  constant: `ptxas` refuses one (`scripts/probes/instructions.sh`, `maxint-packed-constant`
  and the four after it);
* registers of every integer and bit-size type of the size as the sources and as the
  destination;
* a source in a register of the bit-size type that a floating-point instruction wrote
  (`ld.global.f32`, `add.f32`, `ld.global.f64`, `add.f64`, `add.rn.f16` of `-0.0`, and
  for the packed types of two half words `add.rn.f16x2`), each against the smallest number
  of the type, or of each element (`bottom`), and against that plus 3 in each element
  (`low`). The section gives the larger of the two in each element: the bits of the
  source, except in an element of the source below that of `low`, where it gives the
  element of `low` (3 for an unsigned type, the smallest number plus 3, `0x83` or
  `0x8003`, for a signed one), and with `.relu` 0 in an element where the source is
  negative. Of the 246 cases 194 give the bits of the source, and in each of them a value
  converted from the floating-point number (3 for the bits `0x40400000` of 3.0) would give
  another result; every form has such cases, which the probe checks. The other 52 do not
  tell the two apart: in 28 `.relu` clamps an element to 0, in 24 an element of `low` is
  the larger;
* a guard that holds and one that does not, and a component of a `.v2` register as
  destination, first and second, with a guard and without; components as the sources;
* the destination as a source, and one register as both sources;
* the four examples of the section: `max.u32 d,a,b;`, `max.s32 q,q,0;`,
  `max.relu.s16x2 t,t,u;` and `max.u8x4 p, q, r;`.

`.relu` after the type (`max.s32.relu`) is not run: it is not PTX for the decoder, though
`ptxas` takes it (`STRICTER`, `maxint-s32-relu` in `scripts/probes/instructions.sh`).

Before the device, the cases are checked to tell `max` from `min` and a signed from an
unsigned comparison: for every form some case has a result by the section that the
minimum would not give, and some case one that the comparison of the other signedness
would not give. After the device, `ptxas` alone is asked from which version and for which
targets it takes the forms that are not as old as PTX (`GATE_FORMS`).

**Where the device does not do what the section says**, the case is listed in `DEVIATES`
with what was observed and the entry of `docs/deviations.md`; the model does not define
those forms.

  max.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  max.py --record   print what the device gives beside what the section says
  max.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import struct, sys

import min as base
from min import (PACKED, RELU, LANES, WIDTH, signed, regtype, same_size, r, c, WARP, case,
                 bits, before, edges, words, consts, forms)

OP = "max"


def spec(k, larger=True, sign=None):
    """The result the section gives, as the bits of the destination: for each element the
    larger of the two, `(iA[i] > iB[i]) ? iA[i] : iB[i]`, as signed numbers for a signed
    type; with `.relu` zero where that is negative. `larger=False` gives the minimum and
    `sign` the comparison of the other signedness instead, for the check that the cases
    tell them apart."""
    if k["guard"] is False:
        return before(k)
    t = k["t"]
    n, w = LANES[t]
    sg = signed(t) if sign is None else sign
    a = bits(t, k["a"])
    b = a if k["b"] == "a" else bits(t, k["b"])
    out = 0
    for i in range(n):
        x, y = (a >> (w * i)) & (2**w - 1), (b >> (w * i)) & (2**w - 1)
        if sg:
            x, y = (v - 2**w if v >= 2**(w - 1) else v for v in (x, y))
        d = (x if x > y else y) if larger else (x if x < y else y)
        d &= 2**w - 1
        # "clamps the result to 0 if negative": `.relu` goes with signed types only.
        if k["relu"] and d >= 2**(w - 1):
            d = 0
        out |= d << (w * i)
    return out


CASES = []
for t, relu in forms():
    w = WIDTH[t]
    m = 2**w - 1
    q = regtype(t)
    big, odd = 0xDEADBEEFCAFEF00D & m, (2**(w - 1) + 3) & m
    n, ew = LANES[t]
    # The smallest number of the type, or of each element, and that plus 3 in each element.
    bottom = sum((2**(ew - 1) if signed(t) else 0) << (ew * i) for i in range(n))
    low = sum(((2**(ew - 1) if signed(t) else 0) + 3) << (ew * i) for i in range(n))
    if t in PACKED:
        for x, y in words(t):
            CASES.append(case(t, r(x), r(y), relu))
    else:
        for x in edges(w):
            for y in edges(w):
                CASES.append(case(t, r(x), r(y), relu))
        for k in consts(w):
            CASES += [case(t, r(big), c(k), relu), case(t, c(k), r(odd), relu)]
        for k in (-1, 3, 2**(w - 1), 2**w - 1) + ((2**w + 5,) if w < 64 else ()):
            for k2 in (-1, 5, 2**(w - 1), 2**w - 1):
                CASES.append(case(t, c(k), c(k2), relu))
        CASES += [case(t, WARP, r(big), relu), case(t, r(odd), WARP, relu)]
        if w == 16:
            # 70000, whose low 16 bits are 4464 (the header of `MaxInt.lean`).
            CASES += [case(t, r(big), c(70000), relu), case(t, c(70000), r(odd), relu)]
        for o in same_size(w):
            for d in same_size(w):
                if (d, o) != (q, q):
                    CASES.append(case(t, r(0), r(odd), relu, regs=(d, o, o)))
            if o != q:
                CASES += [case(t, r(m), r(odd), relu, regs=(q, o, q)),
                          case(t, r(odd), r(m), relu, regs=(q, q, o))]
    # A source that a floating-point instruction wrote, in a register of the bit-size type.
    # Against `bottom` the section gives the bits of `a`, and against `low` too except in
    # an element of `a` below that of `low`, where it gives the element of `low`; with
    # `.relu` 0 in an element where `a` is negative. Where the result is the bits of `a`, a
    # conversion of the floating-point value to an integer would give another
    # (`distinguishes`).
    fls = {16: ["add.f16"], 32: ["ld.f32", "add.f32"], 64: ["ld.f64", "add.f64"]}[w]
    if t.endswith("16x2"):
        fls = fls + ["add.f16x2"]
    vals = {16: [0x4200, 0xBC00, 0x3C00],
            32: [0x40400000, 0xBF800000, 0x4F000000, 0x3FC00000, 0x3C00C200],
            64: [0x4008000000000000, 0xBFF0000000000000, 0x43E0000000000000]}[w]
    for fl in fls:
        for v in vals:
            CASES += [case(t, r(v), r(low), relu, regs=(q, f"b{w}", q), fl=fl),
                      case(t, r(v), r(bottom), relu, regs=(q, f"b{w}", q), fl=fl)]
    CASES += [case(t, r(big), r(odd), relu, guard=True),
              case(t, r(big), r(odd), relu, guard=False),
              case(t, r(big), r(odd), relu, dst="comp"),
              case(t, r(big), r(odd), relu, dst="first"),
              case(t, r(big), r(odd), relu, dst="comp", guard=True),
              case(t, r(big), r(odd), relu, dst="comp", guard=False),
              case(t, r(big), r(odd), relu, dst="first", guard=True),
              case(t, r(big), r(odd), relu, dst="first", guard=False),
              case(t, ("creg", big), ("creg", odd), relu),
              case(t, ("creg", m), r(odd), relu),
              case(t, r(big), "a", relu), case(t, r(odd), "a", relu),
              case(t, r(big), r(odd), relu, dst="same"),
              case(t, r(odd), r(big), relu, dst="same"),
              case(t, r(big), r(odd), relu, dst="same", guard=True),
              case(t, r(big), r(odd), relu, dst="same", guard=False)]
    if t not in PACKED:
        CASES += [case(t, c(-3), c(7), relu, guard=True), case(t, c(-3), c(7), relu, guard=False)]
# The examples of the section: `max.u32 d,a,b;`, `max.s32 q,q,0;`, `max.relu.s16x2 t,t,u;`,
# `max.u8x4 p, q, r;`.
CASES += [case("u32", r(0xFFFFFFFF), r(5)),
          case("s32", r(0xFFFFFFF9), c(0), dst="same"), case("s32", r(9), c(0), dst="same"),
          case("s16x2", r(0xFFFF0005), r(0x0003FFF0), True, dst="same"),
          case("s16x2", r(0xFFFE8000), r(0xFFFF0001), True, dst="same"),
          case("u8x4", r(0xFF7F8001), r(0x017F80FF))]

# A case is there once.
CASES = list({base.name(k): k for k in reversed(CASES)}.values())[::-1]

# name -> (what the device gives, the entry of docs/deviations.md)
DEVIATES = {
    # D1: under a guard that is false, the second component of a `.v2` register gets the
    # value of the first. The first component keeps its value, as the spec says.
    'max.u16 0xf00d, 0x8003 to a component under a false guard': (0x1111, "D1"),
    'max.u32 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'max.u64 0xdeadbeefcafef00d, 0x8000000000000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'max.s16 0xf00d, 0x8003 to a component under a false guard': (0x1111, "D1"),
    'max.s32 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'max.s64 0xdeadbeefcafef00d, 0x8000000000000003 to a component under a false guard': (0x1111111111111111, "D1"),
    'max.u16x2 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'max.s16x2 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'max.relu.s16x2 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'max.relu.s32 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'max.u8x4 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'max.s8x4 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
    'max.relu.s8x4 0xcafef00d, 0x80000003 to a component under a false guard': (0x11111111, "D1"),
}

# The forms that are not as old as PTX. 9.7.1.14: "max.u16x2, max{.relu}.s16x2 and
# max.relu.s32 introduced in PTX ISA version 8.0", "require sm_90 or higher"; "max.u8x4,
# max{.relu}.s8x4 introduced in PTX ISA version 9.2", "supported on following
# family-specific architectures: sm_107f or higher in the same family, sm_120f or higher
# in the same family"; the rest "introduced in PTX ISA version 1.0", "supported on all
# target architectures". The same as 9.7.1.13 says of `min`, so `min.py`'s `gate_spec`
# and its sixteen pairs of version and target (`GATE_AT`) are used.
GATE_FORMS = ["max.s32 %s, %s, %s;", "max.u16x2 %x, %x, %x;", "max.s16x2 %x, %x, %x;",
              "max.relu.s16x2 %x, %x, %x;", "max.relu.s32 %s, %s, %s;",
              "max.u8x4 %x, %x, %x;", "max.s8x4 %x, %x, %x;", "max.relu.s8x4 %x, %x, %x;"]


def distinguishes():
    """For each form: how many executed cases give, by the section, another result than
    the minimum would, and another than the comparison of the other signedness would.
    Fails where either is none."""
    fail = 0
    for t, relu in forms():
        cs = [k for k in CASES if k["t"] == t and k["relu"] == relu and k["guard"] is not False]
        vs_min = sum(spec(k) != spec(k, larger=False) for k in cs)
        vs_sign = sum(spec(k) != spec(k, sign=not signed(t)) for k in cs)
        f = f"{OP}.{'relu.' if relu else ''}{t}"
        if vs_min and vs_sign:
            print(f"ok    the cases of {f} tell max from min ({vs_min} of {len(cs)}) and a "
                  f"signed from an unsigned comparison ({vs_sign})")
        else:
            print(f"FAIL  the cases of {f} do not tell max from min ({vs_min}) or the "
                  f"signedness ({vs_sign})")
            fail = 1
    # The cases with a source that a floating-point instruction wrote. Such a case tells the
    # bits of the source from a value converted from the floating-point number where the
    # section gives the bits of the source and the converted value would give another
    # result. Every form needs one.
    fl = [k for k in CASES if k["fl"]]
    for t, relu in forms():
        f = f"{OP}.{'relu.' if relu else ''}{t}"
        cs = [k for k in fl if k["t"] == t and k["relu"] == relu]
        tell = [k for k in cs if spec(k) == bits(t, k["a"]) and spec(dict(k, a=r(converted(k)))) != spec(k)]
        if tell:
            print(f"ok    {len(tell)} of the {len(cs)} cases of {f} with a source a floating-point "
                  f"instruction wrote give its bits, where a converted value would give another result")
        else:
            print(f"FAIL  no case of {f} tells the bits of a source a floating-point instruction "
                  f"wrote from a converted value")
            fail = 1
    return fail


def converted(k):
    """The first source as an instruction would read it that converted the floating-point
    value its register holds to an integer, truncated toward zero, in the width of the
    floating-point type (each half for `add.f16x2`); what the section does not do."""
    v, fl, w = k["a"][1], k["fl"], WIDTH[k["t"]]
    fw = 16 if fl.endswith(("f16", "f16x2")) else int(fl[-2:])
    out = 0
    for i in range(2 if fl == "add.f16x2" else 1):
        part = (v >> (fw * i)) & (2**fw - 1)
        x = struct.unpack({16: "<e", 32: "<f", 64: "<d"}[fw], part.to_bytes(fw // 8, "little"))[0]
        out |= (int(x) & (2**fw - 1)) << (fw * i)
    return out & (2**w - 1)


# `min.py`'s functions read these names of their module.
base.OP, base.CASES, base.spec, base.DEVIATES, base.GATE_FORMS = OP, CASES, spec, DEVIATES, GATE_FORMS
observe, name = base.observe, base.name


if __name__ == "__main__":
    bad = distinguishes() if "--record" not in sys.argv else 0
    sys.exit(base.main() | bad)
