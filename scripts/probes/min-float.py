#!/usr/bin/env python3
"""Floating-point `min` on the device (PTX ISA 9.7.3.11).

```
min{.ftz}{.NaN}{.xorsign.abs}.f32  d, a, b;
min{.ftz}{.NaN}{.abs}.f32          d, a, b, c;
min.f64                            d, a, b;
```

This runs each of the 17 forms of the section on the local GPU, the module assembled by
`ptxas -O0` for `sm_120` (which has the three-source forms: they need `sm_100`), and
compares every result with what the section says. It is the probe of floating-point `max`
(`scripts/probes/max-float.py`, which says how it works) with the opcode `min`: the
reference there is written for both directions, and here takes the one of `min`.

**The reference**, as the section of `min` says it: the semantics block with `min_num` and
`min_nan`, `z = (x < y) ? x : y` where "-0.0 < +0.0 here", so of `+0` and `-0`, in either
order, the result is `-0`; the Notes say the same order ("If values of both inputs are 0.0,
then +0.0 > -0.0"). The text of `min` differs from that of `max` in nothing else that
changes a result (`PTXLean/Instructions/MinFloat.lean` names the differences of wording).

**The cases** are those of `max-float.py` (`build_cases("min")`): for each of the eight forms
with two sources every pair of 22 values, for `.f64` the same of double precision, for each
of the eight with three sources every triple of 12 values and each of the 22 in each place
against four pairs; then for six forms constants, registers of the bit-size type,
components as sources, guards, the destination as a source, one register twice, and
components as destination, each component starting with a value of its own (`COMP`); and
the examples of the section. Added here (`EXTRA`): the first example of the section of `min`
is `@p min.ftz.f32 z,z,x;`, a guard and the destination as the first source, which the
section of `max` does not have; it is run with the guard true and false, on subnormal and
normal sources, and so are `min.ftz.f32` and `min.ftz.NaN.f32` to `.x` and `.y` of a `.v2`
register and to `.z` and `.w` of a `.v4` register (not its `.x` and `.y`), under a guard that
holds and one that does not.

Before it runs, the probe checks that the cases tell each form, with its number of sources,
from the same form of `max` and from the form with each of its modifiers left out or put in
(a NaN and another NaN count as the same result). And it asks `ptxas` whether it takes
`min.NaN`, `min.xorsign.abs`, three sources, and `.f32` and `.f64` alone, under ten PTX
versions and seven targets, and compares with the notes of the section.

**Where the device does not do what the section says**: D1, under a guard that does not
hold, a component other than the first gets the value of the first (`deviates` of
`max-float.py`, which holds for `min` as observed here).

  min-float.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  min-float.py --record   print what the device gives beside what the section says
  min-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("max_float_probe", os.path.join(HERE, "max-float.py"))
mf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(mf)

OP = "min"
r, case = mf.r, mf.case


def extra():
    """The first example of the section, `@p min.ftz.f32 z,z,x;`: a guard, the destination
    the first source; and `.ftz` to a component under a guard."""
    out = []
    pairs = [(0x00400000, 0x80000001), (0x80000001, 0x00400000), (0x807fffff, 0x00000000),
             (0x3f800000, 0x007fffff), (0xbf800000, 0x7fc00000), (0x00000001, 0x80000000)]
    for a, b in pairs:
        for g in (None, True, False):
            out.append(case("f32", True, False, False, False, [r(a), r(b)], dst="same_a", guard=g, op=OP))
    for nan in (False, True):
        for d in ("comp:x", "comp:y", "comp4:z", "comp4:w"):
            for g in (True, False):
                out.append(case("f32", True, nan, False, False, [r(0x80000001), r(0x3f800000)],
                                dst=d, guard=g, op=OP))
    return out


EXTRA = extra()


def build_cases():
    cases = mf.build_cases(OP) + EXTRA
    return list({mf.name(k): k for k in reversed(cases)}.values())[::-1]


# The module of `max-float.py` reads `OP` and `CASES` when it runs: it is the probe of `min`
# with these.
mf.OP = OP
mf.CASES = build_cases()
CASES = mf.CASES
observe, name, mods, spec, forms = mf.observe, mf.name, mf.mods, mf.spec, mf.forms


if __name__ == "__main__":
    sys.exit(mf.main())
