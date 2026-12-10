#!/usr/bin/env python3
"""Half-precision `max` on the device (PTX ISA 9.7.4.8).

```
max{.ftz}{.NaN}{.xorsign.abs}.f16      d, a, b;
max{.ftz}{.NaN}{.xorsign.abs}.f16x2    d, a, b;
max{.NaN}{.xorsign.abs}.bf16           d, a, b;
max{.NaN}{.xorsign.abs}.bf16x2         d, a, b;
```

The probe of half-precision `min` (`scripts/probes/min-half.py`, 9.7.4.7) with the opcode set
to `max`: the 24 forms of the section on the local GPU, the module assembled by `ptxas -O0`,
every result compared with a reference computed there from the text of the section, not from
the model. That file says what it runs; for `max` the same, with these differences.

**The reference** (`ref_elem` of that file with `OP = "max"`): of two numbers the greater, and of
two zeros `+0` ("If values of both inputs are 0.0, then +0.0 > -0.0"), in either order. The
rest is the block of 9.7.4.8, which is that of 9.7.4.7 but in one line: in the block for the
packed types the sign of `.xorsign` is set `if (.xorsign && !isNaN(fA[i]))`, where the scalar
block of the same section, and both blocks of 9.7.4.7, have `!isNaN(d)`. The two differ where
`fA[i]` is a NaN (after `.abs`) and `fB[i]` a number, without `.NaN`: then `d[i] = fB[i]`, a
number, which by the scalar block and by the text ("If the result of max is NaN then the
.xorsign and .abs modifiers will be ignored": they are not ignored when it is a number) gets
the sign of `.xorsign`, and by the literal packed line keeps the sign `.abs` gave it, `+`; the
two give different bits only where the sign bits of `fA[i]` and `fB[i]` differ. The reference
follows the text and the scalar block (`!isNaN(d)`), and `literal_counts` counts those elements,
those of them that tell the readings apart, and those where the device gives the literal line's
result only: the sweeps and the cases have them (the pair of
`values` with a NaN as `a`, and the grid's NaN kinds as element `a` beside numbers).

**Zeros**, in either order: `max` of `+0` and `-0` is `+0`; with `.xorsign.abs` both are made
`+0`, and the result gets the exclusive or of the signs, `-0`. The grid has both zeros of
either sign as each operand, and so each of these.

**The examples of the section** (`max.ftz.f16 h0,h1,h2;`, `max.f16x2 b0,b1,b2;`,
`max.NaN.f16x2 b0,b1,b2;`, `max.xorsign.abs.f16 Rd, Ra, Rb;`, `max.bf16 h0, h1, h2;`,
`max.NaN.bf16x2 b0, b1, b2;`, `max.xorsign.abs.bf16x2 Rd, Ra, Rb;`) are forms of the cases.

**Gating** as for `min`: each type alone, with `.NaN` and with `.xorsign.abs`, under ten PTX
versions and seven targets, against the notes (PTX 7.0 and `sm_80`; "max.xorsign.abs
introduced in PTX ISA version 7.2", "max.xorsign.abs support requires sm_86 or higher").

  max-half.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  max-half.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("min_half_probe", os.path.join(HERE, "min-half.py"))
mh = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(mh)
mh.OP = "max"


def literal_counts():
    """The elements where the literal packed line and the scalar block differ: a packed form
    with `.xorsign.abs` and without `.NaN`, `fA[i]` a NaN and `fB[i]` a number. Runs the sweeps
    of the packed `.xorsign.abs` forms and returns (elements, those in which the two readings
    give different bits, as the scalar block, only as the literal line, neither). Where the sign
    bits of `fA[i]` and `fB[i]` are equal both readings give `+|fB[i]|`, so an element tells them
    apart only where the signs differ."""
    n = differ = scalar = literal = neither = 0
    for sw in mh.sweeps():
        form = sw[0]
        t, ftz, nan, xs = form
        if not (mh.packed(t) and xs and not nan):
            continue
        f = mh.elem(t)
        for a, b, d in mh.run_sweep(sw):
            for i in range(2):
                x, y, z = ((v >> (16 * i)) & 0xffff for v in (a, b, d))
                if mh.is_nan(f, x) and not mh.is_nan(f, y):
                    n += 1
                    want = mh.ref_elem(f, ftz, False, True, x, y)
                    plus = mh.ref_elem(f, ftz, False, False, x & ~f.sign, y & ~f.sign)
                    differ += want != plus
                    if z == want:
                        scalar += 1
                    elif z == plus:
                        literal += 1
                    else:
                        neither += 1
    return n, differ, scalar, literal, neither


def main():
    fail = mh.main()
    n, differ, scalar, literal, neither = literal_counts()
    if literal or neither:
        print(f"FAIL  packed .xorsign.abs, fA a NaN and fB a number: of {n} elements ({differ} where "
              f"the readings differ) {scalar} as the Description and the scalar block, {literal} only "
              f"as the literal packed line, {neither} as neither")
        fail = 1
    else:
        print(f"ok    packed .xorsign.abs, fA a NaN and fB a number: all {n} elements of the sweeps as "
              f"the Description and the scalar block; {differ} of them tell the readings apart, and "
              f"none is as the literal packed line only")
    return fail


if __name__ == "__main__":
    sys.exit(main())
