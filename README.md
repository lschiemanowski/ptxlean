# ptxlean

A formalization of NVIDIA's PTX instruction set (ISA versions 7.0 to 9.5) in Lean 4. The
aim is to prove things about GPU programs, such as error bounds against a given mathematical formula.

## Status

Work in progress.

- The core semantics (modules, memory, threads, launches, floating point) is built but
  not yet frozen.
- Sixteen instructions are defined so far, each in part: `mov`, `add` (integer,
  floating-point, half-precision and mixed-precision), `mul` (floating-point and
  half-precision), `fma`, `rcp`, `ld`, `st`, `bra`, `setp`, `call`, `ret` and `shfl.sync`.
- Everything is written compared with `ptxas` on an RTX 5090.

