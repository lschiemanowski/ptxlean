# ptxlean
A formalization of the PTX instruction set in Lean

## Layout

- `PTXLean/Core`: the core semantics. Imports nothing outside itself and Lean's own libraries.
- `PTXLean/Instructions`: instruction definitions, written against the core.
- `PTXLean/Reals`: the real-number view of the semantics. The only library that imports Mathlib.
- `Tests/`: checked examples, built by `lake build`.
- `scripts/probes/`: small PTX kernels that check layout assumptions on a local NVIDIA GPU
  (`scripts/probes/run.sh`; needs the CUDA toolkit and `gcc`), and `float-vectors.py`, which
  regenerates the floating-point reference results in `Tests/Core/FloatVectors.lean`.
- `docs/design.md`: the core design. `docs/scoping.md`: what the PTX ISA spec requires of it.
- `TODO.md`: the work plan.

Every Lean file is a module and starts with `module`, public imports and
`@[expose] public section`; see `docs/design.md`, section 2.3.

## Building

```bash
lake build                      # PTXLean.Core, PTXLean.Instructions and the examples in Tests/
lake exe cache get              # prebuilt Mathlib, needed once for the next line
lake build PTXLeanReals         # PTXLean.Reals
python3 scripts/check-imports.py   # import boundaries between the libraries
scripts/fetch-spec.sh           # the PTX ISA 9.5 spec, into the gitignored spec/
```
