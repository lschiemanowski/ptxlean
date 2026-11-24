# ptxlean
A formalization of the PTX instruction set in Lean

## Layout

- `PTXLean/Core`: the core semantics. Imports nothing outside itself and Lean's own libraries.
- `PTXLean/Instructions`: instruction definitions, written against the core.
- `PTXLean/Reals`: the real-number view of the semantics. The only library that imports Mathlib.
- `Tests/`: checked examples, built by `lake build`.
- `Harness/`: tools that compare the core with the assembler. `lake exe linkfuzz 20000`
  checks that many random small modules with the core and with `ptxas` and reports every
  disagreement (needs the CUDA toolkit, no GPU).
- `scripts/probes/`: small PTX kernels that check assumptions on layout, label scope, initializers, addresses, call frames, thread positions, clusters, global memory across launches, the size of shared memory and refused launches on a local NVIDIA GPU
  (`scripts/probes/run.sh`; needs the CUDA toolkit and `gcc`); `linking.sh` and
  `variables.sh`, which ask `ptxas` whether small modules and declarations are valid and
  which bytes an initializer stores, `literals.sh`, which asks it about decimal
  literals at the edges of the double range, and `limits.sh`, which asks it how much
  shared memory a kernel may use (no GPU needed for these); and `float-vectors.py`, which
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
