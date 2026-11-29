# ptxlean
A formalization of the PTX instruction set in Lean

## Layout

- `PTXLean/Core`: the core semantics. Imports nothing outside itself and Lean's own libraries.
  `Core/Logic` has what a law about an instruction is stated and proved with.
- `PTXLean/Instructions`: instruction definitions, written against the core, one file for
  each instruction or family (`Mov.lean`, `Add.lean`, `Ld.lean`, `St.lean`, `Ret.lean`,
  `Bra.lean`, `Setp.lean`, `Call.lean`, `Fma.lean`; `Set.lean` puts them together,
  `Calls.lean` has the rules around calls, and `Floats.lean` what the floating-point
  instructions share). So far nine, each defined in part.
- `PTXLean/Reals`: the real-number view of the semantics. The only library that imports Mathlib.
  So far `Round.lean`: how far rounding moves a value, for every format and rounding mode;
  `Encode.lean`: a rounded result has an encoding and is read back from it;
  `Floats.lean`: what `.ftz` and `.sat` do to a number; `Fma.lean`: how far the value of
  `fma` is from `a * b + c`, and what an executed `fma` leaves in its destination.
- `Tests/`: checked examples, built by `lake build`.
- `Harness/`: tools that compare the core with the assembler. `lake exe linkfuzz 20000`
  checks that many random small modules with the core and with `ptxas` and reports every
  disagreement (needs the CUDA toolkit, no GPU). `lake exe instrfuzz 200` runs that many
  random programs of the instructions that are defined on the local GPU and in the core and compares
  every register (needs the CUDA toolkit, `gcc` and an NVIDIA GPU).
- `scripts/probes/`: small PTX kernels that check assumptions on layout, label scope, initializers, addresses, call frames, thread positions, clusters, global memory across launches, the size of shared memory, operands read with another type, writes to vector components, loads into wider registers, indirect calls, vector loads and stores and refused launches on a local NVIDIA GPU
  (`scripts/probes/run.sh`; needs the CUDA toolkit and `gcc`); `linking.sh` and
  `variables.sh`, which ask `ptxas` whether small modules and declarations are valid and
  which bytes an initializer stores, `literals.sh`, which asks it about decimal
  literals at the edges of the double range, `limits.sh`, which asks it how much
  shared memory a kernel may use, `operands.sh`, which asks it which operands an
  instruction takes, and `instructions.sh`, which asks it about the forms of the
  instructions that are defined (no GPU needed for these); and `float-vectors.py` and
  `fma-vectors.py`, which regenerate the floating-point reference results in
  `Tests/Core/FloatVectors.lean` and `Tests/Instructions/FmaVectors.lean`.
- `docs/design.md`: the core design. `docs/scoping.md`: what the PTX ISA spec requires of it.
  `docs/deviations.md`: where the device and the assembler differ from the spec.
- `TODO.md`: the work plan.

Every Lean file is a module and starts with `module`, public imports and
`@[expose] public section`; see `docs/design.md`, section 2.3.

## Building

Build under a memory cap when examples were added or changed:

```bash
systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 lake build
```

An example of the form `example : P := by decide +kernel` is checked in a fraction of a
second if `P` is true. If `P` is false, Lean explains where the reduction stopped, and
for an example that runs a machine this can use all the memory there is.
`scripts/check-examples.sh FILE` evaluates the examples of a file and lists the false
ones, so run it on new examples first.

```bash
lake build                      # PTXLean.Core, PTXLean.Instructions and the examples in Tests/
lake exe cache get              # prebuilt Mathlib, needed once for the next line
lake build PTXLeanReals         # PTXLean.Reals
python3 scripts/check-imports.py   # import boundaries between the libraries
scripts/check-examples.sh FILE  # evaluate the examples of a test file before building it
scripts/fetch-spec.sh           # the PTX ISA 9.5 spec, into the gitignored spec/
```
