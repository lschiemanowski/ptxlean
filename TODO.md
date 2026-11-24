# TODO: core semantics

Scope: PTX ISA 7.0 to 9.5, formalized from the spec. This list covers the core only;
the full instruction set comes afterwards and is written by agents against the locked core.

## 0. Setup

- [x] Get the PTX ISA 9.5 spec: `scripts/fetch-spec.sh` fetches the HTML and PDF into the gitignored `spec/`, pinned by checksum
- [x] Lake package with the libraries `PTXLean.Core`, `PTXLean.Instructions` and `PTXLean.Reals`,
      on Lean v4.35.0 with Mathlib `v4.35.0`; all three build (root modules only, no content yet)
- [x] Import check `scripts/check-imports.py`: core imports only core and Lean; only
      `PTXLean.Reals` imports Mathlib. Tested locally on allowed and forbidden cases
- [ ] Run the CI workflow (`.github/workflows/ci.yml`) on GitHub; it has not been executed yet
- [x] Lean's module system is used in all three libraries; the house rule is in
      `docs/design.md`, section 2.3, and the import check enforces `module` headers and forbids
      `import all` across libraries

## 1. Scoping read of the spec

Results are in `docs/scoping.md`. The instruction chapter was mined and sampled, not read end to end.

- [x] Core-relevant delta table, 7.0 to 9.5
- [x] Shape of availability rules: a list of (since version, target rule) clauses with four kinds of
      target rule, attached to types, qualifiers and shapes as well as instructions
- [x] Inventory of underspecification: five kinds
- [x] Instruction archetypes: twelve, with a suggested pilot instruction for each
- [x] Highest PTX version the installed `ptxas` accepts: 9.2 (CUDA 13.2). Versions 9.3 to 9.5 are
      untestable locally until the toolkit is upgraded
- [ ] Decide whether to also fetch the archived specs for older versions, to cross-check the delta table
      and recover anything the 9.5 text no longer describes

## 2. Design

The design is in `docs/design.md`, consolidated on 2026-11-16. Its section 13 is the decision
log; parts marked provisional there are to be confirmed by the pilot, not by review.

Decided:

- [x] Target floor, concurrency model, fusion (also `docs/scoping.md`, section 5)
- [x] Project shape: one package, three libraries, import check, Lean's module system (2)
- [x] Architecture: a small closed kernel with plug-ins; instruction meanings are effect programs (3)
- [x] Module structure of `PTXLean.Core` in five layers (4)
- [x] One instruction is one atomic transition; waiting as phases (8.5)
- [x] No open extension; in-flight operations are data records in the core (3, 7.1, 8.5)

Open (`docs/design.md`, section 10):

- [ ] The effect set: provisional list, unplaced items, primitives versus helpers
- [ ] Form of readiness conditions
- [ ] Collective instructions: one program per group or per thread
- [ ] Completion of in-flight operations
- [ ] Interpreters and the theorem relating them
- [ ] Kernel guarantees and the proof calculus
- [ ] Statement of the trusted base
- [ ] Whether `Synchronized` should admit concurrent atomic updates (`atom`/`red`)

## 3. Build the core

Sections refer to `docs/design.md`. One item per module of section 4.

Layer 0, values. These do not depend on any open question:

- [x] `Config`: versions, targets, availability and the gating predicate (5.1); checked
      examples in `Tests/Core/Config.lean`, many reproducing `ptxas` verdicts
- [x] `Bits` and `Types`: resizing, lanes, the data type vocabulary, variable types, operand
      rules (5.2); checked examples in `Tests/Core/Bits.lean` and `Tests/Core/Types.lean`,
      including the spec's Tables 27 and 28 in full
- [x] `Float`: formats, exact operations on rationals, one rounding step, encoding (5.3);
      examples in `Tests/Core/Float.lean`; about 130,000 results compared with the RTX 5090
      in `Tests/Core/FloatGpu.lean`

Layer 1, program:

- [x] `Syntax`: constant expressions and their evaluation, operands, instructions,
      declarations, functions, modules (6.1); examples in `Tests/Core/Syntax.lean`, about 90
      of them reproducing what `ptxas` computes
- [x] `Linked` and the linking step: special registers, resolved operands, the decoder
      interface, `link` (6.2); examples in `Tests/Core/Linked.lean`, with at least one for each
      of the 145 `ptxas` probes of `scripts/probes/linking.sh`; compared with `ptxas` on random
      modules by `lake exe linkfuzz`
- [x] `Check`: target names and options, declarations as written (state space by place,
      array shape, initializer, linking directive), signatures, linking, gating under the
      target in force including the core's own features for types, special registers and
      `mask()` (6.3); examples in `Tests/Core/Variables.lean`, one for each of the 140
      probes of `scripts/probes/variables.sh`; still to add: the rules around `call`

Layer 2, machine:

- [x] `Memory`: regions, access with bounds and alignment, generic-address resolution, the
      layout as an input, the initial memory of a module, and the laws (7.2); examples in
      `Tests/Core/Memory.lean`. Revised on 2026-11-21 after a review: names for the shared
      memory of a launch, the parameter window as part of the global one, the image only
      for an admissible layout, function addresses below `2^bits`. Still to come with
      `Machine`: `.shared::cluster`, the regions a launch adds
- [x] `Thread`: registers per call and component, call frames, frame variables as regions
      of local memory supplied with the call, the carry flag (no value after a call begins
      or returns, 9.7.2), and the laws (7.1); examples
      in `Tests/Core/Thread.lean`; `scripts/probes/frames.ptx` on the GPU. Still to come
      with the instructions: `alloca` and the stack pointer
- [ ] `Machine`, including the launch record and the special registers (7.1)
- [ ] `Trace`: event vocabulary and happens-before (7.3)

Layer 3, kernel. Partly blocked on the open questions:

- [ ] `Prog`: effect programs and their generic readings (8.1)
- [ ] `Effect` (8.2)
- [ ] `InstrDef`: the dynamic half of the instruction interface (8.3)
- [ ] `Interp`: executable with oracle, relational, tracing (8.4)
- [ ] `Step` and the scheduler (8.5)
- [ ] `Run`, including the fusion relation (8.6)

Layer 4, reasoning:

- [ ] `Trust`: `Synchronized`, `ExplicitRounding`, admissible oracle (9.1)
- [ ] `Logic`: proof calculus for effect programs, step and run rules (9.2)

Outside the core:

- [ ] Layer order added to the import check
- [ ] Parser for PTX text

## 4. Validate, then lock

- [x] Harness, first part: printer from the syntax tree to PTX text (`Harness/Print.lean`) and
      `lake exe linkfuzz`, random modules checked by `check` and by `ptxas`
- [x] `linkfuzz` covers array shapes, initializers and state-space placement
- [ ] `linkfuzz` to cover the typing of calls (it skips modules that depend on it)
- [x] GPU probes on initializers and addresses, in `run.sh` (2026-11-21): `initializers`,
      `address-width`, `shared-extern`, `param-window`
- [x] GPU probe on call frames, in `run.sh` (2026-11-23): `frames`
- [ ] `.address_size 32` cannot be tested: `ptxas` of CUDA 13.2 refuses 32-bit addressing
- [ ] The capacity of the state spaces (`.const`: 64 KB) is a condition on the layout only;
      `ptxas` rejects a module with more constants, `check` does not
- [ ] The `debug` option of `.target` is not checked (`ptxas` wants debugging sections,
      which the syntax tree drops)
- [ ] Differential test harness: PTX text, `ptxas`, run on the RTX 5090, compare with the semantics
- [ ] Evidence record generated by the harness: spec only / assembler-checked / executed, per form and target
- [ ] Pilot instructions, one per archetype (list in `docs/scoping.md`, section 4), including one added
      after 7.0, one deprecated form and `mma.sync`
- [ ] Reals library: real-number view of floats; `round` returns a neighbour of the exact value;
      error-bound lemmas for the basic operations
- [ ] End-to-end proof on a small kernel (dot product) with an error bound
- [ ] Monotonicity theorem: a module valid at version v behaves the same at any later version
      (known exception: the `sm_101` to `sm_110` rename in 9.0)
- [ ] Coverage pass: for every instruction family, which effects and state it needs
      (a condition for locking; `docs/design.md`, section 11)
- [ ] Review, then lock: CI rejects changes under `PTXLean/Core`
