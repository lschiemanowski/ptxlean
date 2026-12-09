# Core design note

Consolidated on 2026-11-16. Of the core, only `Config` (section 5.1) is written so far.
Section numbers in parentheses such as (8.2.4) refer to the PTX ISA 9.5 spec. What the spec
requires of the core, and the scoping decisions this note builds on, are in `docs/scoping.md`.

## 1. How to read this note

Every part carries one of three statuses:

- **Decided**: agreed with the project owner. Section 13 lists the decisions with dates.
- **Provisional**: a proposal that has not been reviewed in detail. Low-level choices are
  made this way on purpose: they are to be confirmed or overturned by the pilot instructions
  (section 11), not by review.
- **Open**: not settled. Section 10 collects these.

Lean fragments are sketches. Those marked "compiled" were type-checked on Lean v4.35.0 in a
scratch file outside the repository.

## 2. Project shape

Status: decided.

### 2.1 One package, three libraries

```
lakefile.toml
PTXLean/Core.lean          PTXLean/Core/...
PTXLean/Instructions.lean  PTXLean/Instructions/...
PTXLean/Reals.lean         PTXLean/Reals/...
```

| Library | Depends on | Contents | Locked |
|---|---|---|---|
| `PTXLean.Core` | Lean core and `Std` | values, program representation, machine, kernel, reasoning interface | yes, after the conditions in section 11 |
| `PTXLean.Instructions` | `PTXLean.Core` | instruction definitions and the feature availability table | no (agent phase) |
| `PTXLean.Reals` | both, and Mathlib | real-number view of floats, error-bound lemmas, concrete admissibility predicates | no |

The parser and the test harness live outside all three. So do the checked examples: they
are a fourth library, `PTXLeanTests` in `Tests/`, built by a plain `lake build`, so that they
can keep growing after the core is locked (provisional). The harness is a fifth,
`PTXLeanHarness` in `Harness/`: so far a printer from the syntax tree to PTX text and
`lake exe linkfuzz`, which compares `check` with `ptxas` on random modules (6.2). Kernels
with theorems about them are a sixth, `PTXLeanKernels` in `Kernels/` (9.4): they are
written against the core and the instructions and are free of Mathlib; what is proved
about them over the reals is in `Kernels/Reals`, a seventh library
(`PTXLeanKernelsReals`), built on request like `PTXLeanReals`. Mathlib is a dependency of the
package, so every checkout fetches it, but only `PTXLean.Reals` and `Kernels/Reals`
import it; building the other libraries compiles no Mathlib. Toolchain: Lean v4.35.0 with Mathlib `v4.35.0`.

### 2.2 Import boundaries

A single package does not stop one library from importing another, so
`scripts/check-imports.py` enforces the direction, locally and in CI:

- files under `PTXLean/Core` may import only `PTXLean.Core.*` and Lean's own `Init`, `Std`, `Lean`;
- files under `PTXLean/Instructions` may additionally import `PTXLean.Instructions.*`;
- only files under `PTXLean/Reals` may import Mathlib;
- files under `Kernels` may import what the instructions may, and `Kernels.*`, but not
  `Kernels.Reals.*`; files under `Kernels/Reals` may import what `PTXLean/Reals` may, and
  `Kernels.*`.

Checking direct imports is enough: if every core file imports only core and Lean modules,
nothing else can enter transitively. The same CI run carries the lock check (section 11:
`lake exe corelock --check core.lock`, which rejects a change to a definition of the
core); the layer order of section 4 is not checked yet.

### 2.3 Lean's module system

All three libraries use Lean's module system. Lean's own library and Mathlib are written
this way, a module cannot import a non-module, and converting later would mean editing every
locked core file. The house rule for every file:

```lean
module

public import PTXLean.Core.Something     -- imports are public

@[expose] public section                 -- declarations are public, bodies are exported

def ...
```

- With `@[expose] public section`, other libraries can unfold and compute with a definition
  (`rfl`, `decide`, `simp`), and derived instances such as `DecidableEq` work downstream.
  This is the default because the semantics is meant to be reasoned about and executed.
- Leaving a declaration out of the section (private), or public without `@[expose]` (only
  its stated theorems are usable elsewhere), is a deliberate exception for helpers.
- `#eval` and `native_decide` on imported definitions need an additional `meta import`.
  Test files and the harness may do that, or stay non-module files; a non-module file can
  import modules.
- `import all`, which reveals another module's private declarations, is allowed only within
  one library. Lake would permit it across the whole package, so the import check forbids it.
- The import check also requires every file under `PTXLean/` to be a module.

Observed on v4.35.0: a comment-only change in a core file does not rebuild dependents, but a
proof-only change still did, although the Lean reference lists proofs as not exported.

## 3. Architecture

Status: decided.

A small kernel with plug-ins. Each instruction's meaning is a **program over a fixed set of
effects**; separate **interpreters** give the effects meaning. This is the approach of Sail
(used for the formal ARM and RISC-V models) and of interaction trees in Coq.

```
Reals         theorems about values and executions (Mathlib)
Instructions  plug-ins: one definition per instruction, written as effect programs
------------------------------- lock boundary -------------------------------
Core          kernel     effect programs, the effect list, interpreters, steps
              machine    state, memory, trace
              program    syntax, linked form, checking
              values     bits, floats, config and gating: no effects at all
```

- **The core never enumerates instructions or features.** It defines the form of an
  instruction definition and how definitions are run. The definitions and the feature
  availability table are parameters supplied by `PTXLean.Instructions`.
- **The lock boundary is a data type.** The effects are the constructors of one inductive
  type. An instruction definition is a value built from them, so it cannot do anything the
  kernel did not list.
- **The core is closed.** All machine state and all effects are defined in the core. There
  is no state the kernel does not interpret and no handler outside the lock. A feature whose
  state the core lacks is reported as `unsupported` until a later, versioned core release
  adds it.
- **One definition, several readings.** The same program is run (testing against the GPU),
  read as a relation (proofs, with "choose" meaning "there exists"), or run under an
  instrumented interpreter that records what it does (the memory trace, checks on agent work).

Rejected alternatives: one large inductive step relation (does not execute, and every new
instruction edits the central definition); instructions as direct functions on machine state
(no enforced boundary); a typeclass of operations with instructions polymorphic in the monad
(several readings, but the definitions are not data).

## 4. Structure of `PTXLean.Core`

Status: decided in outline; the interfaces of the individual modules are provisional.

Principles:

- **One concept per module, layered imports.** A module imports only lower layers; the
  import check will enforce the layer order.
- **Generic mechanism apart from PTX content.** `Bits`, `Float` and `Prog` know nothing
  about PTX and are usable and testable on their own.
- **Static apart from dynamic.** What a program is (syntax, checking) is separate from what
  happens when it runs (state, steps).
- **Encapsulation through laws.** A module exports a type, its operations and the lemmas
  that characterize them; clients reason with those lemmas and do not unfold the representation.
- **Definitions apart from derived material.** The definitions that give PTX its meaning are
  few and easy to find; lemmas and conveniences live in separate files.

```
4  Reasoning   Trust, Logic
3  Kernel      Prog, Effect, InstrDef, Interp, Step, Run
2  Machine     Memory, Thread, Machine, Trace
1  Program     Syntax, Linked, Check
0  Values      Config, Bits, Float, Types
```

| Module | Responsibility | Main representation |
|---|---|---|
| `Config` | versions, targets, availability | records; availability as a list of clauses |
| `Bits` | views of raw bits beyond what `BitVec` has: resizing, lanes, padding | functions on `BitVec` |
| `Float` | formats, exact operations, rounding, encoding | a format record; a value type over `Rat` |
| `Types` | data type vocabulary, variable types, operand rules | a record: element type, count, stride |
| `Syntax` | the module as written; constant expressions | records and flat lists: module, functions, statements, operands |
| `Linked` | the module as executed: names resolved, instructions decoded once; the decoder interface | lists indexed by position, generic in the decoded form |
| `Check` | is a module valid for its config and instruction set? | a decidable predicate with error reports |
| `Memory` | byte storage, regions, address resolution | abstract type with read/write laws |
| `Thread` | registers, call frames and their variables, pc, phase | record |
| `Machine` | the launch and which launches can happen; the grid of CTAs and threads; special registers | records; lists indexed by linear position |
| `Trace` | events and the ordering between them | list of event records |
| `Prog` | effect programs and their generic readings | free monad |
| `Effect` | the closed list of effects, control results, oracle codes | one inductive type |
| `InstrDef` | the dynamic half of the instruction interface | record of a program per decoded form (and, to come, its group) |
| `Interp` | what each effect does to a machine | one handler, a function of machine and oracle |
| `Step` | one transition: thread, group or environment | function from machine and oracle to machine |
| `Run` | whole executions and the behaviours of a module | iteration of `Step` |
| `Trust` | the form of a theorem about a kernel, and what is taken on faith | propositions about launches, runs and traces |
| `Logic` | proof rules for programs and steps | lemmas only |

Information flow:

- **Static, once:** text, `Syntax`, `Linked`, with `Check` using `Config` and the
  instruction table along the way. Errors stop here.
- **Dynamic, repeatedly:** `Step` picks a transition and looks up the instruction's program
  in `Linked`; `Interp` runs it against `Machine`, consulting the oracle and appending to `Trace`.
- **Proofs** attach at layer 4 and talk about `Run`, using laws from the layers below.

## 5. Layer 0: values

Pure definitions with no effects. They do not depend on any open question.

### 5.1 `Config`: versions, targets and gating

Status: implemented in `PTXLean/Core/Config/` (provisional until the pilot), with lemmas in
`Config/Lemmas.lean` and checked examples in `Tests/Core/Config.lean`. The target floor is decided.

```lean
structure Version where major : Nat; minor : Nat          -- ordered lexicographically
inductive Suffix | base | f | a
structure Arch where num : Nat; suffix : Suffix            -- sm_120a is ⟨120, .a⟩

structure Config where
  version     : Version
  arch        : Arch
  addressSize : AddrSize                                   -- 32 or 64 (11.1.3)
  options     : TargetOptions                              -- texturing mode, map_f64_to_f32, debug

inductive TargetRule
  | all                    -- every target
  | atLeast (n : Nat)      -- sm_n or higher
  | exact   (n : Nat)      -- sm_na only
  | family  (n : Nat)      -- sm_nf or higher in the same family
  | between (lo hi : Nat)  -- sm_lo or higher and below sm_hi (2026-12-02, for a removed feature)

structure Clause where
  since : Version
  rule  : TargetRule
  until : Option Version := none                           -- for renamed or removed names

abbrev Availability := List Clause                         -- available if any clause matches
abbrev FeatureTable := Feature → Option Availability       -- supplied by PTXLean.Instructions
```

- A *feature* is an opaque key (`Feature`). `PTXLean.Instructions` supplies the feature
  table and, per instruction form, the list of features it uses. This is how availability
  attaches to a type, qualifier or shape instead of a whole instruction. The core defines
  the types and `Availability.holds`, and contains no features.
- **Target names are gated by a table in the core** (`knownTargets`, from spec 11.1.2):
  each name with the version that introduced it, and an end version for `sm_101*`.
- **`sm_101` and `sm_110` are one architecture.** Every comparison of architecture numbers
  goes through `Arch.canon`, which maps 101 to 110.
- **Families** follow Table 70: the family of an architecture is its canonical number
  divided by ten.
- **A family rule is satisfied by `f` and by `a` targets**, never by baseline ones.
- **Proved:** the version order is a total order; a clause without an end version keeps
  holding in every later version (`Availability.holds_mono`), the basic fact behind "PTX
  versions are additive".
- **Target floor (decided):** `Config.hasSemantics := 70 ≤ arch.canonNum`. Below that a
  module can be checked but not executed. A launch asks it of every function and every
  instruction of the module, with PTX 7.0 or later (`LModule.inScope`, 2026-12-02; see the
  feature table below).
- **A module can name more than one target** (11.1.2). `ptxas` takes further `.target`
  directives in two places: directly after the first one in the header, and as a statement
  in a function body. Between the items of a module the directive is a syntax error. The
  last directive before an instruction or declaration, in source order, is the one in
  force: it holds through the rest of its function and the functions after it, whatever
  block it stands in, and it can lower the target as well as raise it. Linking records the
  configuration in force with every instruction (6.2), and `Check` gates against it (6.3).
  The linked module lists every architecture named; it runs only on devices that support
  the highest.

**The feature table, and gating end to end** (2026-12-02, pilot 10;
`Instructions/Features.lean`).

- *The table* (`Instructions.table`) lists every feature the instruction files name with
  the clauses the spec gives, the types, the special registers and `mask()`.
  `Instructions.checkModule` is the check of a module with it. Before, each test had a
  table of its own, with the clauses it tried.
- *An instruction that came later*: `szext`, "introduced in PTX ISA version 7.6",
  "requires `sm_70` or higher": one clause.
- *A form that was removed*: `vote` without `.sync`, "not supported on `sm_70` or higher
  starting PTX ISA version 6.4". Two clauses: as introduced (PTX 1.2, `sm_12`) with an
  end version of 6.4, and from 6.4 on the targets from `sm_12` to below `sm_70`. That
  needed a fifth target rule, `between`; `until` was there for the target names that were
  renamed. (A first rule `below` let the form in on `sm_10` and `sm_11`, which never had
  it; found in a review.)
- *A removed form is decoded* (`Instructions/Vote.lean`, `Instructions/Shfl.lean`). Only
  what decodes reaches the check, so a form that is PTX on some targets must decode for
  the check to say on which. `vote` without `.sync` and `shfl` without `.sync` (from PTX
  3.0 and `sm_30`) decode to forms that name their feature and have no program: a machine
  that came to one would stop as `unsupported`. This is the one kind of form that decodes
  and is not defined.
- *The floor of a launch is about the whole module* (`LModule.inScope`, in
  `Launch.admissible`): PTX 7.0 or later, and every function and every instruction for a
  target of `sm_70` or higher. Before (found in two reviews, 2026-12-02) it was about the
  target of the kernel where it begins. A kernel of PTX 7.0 for `sm_80` whose body goes
  on with `.target sm_60` passed the check with a removed form and was launched; worse, it
  could execute `shfl.sync` or `vote.sync` there by the rule of `sm_70`, where the spec
  asks of `sm_6x` that the threads "execute the same [...] instruction in convergence". A
  module of PTX 6.3 for `sm_75` was launched too. Both pass the check as before, and are
  not launched (`Tests/Instructions/Vote.lean`). The floor asks all the code and not what
  the kernel can reach: what a call through a table or a pointer reaches is not known
  from the text, and a module with code from both sides of the floor is not what the
  model is for. So no machine comes to a removed form.
- *Types.* The fundamental types are as old as PTX, but `.b128` (PTX 8.3, and `sm_70`:
  the instructions that take it ask for that) and `.f64` (`sm_13`). The names of the other types are gated by nothing: they "cannot be used as
  fundamental types" and belong to the instructions that take them, each of which has a
  feature.
- *Compared with `ptxas`* (`scripts/probes/gating.py`): 62 kernels of one instruction
  under 18 versions from 6.3 to 9.2 and 9 targets from `sm_75` to `sm_120a`, 10044 cases.
  `gating.py` compares `ptxas` with what was recorded, and `gating.py --model` computes
  the check of the model on every case and compares the two.
  The check of the model agrees on all but four, where `ptxas` takes `cp.async` with
  `.shared::cta` before PTX 7.8 and the model follows the spec. The cases include every
  pair of a version and a target that do not go together, so the table of target names
  (`knownTargets`) is confirmed on them too. A part of the grid (twelve versions, six
  targets) is in `Tests/Instructions/Gating.lean`, checked by the kernel of Lean, with
  the boundaries the assembler cannot reach (`sm_11` and `sm_12`, `sm_20` and `sm_30`,
  PTX 2.0 and 3.0, `.b128` on `sm_60`).
- *What the comparison cannot reach*: versions before 6.3 and targets below `sm_75`, which
  the assembler at hand does not take. So the lower clause of a removed form and every
  "requires `sm_20`" are from the text of the spec alone, and the table is meant to be
  exact for PTX 7.0 and later only (the rows of some features begin at the version the
  spec names for the form tried, not at that of the instruction).
- *Not built:* target options (`map_f64_to_f32` for `.f64` on `sm_10` to `sm_12`).

Checked against `ptxas` 9.2 by assembling one-instruction kernels, and reproduced as examples:
the first version of nine target names; a family-only feature (`add.u8x4`) across nine
targets; a feature with six clauses (`setmaxnreg`) across twenty configurations; an
architecture-exact feature (`wgmma.fence`). All verdicts agree with the definitions. The
local `ptxas` knows only targets 75 to 121 and not `sm_101` or `sm_107`, so rows for other
targets rest on the spec alone.

### 5.2 `Bits` and `Types`: values and type vocabulary

Status: implemented in `PTXLean/Core/Bits/` and `PTXLean/Core/Types/` (provisional until the
pilot), each with a `Lemmas.lean`, and checked examples in `Tests/Core/Bits.lean` and
`Tests/Core/Types.lean`.

- **Storage is untyped bits.** A register holds a `BitVec w` with `w ∈ {1, 8, 16, 32, 64, 128}`
  (1 only for predicates; 5.1.1); a vector register (`.v2`, `.v4`) holds the concatenation of
  its elements. There are no tagged values and no "poison" value.
- **`Bits` is generic and small.** Lean's `BitVec` already gives the unsigned and signed
  views and the arithmetic. `Bits` adds `resize` (chop, zero- or sign-extend) and the lanes of
  a value that packs several elements: `lane`, `pack`, `setLane`, and `Padded` for "the bits
  between elements are zero". Lane 0 is the least significant.
- **One description of data types, by structure.** A `DataType` is an element type, a count,
  and the bits each element occupies (`stride`). Fundamental types, alternate formats,
  sub-byte integers and packed types are all instances; the 55 names the spec uses are listed
  in `DataType.named`. Semantics is written against the structure, so one definition serves
  every width and packing. Example: `.e2m1p4x4` is four 4-bit `e2m1` elements at stride 8.
- **Sub-byte elements are lanes, never registers.** PTX has 1-, 2-, 4-, 6- and 7-bit element
  types, but only inside a wider register or in memory. Padding is expressed by a stride
  larger than the element.
- **Fundamental types are a subset**, `DataType.fundamental` (Table 8). A `VarType` is a
  fundamental type or a vector of two or four of one, at most 128 bits (5.4.2).
- **Operand rules.** `DataType.accepts` is the ordinary rule (compatibility, 5.2.1; a type
  that is not fundamental needs a bit-typed register of exactly its width). `acceptsWide` is
  the relaxed rule of `ld`, `st` and `cvt` (9.4.1), with `narrow` and `widen` for the values.
  Reading an operand is always `t.narrow`, writing a result always `t.widen`, so instruction
  definitions need no width casts.
- **Layout confirmed on the GPU** (section 12): little-endian memory, element 0 of a vector
  at the lowest address, packed elements as adjacent fields with padding above the element.
- **Proved:** a lane read back from a packed value is the element put there; a padded value
  is determined by its lanes; a result widened into a larger register and narrowed again is
  unchanged, and widening preserves the signed or unsigned value; compatibility is symmetric.
- Not here: the float formats behind `FloatKind` (5.3); which types an instruction accepts
  (its decoder and the feature table).

Checked against the spec and `ptxas` 9.2: Tables 27 and 28 are reproduced in all 256 cells
each; for `ld` and `st`, `ptxas` agrees with their accept/reject pattern in all 240 cells
that can be tested. Further probes cover compatibility with `add` and `xor`, 25 variable
declarations, and the operand types of alternate and packed formats in `cvt`.

Where the spec and `ptxas` differ, the spec is followed and the difference is recorded in
the tests (marked DIFFERS):

- `ptxas` accepts an `.f16x2` register with integer instruction types of up to 32 bits
  (`add.s32`, `ld.global.u8`, ...). The spec makes a floating-point type compatible only with
  itself and with bit types. The core rejects these programs.
- Read literally, 5.2.1 makes `.f16x2` and `.f32` compatible (same basic type, same size).
  `ptxas` rejects the combination and so does the core.

### 5.3 `Float`

Status: implemented in `PTXLean/Core/Float/` (provisional until the pilot), with the mapping
from PTX types in `PTXLean/Core/Types/Float.lean`. Checked examples are in
`Tests/Core/Float.lean`; the comparison with the GPU is in `Tests/Core/FloatGpu.lean`.

```lean
structure FloatFormat where
  expBits    : Nat
  manBits    : Nat
  signed     : Bool            -- false for ue8m0, ue4m3, ue5m3
  specials   : FloatSpecials   -- ieee | nanOnly | none: what the largest exponent encodes
  subnormals : Bool            -- false for ue8m0, which has no zero either

inductive FVal                 -- what an encoding stands for; belongs to no format
  | nan
  | inf    (neg : Bool)
  | zero   (neg : Bool)
  | finite (q : Rat)           -- q ≠ 0
```

- **Every operation is exact arithmetic on rationals followed by one rounding step.**
  `FVal.add`, `mul`, `div`, `fma` compute the mathematical result, with the IEEE 754 rules
  for zeros, infinities and invalid operations. `FloatFormat.round` is the only place where
  precision is lost. This replaced the earlier plan of a rounding primitive over integer
  mantissas with a sticky bit: with `Rat` in Lean core the exact result can simply be
  written down, which is easier to audit and is the statement the error-bound proofs need.
- **Square root** is the one operation without a rational result. `sqrtStandIn` gives a
  rational that rounds the same way as the true root in every mode, from an integer square
  root (`isqrt`, proved correct).
- **Formats are described, not listed.** The three kinds of `specials` and the `subnormals`
  flag cover all formats of spec 5.2.3. `FloatKind.format?` maps each PTX type to its format;
  **tf32** has none, because its layout is implementation defined.
- **NaN has no payload in `FVal`.** `encode?` fails on NaN and on any value the format cannot
  hold, and the caller supplies the bits. Single- and half-precision results are "an
  unspecified NaN" (9.7.3), so the instruction asks the oracle; double precision keeps
  payloads, which the instruction does on the encodings.
- Rounding modes: `.rn`, `.rna`, `.rz`, `.rm`, `.rp`. `.rs` is not a mode of `round`; it is to
  be built by the instruction from `.rz` and rounding away from zero. `IntRounding` (`.rni`,
  `.rzi`, `.rmi`, `.rpi`) rounds a rational to an integer.
- **Left to the instructions, on purpose:** `.ftz`, `.sat`, `.satfinite`, `.relu`; which NaN
  to return; what a format without infinity, zero or sign does with a value it cannot hold.
  `round` returns an `FVal` (possibly an infinity or a zero), so these are small steps
  around it. Two such rules were observed on the GPU and are stated in the test file, not
  in the core: `.satfinite` clamps to the largest finite number, and a conversion to
  `.ue8m0` of a value below the smallest number gives the smallest number.
- **Proved:** the exact operations and their rounded forms are commutative; rounding leaves
  zeros, infinities and NaN alone; `isqrt` is the integer square root.
- **Proved in `PTXLean.Reals`** (9.3), with Mathlib: how far `round` moves a value, in
  units in the last place and relative to the value, and in which direction.
- **Not proved yet:** that the result of `round` is a number of the format, with no number
  of the format between it and the exact value.
- Small examples can be proved by evaluation in the kernel (`decide +kernel`), including
  double precision at the edges of its range.

Checked against an RTX 5090 (`scripts/probes/float-vectors.py` generates the reference
results, about 130,000; a model with a wrong rounding mode, or with `fma` as multiply then
add, is rejected by the same checks):

| What | Formats | Modes |
|---|---|---|
| `add`, `sub`, `mul`, `div`, `fma`, `sqrt` | f32, f64 | rn, rz, rm, rp |
| `add`, `sub`, `mul`, `fma` | f16, bf16 | rn (the only one they have) |
| `cvt` between formats | f64 to f32, f32 to f16, f32 to bf16 | rn, rz, rm, rp (bf16: rn, rz) |
| `cvt` integer to float | s32, u32, s64, u64 to f32 and f64 | rn, rz, rm, rp |
| `cvt` float to integer, in range | f32 to s32 | rni, rzi, rmi, rpi |
| decoding, every encoding | e4m3, e5m2, e2m3, e3m2, e2m1, ue8m0, s2f6 | exact |
| encoding, a sweep of the range | e4m3, e5m2, e2m3, e3m2, e2m1 (rn); ue8m0 (rz, rp) | as listed |

Inputs are special values (zeros, subnormals, ties, the largest numbers, infinities, NaN),
all pairs of them, and pseudo-random values.

What the GPU settled that the spec does not say: formats without NaN treat the largest
exponent as an ordinary one; `.e4m3` has ordinary numbers next to its two NaN encodings;
`.ue8m0` has no zero and no subnormals; padding bits above a 6-bit or 4-bit element are
ignored on input.

Not checked on the GPU: `.rna` (no instruction on these formats uses it); `.ue4m3` and
`.ue5m3`, and `.rz` for the small signed formats, which need a PTX version later than the
local toolkit's 9.2; `.tf32`.

## 6. Layer 1: program

### 6.1 `Syntax`

Status: implemented in `PTXLean/Core/Syntax/` (provisional until the pilot); checked
examples in `Tests/Core/Syntax.lean`.

A deep embedding with uniform instructions:

```lean
structure Instr where
  guard    : Option Guard         -- @p or @!p
  opcode   : String               -- the first word: add, ld, cvt, cp, mbarrier, ...
  mods     : List String          -- everything written after the opcode, in order
  operands : List Operand
```

- **Opcodes and modifiers are text**, not a closed Lean enumeration. The core fixes the shape
  of an instruction and nothing about which instructions exist; this is what lets it be
  locked. An instruction's definition interprets its modifiers, with the vocabulary of
  layer 0 (`DataType.ofName?`, rounding modes) to help.
- **Names are not resolved.** An identifier operand may be a register, a special register, a
  variable, a label or a function; `Linked` decides.
- **Operands are shallow by construction:** atoms (name with optional vector component,
  constant expression, name plus offset, bit bucket, and `!name` for the complement of a
  predicate, added 2026-11-26 with `setp`) and five groupings (`{...}`, `[...]`,
  `(...)`, `v[i]`, `a|b`). This covers every operand form found in the spec, including
  texture and tensor operands, without any recursion in the type.
- **Nesting in the text is flat lists with markers:** a block `{ ... }` in a body is
  `blockOpen`/`blockClose` around its statements, and a nested initializer is a list with
  `open`/`close`. No type refers to itself through a list, so equality on syntax is decidable
  (Lean cannot derive it otherwise), and the flat statement list is what `Linked` indexes.
  `Check` requires the markers to balance.
- A module holds the header (`.version`, `.target`, `.address_size`), then items: variable
  declarations (state space, type, alignment, array shape, initializer, attributes, linkage,
  `.ptr`), functions (`.entry`/`.func`, return and input parameters, tuning directives, an
  optional body), aliases. Further `.target` directives are part of the header
  (`Module.moreTargets`) or statements of a body (`Stmt.target`); see 5.1.
  `Module.config` gives the `Config` the module starts under.
- Dropped as meaningless for execution: comments, debugging directives, metadata sections.
- **Constant expressions are part of the core**, a change from the earlier plan to have the
  parser evaluate them. The tree is kept (`ConstExpr`), `ConstExpr.eval` gives the value, and
  `Const.toBits?` converts it to the type of the instruction or variable using it. The
  evaluation rules are spec text (4.5), so they belong in the formalization and not in
  untrusted glue.
- **The assembler is the reference for constant expressions,** because it is what folds them;
  no hardware is involved. The definitions agree with `ptxas` on every expression they
  evaluate (about 90 examples, read back from the GPU), and reject some that `ptxas`
  accepts. The cases:

  | Case | Spec | `ptxas` | Core |
  |---|---|---|---|
  | type of `&`, `\|`, `^` | text: usual conversions; Table 5: unsigned | usual conversions | usual conversions |
  | type of `%` | Table 5: signed | unsigned | unsigned (follows `ptxas`) |
  | shift count of 64 or more | "fully defined", not stated | count modulo 64 | rejected |
  | `c ? a : b`, one branch signed, one unsigned | both converted to unsigned | type of the chosen branch | rejected |
  | `c ? a : b` on doubles | allowed | rejected | allowed (follows the spec) |
  | integer literal of 2^64 or more | not stated | wraps to 0 | rejected |
  | decimal literal outside the range of a double | not stated | rejected if the nearest double is infinite, or if the number is below the smallest normal double and not a double itself | the same (`scripts/probes/literals.sh`) |
  | integer constant for a floating-point type, or the reverse | "converted to the appropriate size" | rejected | rejected |
  | `0f...` constant for `.f64` | not stated | zero-extends the 32 bits | rejected |
  | integer constant for `.b128` in an instruction | "converted to the appropriate size" | the 64 bits in the low half, zero above, also for a negative constant | the same (follows `ptxas`; `scripts/probes/operands.ptx` on the GPU) |
  | integer constant for `.b128` in an initializer | the same | writes the low half and leaves the rest unset | rejected |

- **Array shapes and initializers are read in `Syntax/Init.lean`**, without resolving names:
  the complete dimensions of a declaration (a first dimension left open is the number of
  elements the initializer lists), its size in bytes, and the elements of its initializer
  in order, each converted to the base type as a constant in an instruction is. The spec
  says little here, so `ptxas` is the reference again (`scripts/probes/variables.sh`), with
  these differences:

  | Case | Spec | `ptxas` | Core |
  |---|---|---|---|
  | a dimension of zero, `a[0]` | not stated | read as `a[]` | rejected |
  | `{ {1}, {3} }` for `a[2][2]` | "as in C": 3 goes to `a[1][0]` | values one after the other: 3 goes to `a[0][1]` | rejected: an inner list may be incomplete only if nothing follows it |
  | decimal constant for `.b8`, `.b16`, `.b32` | "converted to the appropriate size" | the single-precision value, or its low bits | rejected |
  | `0f...` constant for `.f64`, `.b64`, `.b16` | not stated | zero-extended or chopped | rejected |
  | a NaN for `.f32` | not stated | the default NaN | rejected |
  | a value for `.b128` | allowed | low 64 bits written, the rest left unset | rejected |
  | `{}` for an `.f16` array | no initializer for `.f16` | accepted | rejected |
  | `mask()` of a constant in PTX 7.2 | from 7.3 | from 7.2 | from 7.3 |
  | a register array in a parameter list without a body | not stated | not looked at | rejected |
  | a whole address in a `.u32` variable, with 64-bit addresses | "`.u8`, `.u32` or `.u64`" | accepted; on the GPU the four bytes after the variable hold the upper half of the address (`address-width.ptx`) | rejected: without `mask()` the variable must be as wide as an address |

- The parser is untrusted glue outside the core: it is to be checked by round-tripping and
  by comparing its accept/reject verdict with `ptxas`. It also resolves operator precedence.
- Not yet covered: how a constant converts for 128-bit, 16-bit floating-point and packed
  types (untested, so rejected); `.unified(...)` on address operands.

### 6.2 `Linked`

Status: implemented in `PTXLean/Core/Linked/` (provisional until the pilot); checked examples
in `Tests/Core/Linked.lean`. The rules on names, scopes, functions and aliases agree with
`ptxas` in two ways. By hand: the 151 small modules of `scripts/probes/linking.sh`, each with
its example, except for eight where the core is deliberately stricter (below), and the 140
declarations of `scripts/probes/variables.sh` (6.1, 6.3; fourteen stricter). By machine:
`lake exe linkfuzz` generates small modules that are valid by construction, changes each in
up to three random ways, and compares the verdict of `check` with that of `ptxas -c`. The
spec says little about these rules, so the assembler is the reference, and most of the
rules below were found by this comparison and not by reading.

The form the kernel executes. `link` resolves every name, evaluates every constant
expression, and has each instruction decoded once. It keeps name resolution and decoding
out of the execution loop and out of every proof about a step, at the cost of a translation
step and a second program type.

- **A function body becomes its instructions only.** A position (`pc`) is an index into that
  list; declarations, labels and block markers are gone. A label is the position of the next
  instruction; the label of a `.branchtargets`, `.calltargets` or `.callprototype` directive
  names that table, with its entries resolved where the directive stands. The directive
  carries its label in the syntax tree, since one without a label is a syntax error.
- **Registers are numbered per function** and carry their type (`RegRef`). A declaration
  `%r<4>` gives four. Variables in memory (`.param`, `.local`, `.shared`, and the parameter
  blocks of call sites) are numbered in a second table (`VarRef`); module variables in a
  third. Addresses are assigned later, by the memory layout.
- **Scopes follow the blocks.** A name is looked up in the enclosing blocks, innermost
  first, then among the module's variables, its functions, and the special registers.
  A block holds registers, variables and labels alike: a name is declared once per block and
  an inner declaration hides an outer one. A name is known from its declaration on, at
  module level too: a function can use what is declared before it, and itself. Variables,
  functions and the special registers share the module's namespace.
- **References to labels are the one exception to "declared before use".** A name that is
  not declared where it is used, or is declared as a position label, is settled by the
  innermost enclosing block that declares the name anywhere: if as a position label, the
  reference goes there, so branches can go forward and a block's own label wins over an
  earlier one outside; if as anything else, it is an error. A name declared as something
  else at the point of use (a register, a function) is that thing, even if a label of the
  same name follows. A label is not known outside its block. That a block's own later label
  wins over an earlier outer one changes where a branch goes; it is confirmed by a run on
  the RTX 5090 (`scripts/probes/label-scope.ptx`). All of this is how `ptxas` behaves; the spec is silent on most of it.
- **A guard** is a predicate register or a special register that is a predicate
  (`%is_explicit_cluster` is the only one).
- **A decoder is told whether an instruction is guarded** (`LInstr.guarded`; added
  2026-11-25 after a review). The kernel evaluates guards, the same way for every
  instruction, and a guard is not part of what an instruction does. But PTX forbids a
  guard on some instructions: `ptxas` rejects `@p st.param.b32 [arg], x` where `arg` is
  passed to a function (7.1; `scripts/probes/operands.sh`). That is a rule of the
  instruction, and the decoder could not state it while it saw the same input with and
  without the guard. It sees that there is a guard, not which.
- **A component selector needs a vector with that component** (`VarType.selects`; added
  2026-11-25 after a review). `r.x` is an error if `r` is a scalar register or a scalar
  special register, and so is `.z` of a vector of two. A scalar is stored like a vector
  of one, but that is how the frame keeps it, not something an operand can name. `ptxas`
  rejects the selector on a scalar; on a vector of two it crashes on a read of `.z` and
  accepts a write, where the core is stricter.
- **Functions.** Declarations of a function may precede its definition and must agree with
  it in kind, return values and parameters (state space, type, array shape, alignment; not
  names). The first declaration fixes the linkage; a later item repeats it or, unless it is
  `.extern`, gives none. Nothing may follow the definition. A function declared and never
  defined must be `.extern` and has no body; an `.extern` function cannot be defined in the
  same module.
- **Module variables.** A variable can be declared `.extern` any number of times and
  defined at most once (11.7.1); the declarations are one variable, known from the first.
  They must agree in type and array shape, where a dimension left open in an `.extern`
  declaration agrees with any size. A definition next to an `.extern` declaration must be
  `.visible`, `.weak` or `.common`. The linked module keeps the definition, or the first
  declaration. The core is stricter than `ptxas` in three points: it also requires the
  same state space and the same alignment, which `ptxas` does not compare, and it rejects
  a definition without a linking directive next to an `.extern` declaration in either
  order, where `ptxas` rejects it only if the `.extern` declaration comes first.
- **Variables in memory are linked too** (`LVar`): the declaration under one name, its
  complete shape, and its initializer as a list of elements. An element is bits, or the
  address of a variable or function, resolved. A name in an initializer must be declared
  before the variable, and is a `.global` or `.const` variable or a function (5.4.4). What
  number an address is depends on the memory layout, so it is filled in there (7.2).
- **Targets.** A `.target` directive in a body changes the architecture in force from there
  on (5.1). Each linked instruction carries the configuration it was decoded under
  (`LStmt.config`); a function carries the one it begins under.
- **Aliases.** `.alias a, b` follows 11.3.3: `a` is declared without a body, `b` is a device
  function defined in the module and not `.weak`, and the signatures agree. Both are
  declared before the directive. The name `a`
  resolves to `b`, and the declaration of `a` is not a function of the linked module.
  `ptxas` also accepts an alias of an alias; the core does not, since the spec wants the
  aliasee defined.
- **Operands keep their shape.** A resolved operand is the same grouping as in the syntax
  over resolved atoms (`OperandOf LAtom`): register, special register, register plus
  constant, variable address plus constant, constant, position, branch table, function, call
  targets, prototype, bit bucket.
- **Special registers are a closed list** of 89 (chapter 10), with their types. What they
  hold is defined with the machine state.
- **The decoded form is a parameter.** See below.
- Linking is per module. Combining modules (`.extern`, `.weak`, `.common`) is not modelled.
  This corresponds to `ptxas -c`, which is what the probes run.

**The static half of the instruction interface** lives here, so that layer 1 does not depend
on the kernel:

```lean
structure Decoder (Form : Type u) where
  decode   : Config → LInstr → Except DecodeError Form
  features : Form → List Feature
```

`Form` is one type for all decoded instructions, chosen by the instruction set. Linked
programs, `link` and `check` are generic in it. The decoder sees an instruction with
resolved operands and is where operand types are checked against the instruction type. A
`DecodeError` says whether the opcode is unknown, the instruction is not supported yet, or
it is invalid PTX. The guard is not the decoder's business: the kernel handles it uniformly.

### 6.3 `Check`

Status: implemented in `PTXLean/Core/Check.lean` (provisional); examples in
`Tests/Core/Linked.lean`.

`check` decides validity and returns the linked module: every `.target` exists in the
module's version and has allowed options; every declaration is legal; the module links,
which includes decoding and so operand typing; and every feature an instruction uses is
available under the configuration in force where the instruction stands (a `.target`
directive in a body changes it).
`Module.Valid` is the same as a decidable proposition. The dynamic semantics is defined on
linked modules, so everything it says is conditional on validity.

- **Declarations are checked on the module as written**, not on the linked tables, which no
  longer have everything: registers lose their alignment, alias declarations are dropped,
  and a `.callprototype` keeps its declarations unlinked. Every declaration must have a
  variable type of 5.4.2, be a register if it is a predicate, have alignments (its own and
  that of `.ptr`) that are powers of two, and a type that is available.
- **State spaces are checked against where the declaration stands** (5.1): the module holds
  `.global`, `.const` and `.shared` variables; a body also registers, `.local` variables and
  `.param` variables for call arguments; a kernel parameter is in `.param` space, one of a
  device function in `.param` space or a register; a texture, sampler or surface is a
  `.global` variable of the module or a kernel parameter. `.tex` and `.sreg` variables
  cannot be declared.
- **Array shapes** (5.4.3, 5.4.6): no dimension of zero; only the first may be left open,
  and then an initializer, an `.extern` directive or the place (an input parameter of a
  device function) must account for it; a register is not an array; a parameterized name
  `x<N>` is not an array, has no initializer and is not a parameter.
- **Initializers** (5.4.4): only on `.global` and `.const` variables, not of type `.f16` or
  `.f16x2`; the braces follow the shape and each value converts to the base type (6.1). An
  address needs a `.u32` or `.u64` variable, or `.u8` under `mask()`.
- **Signatures**: a kernel returns nothing; a device function or `.callprototype` returns at
  most one value (more needs the ABI switched off, which `ptxas -c` refuses).
- **Linking directives are checked where they are written** (11.7): none inside a function
  (on registers, local variables and parameters they are syntax errors); `.common` only on
  a `.global` variable of a data type, so not on a function; no initializer on an `.extern`
  variable.
- **Target options.** A module has one texturing mode: the one a `.target` of its header
  names, or unified. No other `.target`, in the header or in a body, may name a different
  one. `.samplerref` can be declared only in independent mode. `map_f64_to_f32` is
  rejected from `sm_13` on. The `debug` option is not checked: `ptxas` wants debugging
  sections with it, which the syntax tree drops.
- **The core names features of its own.** Gating used to cover only what the decoder
  reports. Declared types and special registers are not instructions and have versions too
  (`.b128` from PTX 8.3, `%clusterid` from 7.8 on `sm_90`), and so has the `mask()`
  operator of initializers (7.1; on a constant 7.3). The core names one feature per
  type (`.b128`), per special register (`%clusterid`) and for each use of `mask()`, and
  requires it wherever the type is declared, the register is read, in an operand or a
  guard, or the operator is written. When such a feature is
  available still comes from the feature table; the core holds no version data for them.
  `ptxas` does not gate the types in an `.extern` declaration or a `.callprototype`; the
  core gates every declaration.

Not checked: the restrictions around `call` (7.1), which need the instruction set; and how
much a state space holds (`.const`: 64 KB, 5.1.3; `.shared`: 48 KB or more per CTA,
5.1.7). The capacity is a limit of the device and of how the module is compiled, not a
property of the module as written:

- `ptxas` counts, for each kernel, the `.shared` variables its code uses, with their
  padding, against the capacity of the target it is told to compile for. A variable no
  kernel uses is dropped (`scripts/probes/limits.sh`).
- The driver compiles a module for `sm_120` with the capacity of `sm_120a`: a kernel with
  64 KB of `.shared` variables under `.target sm_120` runs on the RTX 5090
  (`shared-64k.ptx`).

For one day the core had a capacity rule in `check`, counted over the module. It rejected
that kernel, and it did not do what it was for (7.2, variables without storage). It was
taken out again (found in review, 2026-11-24).

`linkfuzz` covers these rules as well: it generates declarations with shapes and
initializers and changes their type, shape, state space and initializer at random.

A practical point found here: in files that use Lean's module system, some library
functions are opaque to the kernel (number-to-text conversion was the one that mattered).
The core avoids them in definitions, so that linking and checking a concrete module can be
verified by `decide`.

## 7. Layer 2: machine

### 7.1 `Thread` and `Machine`: state

Status: `Thread` (`PTXLean/Core/Thread`) and `Machine` (`PTXLean/Core/Machine`) are built,
with checked examples in `Tests/Core/Thread.lean` and `Tests/Core/Machine.lean`. Barrier
state, operations in flight and the trace are not part of `Machine` yet. That the state is
closed is decided; the rest is provisional.

```
Machine
├─ launch: what is fixed while it runs
├─ global and const memory, kernel parameters
├─ (the trace of events is computed beside a run, 7.3)
└─ CTAs (grouped into clusters by index)
   ├─ shared memory
   ├─ mbarrier objects, each at an offset of the shared memory (2026-12-02)
   └─ threads (grouped into warps and warpgroups by index)
      ├─ call frames: function, pc, phase, registers, where its variables are
      ├─ local memory: the frame variables of the calls in progress
      ├─ carry flag
      ├─ aligned instructions passed without executing them
      └─ arrivals at barriers of the CTA (the state of a barrier is these and no more)
```

What `Thread` contains and why:

- **Registers belong to a call, and are kept per component.** A PTX register is declared
  in a function, so each call has its own. `ptxas` accepts a vector component as a
  destination (`mov.u32 v.x, a`), so a register is stored component by component; a scalar
  register is its component 0, and a whole register is the concatenation of its
  components with component 0 in the low bits (`frames.ptx`).
- **A component that was never written has no value.** The spec does not say what reading
  one gives; `ptxas` accepts it without a warning; on the RTX 5090 a `.u32` register read
  this way gave `0x00fffdc0` in two runs, so it is not zero. A read returns `none`, which
  the kernel turns into undefined behaviour. This promises less than an arbitrary fixed
  value would: a compiler need not make two such reads agree. A theorem about a program
  therefore includes that it reads no register before writing it.
- **Memory that was never written is different:** the spec says it holds "an unknown but
  constant value" (8.2.6), so its bytes are concrete and come from whoever allocates the
  region (7.2). For a `.local` variable this rests on that sentence; a compiler that keeps
  the variable in a register would have to honour it.
- **The variables of a call are regions of local memory, supplied with the call.** The
  `.local` variables of a function exist once per call, and so do its `.param` variables:
  parameters and return values of a device function, and the blocks a function declares
  to pass arguments. The parameters of a kernel exist once per launch and belong to the
  machine. The spec fixes no stack layout and a program can observe the addresses, so the
  core does not compute them: whoever begins a call supplies the regions of the frame
  variables, with address and first contents, and `Frame.fits` says what they must
  satisfy (the declared size, a multiple of the alignment, writable, inside the local
  window; no overlap with what is allocated). A frame variable may be left without a
  region, for the reason given in 7.2 (variables without storage); `Frame.placesNamed`
  says that those the function names have one. This is the layout idea of 7.2 applied to calls: a
  theorem holds for every choice that fits. A return frees the regions. Each variable is
  a region of its own, so bytes that run over the end of a local array are a fault.
- **A `.param` variable of a call is in local memory from the start.** The spec puts a
  parameter there once its address is taken ("located on the stack frame and its address
  is in the `.local` state space", Table 7; `frames.ptx` confirms that `ld.local` at that
  address reads the argument). Doing it always is the same to a program that does not
  guess addresses, and needs one mechanism instead of two.
- **`pc` and phase are per frame.** A caller is in the middle of its `call` while the
  callee runs. A thread has exited when it has no frame left; there is no separate status.
- **The carry flag** of the condition code register (`add.cc`, `addc`, `sub.cc`, `subc`,
  `mad.cc`, `madc`) belongs to the thread, with no value until it is written. It does not
  survive a call: "the condition code register is not preserved across calls" (9.7.2), so
  it has no value after a call begins and after a call returns. The spec does not call a
  read of it there undefined; it only withholds the value. The model goes further and
  gives such a read no meaning, reported as a read of a register that was never written
  is (`UBReason.noCarry`). This is a restriction of the model, on the safe side, and not
  a claim that the spec makes the program undefined: a theorem about a program includes
  that it does not read the flag there, and a program that does is outside what the model
  describes (on an RTX 5090 it reads the flag from before the call, and 0 at the start:
  `carry.py`).
  The flag has a kind (`FlagKind`, 2026-12-02, with `sub.cc` and `subc`): the carry of an
  addition or the borrow of a subtraction. The spec has one flag for both, but the device
  keeps the flag of a subtraction the other way round, so an `addc` after `sub.cc` and a
  `subc` after `add.cc` do not give what the formulas give (`docs/deviations.md`, D15).
  By the rule for such forms they are not defined: the read of a flag of the other kind
  is `unsupported`. Within a kind the model follows the formulas, which the device does
  too. One field with a kind, and not two flags: a write of either kind replaces the
  flag, as on the device. The alternative, a bit the oracle chooses once and the thread then keeps,
  would describe those programs too; it is not built because nothing wants to read a
  flag it did not set. It needs no probe, because it removes a promise.
- **The aligned instructions a thread has passed** (`Thread.passed`, 2026-12-02): the
  function and position of each aligned collective instruction the thread went past
  because its guard failed. It is what tells the visits of such an instruction apart
  (8.5). No effect reads or writes it: the kernel writes it when a thread passes such an
  instruction, and reads it when it decides whether the threads of a warp are at the
  same place. It is state a device does not have; it stands for the order in which a
  warp on a device comes to an instruction, which the model's schedules do not keep.
- **The arrivals of a thread at barriers** (`Thread.arrivals`, 2026-12-02): the barriers
  of its CTA it has arrived at and that have not completed since, each with the thread
  count, whether the thread waits, whether the instruction was aligned, where it stands,
  and its place in the order of arrivals. The state of a barrier is what the threads of
  the CTA have here (8.5).
- **The asynchronous copies of a thread** (`Thread.copies`, 2026-12-02): how many it has
  initiated, those that are in no group yet with their destinations, the groups no
  wait has seen complete, and the copies of the groups a wait has. Bookkeeping only: the bytes are copied when the copy is
  initiated (8.5).
- **Laws** (`Thread/Lemmas.lean`): a component or register that was written holds that
  value and no other changes; a register is its components; a call begins with a frame
  whose registers have no value, and leaves the callers' frames and what their local
  memory holds; a call that returns at once leaves the thread as it was, except that the
  carry flag has no value; the carry flag has no value after a call begins or returns; a
  return frees the variables of the frame and nothing else; local memory stays well formed.

A frame also remembers where its `call` instruction wants the return values (`rets`,
2026-11-26), because the caller is in the middle of its `call` while the callee runs and
the return of the callee has to put them there (8.5).

Not built in `Thread`: memory a call allocates while it runs (`alloca`) and the stack
pointer (`stacksave`, `stackrestore`). They come with those instructions, as further
regions the frame owns.

What `Machine` contains and why:

- **A machine is one launch** of one kernel. What the host did before is the memory the
  machine starts with; other launches, and CUDA graphs that order them, are outside.
  Chaining launches is a layer above: global and constant memory belong to the context
  (5.1.4, Table 7), so the memory one launch ends with is what the next starts with
  (`global-persist.ptx`). That nothing else touches the memory while the launch runs will
  be a named assumption (9.1).
- **All threads exist from the start**, each at the first instruction of the kernel. The
  device starts CTAs as others finish (3.1). That is one of the orders in which the
  threads here can take their steps, because a thread that has not moved has done nothing
  another could observe; so what holds for every order holds on the device. Two things
  need care. Shared memory a new CTA gets may be what an earlier one left: covered, since
  its first contents are supplied and arbitrary. And termination is covered only if it is
  proved without assuming that every thread gets a turn: a CTA that spins until another
  CTA writes a flag hangs on a device that starts the other only afterwards, and here
  that is the order in which the other never moves. Within a cluster the CTAs do run
  together. What is given up: a fact that holds only because CTAs run in waves cannot be
  proved, and performance questions that depend on how many CTAs run at once are outside.
- **A CTA has a life: not started, live, exited.** One thing about a CTA whose threads
  have not moved can be observed after all: whether its shared memory is there for the
  other CTAs of its cluster. The spec says the CTA that accesses "has to make sure that
  the shared memory of the peer CTA exists" and that the peer "hasn't exited" (2.2.2), and
  its examples meet at a cluster barrier first. So a CTA has started once one of its
  threads has taken a step, which the kernel records (`Machine.markStarted`); it has
  exited when all its threads have; and its shared memory is there for its peers only in
  between (`Machine.ctaLive`). At the start no CTA has started. A program that reaches
  into a peer without making sure of it first has an order of steps in which the access is
  undefined, so it cannot be proved safe. The first version let a CTA reach a peer from
  the start (found in review, 2026-11-24). Not modelled: `clusterlaunchcontrol.try_cancel`
  (sm_100), which can keep a cluster from ever starting; it is on the list for the
  coverage pass.
- **The launch is an input with conditions** (`Launch`, `Launch.admissible`), like the
  layout it contains. The host chooses the kernel, the grid, block and cluster
  dimensions and the dynamic shared memory; the environment fixes where things are and
  the special registers the driver sets. A launch that is not admissible has no machine.
  The conditions: an admissible layout; a kernel with a body for `sm_70` or later; no
  empty dimension; a block of at most 1024 by 1024 by 64 threads (10.2) and 1024 in all
  (not in the spec, but the device refuses more); a grid within the bounds of 10.7; a
  grid that is a whole number of clusters; the kernel's directives `.maxntid`,
  `.reqntid`, `.reqnctapercluster`, `.maxclusterrank` and `.explicitcluster`; a place for
  every kernel parameter; and what the spec promises of the registers the environment
  sets.
- **A condition on launches is the unsafe direction.** For programs, being stricter than
  `ptxas` is safe: fewer programs can be reasoned about. For launches it is the other way
  round: theorems hold for every admissible launch, so a condition takes launches out of
  what they cover. Each condition is therefore something the spec promises of every
  launch, or a launch the driver is known to refuse (`scripts/probes/launch.sh`). It is
  not claimed that the driver accepts every admissible launch. A device has limits of its
  own, and they are left out: the size of a cluster (8 CTAs on the RTX 5090), and the
  capacity of shared memory (6.3). The target
  of the module is not asked about clusters either: they exist from `sm_90` on, but that
  is a matter of the device, and the RTX 5090 launches a module for `sm_80` in clusters.
  The first version required `sm_90` (found in review, 2026-11-24).
- **A register computed from the position holds its value in full**
  (`Launch.positionValue_lt`). For that a cluster has fewer than `2^32` CTAs, which the
  spec implies: `%cluster_nctarank` is a 32-bit register and `%cluster_ctarank` is below
  it (10.16, 10.17). The bounds on the grid alone allow a cluster of `2^32` CTAs, and
  then both registers read 0 (found in review, 2026-11-24). The bounds on blocks and
  grids keep the other registers below `2^32`.
- **Cluster dimensions** are there if the host gives them or the kernel has
  `.reqnctapercluster`; the driver then uses the directive's, and `%is_explicit_cluster`
  is true in both cases (observed).
- **Positions are two linear indices**: of the CTA in the grid and of the thread in the
  CTA, with `x` running fastest. `%tid` and `%ctaid` are their coordinates. Warps,
  warpgroups and clusters are derived, not separate containers:
  - *Warps are runs of 32 consecutive threads* and the lane is the index in the run:
    "each warp contains threads of consecutive, increasing thread IDs with the first warp
    containing thread 0" (3.1). What is assumed is that the thread ID meant there is the
    linear index; `ids.ptx` confirms on the RTX 5090 that `%laneid` is the linear index
    modulo 32 and that a shuffle from lane 0 reads the thread at the start of the run.
    The warp size is 32, as `WARP_SZ` already is in `Syntax`.
  - *The cluster of a CTA and its place in it* are quotient and remainder of `%ctaid` by
    the cluster dimensions, and the rank is the linear index of the place (confirmed by
    the same probe).
- **Special registers are of three kinds** (`SpecialReg.Source`): computed from the launch
  and the position (`%tid`, `%ctaid`, `%laneid`, the lane masks, the cluster registers,
  `%dynamic_smem_size`); set by the environment and fixed for the launch (`%gridid`,
  `%envreg`, the shared-memory sizes, `%nwarpid`, `%nsmid`, the registers of versions 9.4
  and 9.5), a table in the launch record; and changing over time (`%clock`, `%globaltimer`, the performance
  counters), which the oracle answers. `%warpid` and `%smid` are of the third kind: the
  spec says they give the location "at the moment when read", and on the RTX 5090 three
  consecutive warps had `%warpid` 2, 3 and 0. An environment register the launch record
  does not list has no value.
- **A register the environment sets has a scope** (`SpecialReg.scope`): once for the
  launch; per cluster, for `%locality_domain_id`, which is then the same in all CTAs of a
  cluster (10.36, `Launch.envValue_sameCluster`); or per CTA, for the per-CTA global
  memory, the supplemental-SM flag and `%envreg`, which "can contain cta-wide or
  grid-wide values" (10.27). The launch record has a table for each scope: values per
  CTA, values per cluster, and values for the launch, which also hold where the other two
  list nothing. A register is looked up only in the table of its scope
  (`Launch.envValue`), so that it has one value in a cluster or in the launch needs no
  condition, and checking the tables takes one pass. The first version did not require
  the cluster's value to be one and refused `%envreg` per CTA; the second listed
  cluster values per CTA and compared them, which took time quadratic in the number of
  CTAs (both found in review, 2026-11-24).
- **A value in these tables has the form the spec promises** (`Launch.valueOk`,
  `Launch.valueOk_of_envValue`), so a machine does not show a value the register cannot
  have. It fits the register. `%total_smem_size` is a multiple of 128, which both
  allocation units of 10.30 are, and at least the dynamic shared memory;
  `%aggr_smem_size` is at least that plus the size of the memory reserved for system
  software, `%reserved_smem_offset_cap`, if the launch lists it (10.29, 10.31; on the
  RTX 5090 the aggregate is exactly the user's shared memory plus that size). If the
  launch lists all three, they describe one allocation: the user's shared memory is the
  aggregate minus the reserved size, and the total is that rounded up to the allocation
  unit, so less than 256 bytes more. `%perctamemorysize` is a multiple of
  1024, and 0 or at least what `.minperctamemory` asks for (10.35).
  `%locality_domain_supplemental_sm` is 0 or 1 (10.37). `%nsmid` is not 0, because
  `%smid` ranges from 0 to `%nsmid`-1 (10.8). Each of these can be decided from the
  launch and the kernel alone. Deliberately not asked:
  - that `%total_smem_size` covers the `.shared` variables of the module. The spec says
    it counts what is allocated "statically and dynamically", but on the RTX 5090 a
    `.shared` variable the kernel does not use is not counted (`smem-size.ptx`), so that
    condition would exclude launches that happen;
  - that the user's shared memory lies outside the reserved region. The spec makes an
    access to that region undefined (10.29) but does not say what the offsets of
    `%reserved_smem_offset_begin` and `_end` count from. A wrong reading in a condition on
    the start would exclude launches that happen; as a rule for `ld` and `st` it only
    makes more accesses undefined. So it is left for those instructions;
  - bounds that depend on the device, such as the number of locality domains.

  The first version left all values free, the second asked only for the multiples, the
  third did not relate the aggregate to the reserved size, the fourth not the total to
  the two (all found in review, 2026-11-24). Relations the spec states between these
  registers are checked; nothing beyond that. Still open: that `%smid` is below `%nsmid` is a
  condition on the oracle (9.1); that the two registers of per-CTA global memory are
  used only in a kernel with `.minperctamemory` (10.34, 10.35) is a rule for `Check`;
  and the machine does not require that per-CTA global memory is there.
- **The memory at the start is supplied** (`Start`), under conditions that `Machine.init`
  checks: the arguments of the kernel; global and constant memory as they are when the
  launch begins; for each CTA the regions of its shared memory, one per `.shared` variable
  of the module and one for the dynamic shared memory, where the `.extern .shared` arrays
  of open size are placed; for each thread the regions of the kernel's frame variables.
  The contents of shared and local memory are free (8.2.6). Kernel parameters are
  read-only.
- **Global and constant memory are not initialized by a launch.** Initializers are
  applied when the module is loaded; on the RTX 5090 a `.global` variable declared as 7
  and incremented by the kernel reads 7, 8, 9 in three launches. So a start supplies both
  memories whole, with free contents. Required is a region for each variable the module
  defines, at its place and of its size (`Layout.holds`), global regions outside every
  window, constant ones inside theirs and read-only. `Layout.image` is the memory right
  after loading and is one such memory (`Layout.holds_image`). The first version built
  the image at every launch, so a second launch could not be stated (found in review,
  2026-11-24).
- **Memory as a thread sees it**: global, constant and parameter memory are the
  machine's, shared memory is that of its CTA, local memory its own (`Machine.mem?`). For
  `.shared::cluster`, an offset of the shared window belongs to the CTA of the cluster
  that owns the slice (7.2), if that is the CTA itself or one that is live
  (`Machine.sharedOwner?`).
- **Where a variable is says which memory holds it** (`Machine.addr?`): a state space
  and an offset. The state space a variable is declared in is not enough: a kernel
  parameter is in parameter memory, but the `.param` variables of a call are in local
  memory (above). The first version returned the offset alone, so both could be "offset
  0 of `.param`" (found in review, 2026-11-24).
- **Laws** (`Machine/Lemmas.lean`): index and coordinates determine each other; the
  ranges the spec guarantees for `%tid`, `%ctaid`, `%cluster_ctaid` and
  `%cluster_ctarank`; the CTAs of a cluster are found by rank; a register set per cluster
  has one value in a cluster; replacing a thread, a shared memory or the memory of a
  state space changes that and nothing else; at the start no CTA has started and a CTA
  reaches no shared memory but its own, and another CTA is reached only while it is
  live; a machine starts only from an admissible launch, has exactly its threads, each in
  one call of the kernel at its first instruction with no register written; its global
  and constant memory are the ones supplied and hold the variables of the module; and
  every memory is well formed. Not proved: that the memory a launch ends with is one the
  next can begin with. That needs `Step`.

The state of a barrier is with the threads (`Thread.arrivals`, 2026-12-02, with `bar.sync`;
8.5). So is what a thread keeps of its asynchronous copies (`Thread.copies`, 2026-12-02,
with `cp.async`; 8.5): which of them are in no group yet, the groups no wait has seen
complete, and the copies of the groups a wait has. The bytes of a copy are not kept, because a copy is performed when it is
initiated; that it is in flight shows in the trace. The trace is no part of the machine
either: it is read off a run (7.3). Further kinds of operations in flight (bulk copies,
`mbarrier` objects) come with their instructions. Which further kinds of state the core carries before the lock (for
example tensor memory) is decided by the coverage pass (section 11). Memory a module only
declares (`.extern` with a size) is there only if the host's regions contain it: linking
several modules is outside.

### 7.2 `Memory`

Status: implemented in `PTXLean/Core/Memory/` (provisional until the pilot); checked
examples in `Tests/Core/Memory.lean` and `Tests/Core/Variables.lean`. Revised on 2026-11-21
after an outside review of the design, whose four findings all held; each has an example
in `Tests/Core/Memory.lean`. What owns which memory is the machine state (7.1) and not
built yet.

- **A memory is a set of regions** (`Mem`). A region is a range of addresses that is
  allocated, with its bytes and a write flag. One region is one object: a variable, a buffer
  from the host, a stack allocation. An access must lie inside a single region. Outside
  every region, across the end of one, into a read-only one for writing, or at an address
  that is not a multiple of the access size (6.4.1) it is a `Fault`, which the kernel will
  turn into undefined behaviour.
- **Regions are per object, not per state space.** The spec promises nothing about how
  objects lie relative to each other (5.1.6). What this gives is exact: an access that
  straddles the end of a region is a fault, even if the next region begins right there.
  That is stricter than the hardware. It does not give more: addresses are numbers and
  carry no trace of the object they were computed from, so an address that started in one
  variable and was moved wholly into another is a valid access to the other. A proof that
  pointer arithmetic stays inside its object must have that in its hypotheses; the memory
  does not check it (after review, 2026-11-21).
- **There is one memory per state space and owner**, not one flat address space: global and
  constant memory once, shared memory per CTA, local memory per thread. An address in an
  instruction that names a state space is an offset in that space, as in the spec.
- **Generic addresses resolve through windows** (`Windows`, 6.4.1.1): `.const`, `.local`,
  `.shared` and the kernel parameters appear as ranges of one address space, and an address
  outside them is global. Two questions are kept apart:
  - *Which memory holds the bytes.* `resolve` gives space and offset for a generic address,
    `route` for an address in an instruction that names a state space.
  - *Which conversions are defined.* `generic?`, `toSpace?` and `inSpace` are what `cvta`,
    `cvta.to` and `isspacep` compute.

  They differ for the kernel parameters, whose window is part of the global window
  (9.7.10.22). On the GPU `isspacep.global` is true for the generic address of a
  parameter, `cvta.to.global` returns it unchanged, and `ld.global` reads the parameter
  through it (`param-window.ptx`). So `inSpace` and `toSpace?` count the parameter window
  as global too, and `route` sends a global address in it to the parameter memory. The
  first version had `isspacep.global` true and `cvta.to.global` undefined for the same
  address (found in review, 2026-11-21).
- **The shared window is the window of a cluster, cut into slices** (`Windows.slice`).
  The CTA of rank `r` owns the offsets from `r * slice` on. That the slices are equally
  far apart and in the order of rank is an assumption taken from the device: the spec
  says what `mapa` and `getctarank` give in terms of which CTA owns an address (9.7.10.26,
  9.7.10.27), not how addresses are laid out. The distance itself is an input. So the same `.shared` variable
  has a different address in each CTA of a cluster, and an address says whose shared
  memory it is in (`Windows.owner`). On the RTX 5090 the slices are 16 MB apart, `mov`
  gives `0x400 + r * 0x1000000` for the first `.shared` variable, `isspacep.shared` is
  true only at the CTA's own slice and `isspacep.shared::cluster` at all of them, and two
  clusters use the same addresses (`cluster-shared.ptx`). `inSpace` and `toSpace?`
  therefore take the rank; `inCluster` is the test for `.shared::cluster`. A layout places
  a `.shared` variable in a slice, and a slice is a multiple of its alignment. A launch
  without clusters is the case of one slice, which is the default. A slice is empty only
  if the window is. With that, the shared memory of a cluster is exactly the `.shared`
  spaces of its CTAs taken together (`Windows.inCluster_iff`), and in particular every
  address in the `.shared` space of a CTA is in the shared memory of its cluster, as
  5.1.7 has it (`Launch.inCluster_of_inSpace`). The first version accepted an empty
  slice in a window that was not, and then the base of the window was in the `.shared`
  space of rank 0 and in no cluster (found in review, 2026-11-24). Whether an access
  that names no state space may reach another CTA's slice is decided with `ld` and `st`.
- **A variable may have no storage.** The spec gives every declared variable storage.
  `ptxas` drops a variable the code does not use, and then nothing the core asks of that
  variable holds on the device. With an unused `.shared` byte aligned to 32 MB added to
  `cluster-shared.ptx`, `ptxas` writes the same object file and the launch runs with
  slices 16 MB apart, which is not a multiple of that alignment; the same happens with
  an unused array larger than a slice. If the core required storage for every variable,
  a theorem about such a module would be about launches the device does not do, and not
  about the one it does. So storage is optional:
  - A layout may leave a static variable without a place, and a call may leave a frame
    variable without a region. Nothing is asked of a variable without storage.
  - It has no address (`Layout.addr?`, `Frame.addr?`, `Machine.addr?`), and an
    instruction that names it has undefined behaviour.
  - A theorem says which variables it needs. `Layout.placesNamed`, `Frame.placesNamed`
    and, for the start of a launch, `Start.placesNamed` say that every variable an
    instruction names has storage. That is an **assumption** about the device, to be
    listed in `Trust` (9.1): it holds if the assembler keeps what the code uses.
  - The code that counts for a launch is that of its kernel and of the functions the
    kernel can reach through the names in the code (`LModule.reach`). `ptxas` gives each
    kernel the `.shared` variables it uses: with a second kernel that alone uses the
    aligned byte, launching the first is as before (cluster-other-kernel in `run.sh`).
    The first version of `Start.placesNamed` asked for the variables of every function
    of the module (found in review, 2026-11-24). A function reached only through an
    address read from memory is not found, and a theorem about such a program lists it;
    leaving a function out makes the assumption weaker, never a theorem wrong.
  - **A place means storage.** When a launch begins there is a region for every placed
    variable, also for one the module only declares (`.extern`): `Layout.holds` for
    global and constant memory, `Start.sharedStatics` for shared memory. On the RTX 5090
    an `.extern .shared` array of 16 bytes that nothing defines has storage of its own
    (`shared-extern-sized.ptx`). Only the `.extern .shared` arrays of open size are
    names without storage of their own. Before, a placed `.extern .shared` variable had
    an address and the start could not give it a region (found in review, 2026-11-24).
    The memory right after loading holds all placed variables only if the module
    defines them (`Layout.ownsPlaced`, `Layout.holds_image`).
    `Layout.complete` and `Frame.complete` say that every variable has storage, which
    is what the spec says and what the device does for a module without unused
    variables.
  - An initializer that stores the address of a variable without a place has no value,
    and then there is no image.

  The first version required storage for every variable. The second added a capacity
  rule to `check` to keep unused variables small; alignment defeats it, and it rejected
  kernels that run (6.3) (both found in review, 2026-11-24).
- **The layout is an input** (`Layout`): the windows, the place of every static variable
  (`.global`, `.const`, `.shared`, at module scope or in a body) and the address of every
  function. A program can observe addresses, and neither the spec nor the toolchain promises
  particular ones, so the core does not compute them. It states what a layout must satisfy
  (`Layout.admissible`): well-formed windows, every variable that has a place at a multiple
  of its alignment with the size its declaration gives, inside its state space, no two
  overlapping; the
  functions at different addresses below `2^bits`, so that they are still different once
  stored. A theorem about a program holds for every admissible layout; a test supplies the
  layout it observed. The capacity of a state space is part of this: an admissible layout
  fits its windows.
- **A layout places names, and a name is not always an allocation.** Two variables the
  module defines never overlap. An `.extern .shared` array of open size is a name for the
  shared memory the launch provides: `ptxas` gives all of them the same address, after the
  `.shared` variables of the module (`shared-extern.ptx`). So those names may coincide,
  with each other only. With a size, an `.extern .shared` variable is placed like any
  other. The first version required all names to be apart, which ruled out the layout
  the GPU has (found in review, 2026-11-21).
- **The initial memory of a module** (`Layout.image`) is built from the layout and the
  linked module: one region per variable the module defines in `.global` and `.const`
  space, holding its initializer and zero elsewhere, the constant ones read-only. For the
  initializers `ptxas` stores itself the bytes are the same (`variables.sh`). `.extern`
  variables, `.shared` variables and host buffers are added by the launch. There is an
  image only for an admissible layout, and it is proved to hold exactly the variables the
  module defines, each at its address with its size, initial bytes and write flag
  (`Memory/Image.lean`). The image is the memory when the module has been loaded. It is
  not built again for a launch (7.1).
- **Bytes are always concrete.** Memory the spec leaves uninitialized ("unknown but
  constant", 8.2.6) gets its bytes from whoever allocates the region; there is no
  "undefined byte" value.
- **Values are little-endian** (section 12).
- **Laws** (`Memory/Lemmas.lean`): a value stored is the value loaded from the same place;
  a store does not change what is loaded from bytes it does not touch; a store allocates
  and frees nothing; the generic address of an offset in a window resolves to that space
  and offset, and is aligned as the offset is; `cvta.to` is defined exactly where
  `isspacep` is true, converting back gives the generic address again, and an access
  through the converted address reads the same memory.

Local memory and the `.param` variables of calls are in `Thread` (7.1); the regions a
launch adds are in `Machine` (7.1).

### 7.3 `Trace`

Status: built (2026-12-02, pilot 9; `Core/Trace/Basic.lean`, `Core/Trace/Lemmas.lean`),
for memory operations, barriers, groups and asynchronous copies; the qualifiers of an
access beyond `atomic` come with the instructions that have them. What was decided before
is below; what was built:

- *The trace is read off a run and is no part of it.* `Trace.ofRun` computes the events
  beside `Run.exec`, from the state each step begins in (`Trace.ofStep`). Neither the
  step nor the run nor any law about them is changed, and a statement about
  `Run.Behaves` does not mention events. This answers open question 9: the events no
  program performs (a barrier completes, threads execute a collective instruction
  together, a thread exits) are computed from what `Step.completes?` and
  `Step.meeting?` say of the state, by the same functions the step uses; the theorem
  "leaving the events out gives the step" is not needed, because there is nothing to
  leave out. What is proved instead: the trace of two stretches of a schedule is the
  trace of the first and then that of the second (`Trace.ofRun_append`); the step that
  completes a barrier has one event, for the threads the step moves on, and none if it
  fails (`Trace.ofStep_parked`, after a review: the first version had the event also
  for a failing step); the operations of the step of a thread are by that thread.
- *Events* (`Trace.Event`): `at` (a thread executes the instruction at a place, one for
  each step it takes at an instruction; the events of a thread are the way it took),
  `op` (a load or a store: the thread, the memory, the address, the number of bytes,
  what an atomic operation says of itself, and the asynchronous copy it belongs to if it
  does; an access that faults is recorded too, as the last event of its run), `arrive` (a
  thread signals its arrival at a barrier of its CTA, and whether by an aligned
  instruction), `barrier` (a barrier completes for these threads), `group`, `initiate` and
  `observe` (a thread initiates a copy; a wait saw copies complete), `exit`. The events
  that came with later instructions are with them below: `release` and `acquire` (an
  `mbarrier`), `issue` and `deliver` (a copy an `mbarrier` tracks), `fence`, and
  `clusterCome` and `clusterGo` (the barrier of a cluster, 8.5).
- *Three properties*, each a check on the list and the proposition that it holds:
  `Synchronized`, `RaceFree` and `Uniform` (9.1). What orders two operations: the order
  of an agent's own operations, the completion of a barrier, and the initiation and the
  observed completion of an asynchronous copy, whose operations are those of an agent
  of its own (`Trace.step`). The exit of a thread orders nothing, and a group step
  orders nothing: fewer edges make the premise harder to have.
- *Checked* on runs that can be evaluated (`Tests/Kernels/Exchange.lean`, `Counter.lean`,
  `Tests/Instructions/Bar.lean`, `CpAsync.lean`): the exchange kernel is synchronized and
  uniform under the schedules tried, and not synchronized without its barrier, also
  under a schedule that gives the right result; the counter is race free and not
  synchronized; a kernel whose threads come to a barrier in different rounds of a loop
  is not uniform; a load of the destination of a copy before a wait is not synchronized.
- *An `mbarrier` orders through its phases* (2026-12-02; `Trace.Phase`, the events
  `release` and `acquire`). What a thread did before it arrived at an object with release
  semantics, in a phase, is before what a thread does after a wait with acquire
  semantics that was answered yes for that phase (9.7.15.16.19). So beside the agents, a
  phase of an object can be after an operation (`Trace.Mark`). An arrival or a wait with
  `.relaxed` is no event, and a wait that is answered no is none: "there is no ordering
  and visibility guarantee for memory accesses requested by the thread after
  `mbarrier.arrive` having release semantics and prior to `mbarrier.test_wait`". A phase
  is of one object: the object at an address after an invalidation and a new
  initialization is another (`Mbar.life`). Tried in `Tests/Instructions/Mbarrier.lean`:
  two threads that hand a value over twice through two objects are synchronized under
  four rules for who is next; with the store after the arrival, or with a relaxed
  arrival, they are not, also where the result is right.
- *A copy an `mbarrier` tracks* (2026-12-02; the event `deliver`). The copy is an agent
  of its own, and it is in the asynchronous proxy: "a proxy fence is required to
  synchronize memory operations across different proxies" (8.6), and the causality order
  of the spec relates two operations of different proxies only through such a fence. So
  what the thread did before is not before the copy, where for `cp.async` it is. Before
  such a copy is what the asynchronous proxy did before, for a
  thread that has seen it complete ("using the same proxy, and by the same thread block",
  8.9.5; the event `issue`), and of the generic proxy only what a proxy fence orders
  before it (the next point). What the copy did is
  before what a thread does after a wait with acquire semantics that was answered yes
  for the phase the completion landed in: "the completion of a `cp{.reduce}.async.bulk` operation is
  followed by an implicit generic-async proxy fence" (9.7.10.28.2), and "when the current
  phase of the `mbarrier` object is complete, it implies that all asynchronous operations
  tracked by this phase are complete" (9.7.10.28.1.2). **The completion carries the
  operations of its own copy and no others** (2026-12-03): the complete-tx "is ordered
  only with respect to the memory operations performed by the same asynchronous
  instruction, and in particular it does not transitively establish ordering with respect
  to prior instructions from the issuing thread" (8.9.1.1). So a thread that waits for the
  second of two copies to a buffer is not after the first by that; it is when it has
  waited for the first too. (Until then the delivery of any copy that was after an
  operation carried it on, which the sentence rules out.) Tried in
  `Tests/Instructions/Mbarrier.lean`: a buffer filled once and read after the wait is
  synchronized, and so is one filled twice without a read in between; a load before the
  wait, a store to the buffer before the copy, and a load between two copies, are not.
- *A proxy fence* (2026-12-03; the event `fence`, `Trace.After`). `fence.proxy.async`
  "establishes an ordering between memory accesses that may happen through different
  proxies", between the generic and the asynchronous one, in both directions
  (9.7.15.4). Such fences "take effect within a single thread", and "their cross-proxy
  synchronizing effect composes with other forms of synchronization according to the
  rules of the Memory Consistency Model". Chapter 8 has a rule for one kind of proxy
  fence, the one for aliases: "there is an alias proxy fence along the base causality
  path from X to Y" (8.9.5). The same is taken for this kind. So beside what is after an
  operation, the trace keeps what is after it *by a way with a fence*: a thread that is
  after the operation and executes a fence that covers its memory is, from then on, and
  so is whatever that thread is carried on to by a barrier, a phase of an `mbarrier`, or
  a copy of `cp.async`. A tracked copy is after an operation of the generic proxy if the
  thread that starts it is after it by a way with a fence. This is how the fence is
  used: every thread that read a buffer executes the fence and they meet at a barrier,
  and one of them starts the copy that fills it again. The fence covers all memory
  without a state space, global memory with `.global`, the shared memory of the CTA of
  the thread with `.shared::cta`, and that of every CTA of its cluster with
  `.shared::cluster`. In the other direction
  nothing is added: what is after an operation of the asynchronous proxy is after it
  through its completion, which is a fence already. *Rejected: the fence orders only for
  the thread that executes it and starts the copy.* Fewer edges, and safe; but then the
  pattern above would not be synchronized, and it is the one NVIDIA documents: in the
  CUDA Programming Guide (4.13.2, "Using the Tensor Memory Accelerator") every thread
  executes the fence, the block meets at `__syncthreads()`, and one elected thread starts
  the copy. That the rule of the alias fence holds for this kind is still a reading: the
  spec states it for aliases only.
  *A copy that completed in an earlier phase* (2026-12-04; the mark `landed`). A wait
  with acquire semantics also makes visible "all `cp.async.bulk` asynchronous operations
  using the same `mbarrier` object requested prior, in program order, to
  `mbarrier.arrive` having release semantics during the completed phase"
  (9.7.15.16.19). The copy is before the waiter through the phase its completion landed
  in, which is that phase when the bytes were expected in it. And where the completion
  landed in an earlier phase, which the issuing thread did not wait for itself: when
  that thread arrives at the same object with release semantics, the phase it arrives in
  is after the operations of the copy. Only of that copy, as with the delivery: the
  arrival carries what its thread is after as before, and a copy is not something its
  thread is after. (Until then the model was stricter than the spec here; found by Astra
  on 2026-12-03.) *Still stricter, and meant:* a copy whose completion has not been
  delivered when its thread arrives is not put before that phase by this arrival. The
  sentence read without the completion would order a copy that is still in flight. If
  the completion is delivered in the same phase later, the delivery puts it before the
  phase; if in a later one, it is before that later phase only. A copy of `cp.async` is
  not ordered by this rule at all: the sentence is about bulk copies, and the one before
  it gives `cp.async` its own, through `cp.async.mbarrier.arrive`.
  `fence.proxy.alias` is an event that orders nothing: no location has two addresses.
- *Memory fences, and the patterns of strong loads and stores* (2026-12-03;
  `Trace.carryFence`, `Trace.carryOp`). What was missing of 8.8 and 8.9:
  - *The Fence-SC order* is the order of the trace: `fence.sc` operations (and `membar`)
    that are morally strong relative to each other, each with a scope that includes the
    thread of the other, are ordered as they come. The spec asks of that order that it
    is acyclic, relates every such pair and does not contradict the causality order
    (8.9.3, 8.10.2), which the order of a run does. It is transitive through a fence.
  - *Release and acquire patterns.* The trace remembers which bytes hold the write of a
    release pattern that carries what is after (`Mark.holds`: a release operation of a
    thread that is after; a strong write after a release fence of it; a strong write to
    bytes that hold such a pattern of the same thread), and takes it away with the next
    write to any of the bytes. A strong read of exactly those bytes that is morally
    strong relative to the write observes it (8.9.2); with `.acquire` it completes the
    pattern, and otherwise it is remembered (`Mark.seen`) for an acquire fence or an
    acquire operation on the same bytes. The thread is then after if the first
    operation of the one pattern and the last of the other are morally strong (8.9.4).
    Before and after are of instructions (after a review, which had three cases against
    the first version): a release pattern carries what came before the first
    *instruction* of it, so not the other elements of a vector store with `.release`,
    not the load of an atomic operation that releases, and not the release store itself
    when a second store follows; an acquire pattern is for what comes after its last
    instruction, so not for the store of an `atom.acquire`. The trace knows where a
    thread begins an instruction (the event `at`; `Mark.busy`, `Mark.due`). One
    operation that is the last of an acquire pattern and the first of a release pattern
    passes on what it acquired: an `atom.acq_rel`, and a `fence.acq_rel`. A release
    fence begins a pattern with every later strong write of its thread, and a release
    operation with every later strong write to the same bytes (`Mark.released`,
    `Mark.anchor`); each of several is kept, with its scope.
  - *Not built: a write that is observed without a pattern.* "An operation X precedes an
    operation Y in causality order if [...] for some operation Z, X precedes Z in
    observation order, and Z precedes Y in proxy-preserved base causality order" (8.9.5):
    a strong write that a morally strong read of another thread reads is before what
    that thread does afterwards *to the same address through the generic proxy*. It was
    built and taken out again after a review: carried along as "the thread is after" it
    ordered operations at other addresses that overlap, and it let an atomic operation
    that only observed a write pass it on as a release. It needs a condition at the far
    end of the path, which the marks do not have. Fewer edges: a release store is not
    ordered with a weak store of the thread that acquired from it.
  - *The scope `.cluster`* is exact: an operation and a fence say which cluster their
    thread is in (`Op.cluster`). *A proxy fence with `.shared::cluster`* covers the
    shared memory of every CTA of the cluster (`Fence.asyncCluster`). *A vector access*
    is an operation for each element (8.2.4, `Trace.pieces`).
  - *Left out, each of them fewer edges:* the observation order through an atomic
    operation of a third thread; the patterns of asynchronous operations.
  - *To come with `red`, and then needed:* "atomic reductions conceptually perform a
    strong read", which "does not form an acquire pattern" (8.11.1). A reduction that is
    two accesses marked atomic, as `atom` is, would be taken for one that does: the
    access has to say that it is a reduction.
  - *Not built, and why:* the promise of `.uni`, "all active threads in a warp that are
    currently executing this instruction have identical values for the guard predicate
    and branch target". Which threads execute an instruction together is not in the
    model (as for `activemask`), so a condition on the trace would have to say it of
    threads that could: comparing the threads that came the same way misses threads
    that came apart and together again, and comparing all that ever execute the
    instruction rejects a loop. The forms under a guard stay `unsupported`, and the core
    is locked without them (decided 2026-12-03): what a compiler writes, `bra.uni`
    without a guard and a direct `call.uni`, is defined. Tried in `Tests/Instructions/Fence.lean` on traces written by hand, one for
  each rule, and in `Tests/Instructions/Mbarrier.lean` on a kernel of two threads that
  read a buffer which is filled twice (`read and refill` of `mbarrier.py`, with the
  result of an RTX 5090): synchronized with the fence, under three rules for who is next
  and two oracles, and not without it, with a fence for global memory, or with the
  fence of thread 0 before the barrier.
- *Not built:* a proof of one of the properties for every schedule of a kernel (the
  exchange kernel is the first to do it for); the proxies but for the above; what is
  listed as left out above.

Before (2026-11-25 to 2026-11-28): decided that events keep their qualifiers.
Decided on 2026-11-25 that memory events are not produced apart: they are read off the
record of a run (8.4). The record of an instruction lists every `load` and `store` with
its access descriptor, address and value, and where the bytes are is a pure function of
those (`Interp.locate`). The module itself comes with `Run`, when several threads make
the order of events matter.

Every memory access appends an event carrying thread, kind (read, write, read-modify-write),
space, address, size, bytes, and the qualifiers the instruction was written with: semantics
(weak, relaxed, acquire, release, acq_rel, volatile, mmio), scope and proxy. The sequential
semantics ignores the qualifiers; they are kept for the `Synchronized` predicate and for a
possible later formalization of the spec's memory model (chapter 8). There is one event per
scalar memory operation; the events of a vector or packed access are marked as mutually
unordered (8.2.4). Synchronization (barrier completion and the like) is recorded as events too.

Decided on 2026-11-28 how a vector access is performed: as one access to all its bytes,
whose descriptor says how large an element is (`Access.elem`, `Sem.loadVec`). The events
of the elements are read off that; the program of the instruction performs them in no
order, so none has to be chosen. One consequence (found in a review, 2026-11-28): the
bytes of one access lie in one region, so a vector load whose elements lie in two
variables next to each other faults, where a scalar load of each element ends. The model
is stricter than 8.2.4 there. The alternative is a load that checks the alignment of the
whole vector and then reads each element from its own region; it needs a second kind of
load in the kernel's handler, and serves only programs that rely on where variables are
relative to each other, which the spec does not fix. Decided on 2026-11-28 to keep the
one access in one region, for loads and for stores. Also open: the theorem
that a vector load which ends gives what the scalar loads of its elements give.

## 8. Layer 3: kernel

### 8.1 `Prog`: effect programs

Status: built (2026-11-24).

```lean
/-- A program over an effect type `E`: a result, or one effect and a continuation. -/
inductive Prog (E : Type → Type) (α : Type) : Type 1 where
  | pure (a : α) : Prog E α
  | step {ι : Type} (e : E ι) (k : ι → Prog E α) : Prog E α

/-- Answer every effect in a monad `M`. -/
def Prog.run {M : Type → Type v} [Monad M] (h : {ι : Type} → E ι → M ι) : Prog E α → M α

/-- Run from a state with the handler `run` takes, and record the effects performed,
each with its answer. -/
def Prog.log (h : {ι : Type} → E ι → StateT σ (Except ε) ι) :
    Prog E α → σ → List (Performed E) × Except ε (α × σ)
```

The answer type depends on the effect, and `Prog E` is a lawful monad, so instruction
definitions are written in `do` notation. The laws say that both readings follow the
structure of a program: running or recording `p >>= f` is doing so for `p` and then for
`f` (`Prog.run_bind`, `Prog.log_bind`).

- **There is no separate relational reading.** The first plan had `Prog.Rel`, a handler
  given as a relation, and a theorem to tie it to the executable one. Only `choose` and the
  schedule are not determined, so execution is a function of the machine and an oracle,
  and "the program may do this" is defined as "for some oracle" (8.4). The two readings
  cannot disagree.
- **`log` is `run` with a record** (2026-11-25, after a review). It takes the same handler
  and its result is that of `run` (`Prog.log_run`); in addition it lists the effects
  performed, in order, each with the answer it got. An effect the handler fails on is
  recorded without an answer and is the last. The first version answered every effect by
  a fixed rule without a state, so two reads of one register got the same answer whatever
  was written between them, and an effect behind such a difference was never recorded.
  A record is that of one run; a claim about all runs is a test over chosen states, or a
  proof.
- **Conditions on answers are stated on the record.** A handler cannot test a proposition,
  so what the oracle must respect is a predicate on the entries of a record (8.2, 8.4).

Two things the first experiment showed:

- **Programs are data, but not syntax.** A continuation is a Lean function, so a program
  cannot be analysed without running it. What works is an instrumented interpreter: run the
  program with chosen answers and record the effects it performs. Checks such as "writes only
  its destination register" are therefore tests over sampled inputs, or proofs, not a
  syntactic scan.
- **Proofs need their own tooling.** A direct proof about a four-effect program through the
  relational reading took one case split per effect. A proof calculus is needed (section 9.2).

### 8.2 `Effect`: the effect list

Status: decided that the list is closed and lists kinds of interaction with the machine, not
instructions. Built (2026-11-24) for registers, special registers, addresses, the oracle and
failure; the rest of the list is provisional and comes with the instructions that need it.

Principle: an operation is a primitive effect only if it touches something the kernel owns
(machine state, the oracle, the outcome). Everything else is ordinary Lean code or a helper
program built from the primitives.

| Effect | Answer | Notes | Built |
|---|---|---|---|
| `ctx` | the context record | plain constants only: config, windows, function addresses, and the call tables that can be named (the functions of each array declared with function names) | yes |
| `readReg r` | `BitVec r.type.width` | undefined if a component was never written; predicates are width-1 registers | yes |
| `writeReg r v` | nothing | | yes |
| `readComp r i`, `writeComp r i v` | a component of a register | `i` is below the number of components, by its type | yes |
| `activemask` | `BitVec 32` | the threads of the warp that are active with the thread, as the oracle says, with the bit of the thread and no bit of a thread that has exited or is not there; no run with another answer | yes |
| `sreg r` | `BitVec r.type.width` | the kernel computes it, looks it up or asks the oracle | yes |
| `exactOf r i`, `keepExact r i c` | the exact values a register component holds besides its bits, one for each element of a packed type, or none | for multiply-add fusion (8.6); every write of the component drops them | yes |
| `carry k`, `setCarry k c` | the carry flag of the thread, as an instruction of the kind `k` (addition or subtraction); a flag of the other kind cannot be read (`unsupported`, D15) | reading it has no meaning in the model while it has no value (reported as undefined; the spec only withholds the value): before one of the instructions of 9.7.2 wrote it, and after a call began or returned | yes |
| `initiate dst n` | the number of the copy | the thread initiates an asynchronous copy to `n` bytes at `dst` of the shared memory of its CTA (`Thread.copies`); undefined if a copy of the thread that is in no group yet writes one of those bytes |
| `commit` | nothing | the copies of the thread that are in no group become a group |
| `await n` | the copies seen complete | all but the `n` most recent groups of the thread are seen complete, and their copies are remembered as complete (`Copies.past`) |
| `mbar space addr op` | what the operation answers: the state of an arrival, yes or no of a wait, nothing | an operation on the `mbarrier` object at an address (`MbarOp`: `init`, `inval`, `expect`, `complete`, `arrive`, `test`); what it does to the object is the kernel's (`Memory/Mbarrier.lean`, `Interp.mbar`). Undefined if the address is not in the shared memory of the CTA, and for every operation but `init` where no object is. An arrival asks the oracle for the bits of its state, an invalidation for the bytes it leaves | yes (2026-12-02) |
| `issue` | a number | the thread starts an operation in flight that is in no async-group: its number among the operations of the thread | yes (2026-12-02) |
| `arriveAsync space addr noinc` | what the object is told (`Mbar.Seen`) | the system will arrive at the `mbarrier` object at the address when the copies the thread has initiated so far are complete (`cp.async.mbarrier.arrive`): a pending signal of the object. Without `noinc` the pending count is incremented first; undefined beyond its limit, and where no object is | yes |
| `track space addr op bytes` | what the object is told (`Mbar.Seen`) | the `mbarrier` object at an address tracks operation `op` of the thread from now on: a complete-tx of `bytes` is pending (`Mbar.Signal`), and the kernel delivers it before a later operation on the object, when the oracle says so | yes (2026-12-02) |
| `pendingOf state` | a count | the pending count a state has that an arrival with `.noComplete` returned; undefined for other bits | yes (2026-12-02) |
| `bring a count aligned b` | nothing | the thread arrives at barrier `a` to wait, as `arrive` has it, and brings a predicate to be reduced (`Brought`: the reduction, the predicate, the register for the result); the kernel writes the result when the barrier completes | yes (2026-12-03) |
| `forget acc addr n` | nothing | the `n` bytes at the address lose their value, in global memory or the shared memory of the CTA of the thread: what an operation leaves "indeterminate" (a bulk copy with `.ignore_oob`). A load of one asks the oracle, each time, until it is written (the addresses go to `Mem.vague`, as for `discard`). Undefined if they are not bytes of one writable region or are bytes of an `mbarrier` object; `unsupported` for another memory; nothing for no bytes. No instruction uses it yet | yes |
| `discard acc addr n` | nothing | the `n` bytes of global memory at the address lose their value: a load of one asks the oracle, each time, until it is written. Undefined outside global memory, and where the bytes are not bytes of one region that can be written | yes (2026-12-03) |
| `stackptr` | an address | the stack pointer of the current call; at the first use of the stack in a call the oracle says where its top is | yes (2026-12-03) |
| `alloca n align` | an address | `n` bytes on the stack of the current call, where the oracle says, holding what it says; freed by the return of the call or by `restore` | yes (2026-12-03) |
| `restore p` | nothing | the stack pointer of the current call becomes `p`, a value it had; what was allocated since is freed. Undefined for another value | yes (2026-12-03) |
| `fence f` | nothing | the thread executes a fence (`Fence`: a memory fence with its semantics and scope, a proxy fence for aliases, or one between the generic and the asynchronous proxy, for a state space or for all). Nothing of the machine changes; it is in the record of the run, for the order of the trace | yes (2026-12-03) |
| `cluster wait aligned sync` | nothing | the thread has come to a `barrier.cluster` instruction, the arrival or the wait (`Thread.cluster`); undefined for a second arrival before the barrier of the cluster has completed, and for threads of a warp at different such instructions, one of them aligned; `sync` is for the record of a run | yes |
| `arrive a count aligned waits` | nothing | the thread has arrived at barrier `a` of its CTA (`Thread.arrivals`); undefined for a barrier that is not one of the sixteen, a count that is not a multiple of the warp size, and threads of a warp at different aligned instructions; without a meaning for a count of 0, a second arrival before the barrier completes, and two counts at one barrier | yes |
| `choices` | a list of numbers | what the launch lists for the position of the instruction (`Launch.choices`), nothing if it lists nothing: the choices the assembler may make there. `Sem.choice` is the one made this time: the one listed, 0 if none is, or the one the oracle names among several | yes |
| `accuracy name` | a rational bound, or none | what the launch lists about the device under the name (`Launch.accuracy`), nothing if it lists none; for a result the spec leaves open (8.6). Asks nothing of the oracle | yes |
| `addrOf v` | state space and offset | undefined for a variable without storage | yes |
| `choose c ok` | a value of the coded type `c` | the oracle's answer must satisfy `ok`: a condition on the run, not a test in the handler (`Eff.admits`) | yes |
| `fail f` | empty type | undefined, unsupported, or aborted (the program stopped the launch, `trap`); the program cannot continue | yes |
| `load acc addr n` | `BitVec (8·n)` | `acc` is the access descriptor: the state space the instruction names, or none for a generic address, the variable the access must stay inside, for a vector the size of an element, for the two accesses of an atomic operation its `.sem` and `.scope` (`Access.atomic`), the synchronization a load or a store names (`Access.sync`), the proxy (`Access.proxy`), and whether the instruction says `.shared::cluster` (`Access.cluster`); the kernel looks at the first two and the last. The memory is the thread's own, or the shared memory of another CTA of its cluster for a generic or `.shared::cluster` address in that CTA's slice (`Interp.home`). Undefined if the access faults. Bytes that have no value (`discard`) are what the oracle says, each time. The address must be a multiple of `n`, which for a vector is the size of the whole vector | yes |
| `store acc addr n v` | nothing | undefined if the access faults. The bytes have a value afterwards | yes |

- **The arrival the system performs** (`cp.async.mbarrier.arrive`, 2026-12-03): "causes
  an arrive-on operation to be triggered by the system on the `mbarrier` object upon the
  completion of all prior `cp.async` operations initiated by the executing thread". It
  is the second kind of pending signal of an object (`Mbar.Signal` with `arrive`), beside
  the complete-tx of a bulk copy: the instruction attaches it (the effect
  `arriveAsync`), after adding one to the pending count unless it says `.noinc`, and the
  oracle says when it is delivered, before a later operation on the object, as for the
  other kind. Delivered, it is an arrive-on with the count 1. In the trace the delivery
  is a `deliver` event for each copy it was for, so each of those copies is before what
  a thread does after a wait with acquire semantics that is answered yes for the phase
  the arrival landed in ("all `cp.async` operations requested prior, in program order,
  to `cp.async.mbarrier.arrive` during the completed phase [...] are performed and made
  visible to the executing thread"). The delivery adds edges from those copies alone
  ("ordered with respect to the memory operations performed by all prior `cp.async`
  operations initiated by the same thread, but not to those of any other instruction",
  8.9.1.1); what else is before the waiter is by other synchronization. The copies are all the thread has initiated so far, also those
  of a group that a group wait of its own (`cp.async.wait_group`, `cp.async.wait_all`)
  has seen complete (`Copies.all`, `Copies.past`): another thread that waits at the
  object is after them too. On an RTX 5090
  (`mbarrier.py`): the phase completes with the thread's arrival and the system's, with
  `.noinc` when the object was initialized for both, with the system's alone, and
  without any copy.

- **`activemask` is an answer of the oracle, held to what the model knows** (2026-12-03;
  decision 4 of the coverage pass). Which threads of a warp execute an instruction
  together is not in the model: a thread takes its steps alone, and a schedule orders
  them. A thread that is active with this one on the device may be before the
  instruction or past it in a schedule of the model, so the place of another thread says
  nothing about its bit. The effect `activemask` asks the oracle for the mask, and the
  kernel accepts it if it has the bit of the executing thread and no bit of a lane whose
  thread has exited or is not there (`Interp.activeOk`); with another answer there is no
  run under that oracle, as for an allocation that does not fit. It is an effect because
  an instruction cannot see which threads have exited. The check excludes no mask of
  the device, in this sense: in a schedule that takes the steps of the threads which
  execute the instruction together before any of them exits, as the device does, every
  thread of the mask is running when one of them asks. (That the runs of a device are
  runs of the model at all rests on everything else, 9.1; this says only that the check
  does not take one away.) A statement about a kernel that uses the mask is about
  `Run.Behaves` or `Run.Completes`, and so about every mask of this kind: an oracle
  whose answer does not fit gives no behaviour, also at the last step of a schedule,
  and that a launch can end needs an oracle that is shown to exist. This is weaker than
  the device in two ways: a warp that comes to the instruction together gets the full
  mask there, and under a guard the mask of the threads whose guard holds; and the
  threads that execute it together get the same mask on the device, where the oracle
  answers each of them by itself. *Rejected: computing the mask from where the threads are*, which
  is the device's lockstep and not a fact of an interleaving.

- **Five small additions from the coverage pass** (2026-12-03; `docs/coverage.md`, section
  3). Each is a field or a case, with a first instruction that uses it.
  - *A launch that a program stops* is a third kind of failure, `aborted` (`trap`): not a
    control result as planned in 8.5, because nothing of the thread is left to apply one
    to, and every statement "the launch does not fail" then covers it. On the device the
    host is told that the launch failed and cannot read what it wrote; the model keeps no
    state either.
  - *What an access says of itself* has two more fields, the synchronization a load or a
    store names (`Access.sync`) and the proxy (`Access.proxy`). The kernel looks at
    neither; the trace does (7.3).
  - *What a thread brings to a barrier* (`bring`, `Arrival.brings`): the predicate of
    `bar.red`, its reduction and the register the result goes to. The kernel writes the
    result when the barrier completes (`Step.reduce`, before `Step.release`), over the
    threads it completes for. Arrivals of different kinds at one barrier are undefined
    behaviour: the spec calls a reduction beside `bar.sync` or `bar.arrive`
    "unpredictable", and the device reports an illegal instruction, also for two
    different reductions. What was proved of barriers is as it was, for arrivals that
    bring nothing (`Step.reduce_of_none`).
  - *A thread at `bar.arrive` waits for its own warp* (`Step.meets?`, `Step.passes?`;
    after a review). The first version let it go on at once, which the spec does not
    say: every barrier instruction "causes executing thread to wait for all non-exited
    threads from its warp". So the thread is parked until its warp has arrived; its step
    then moves it on, or, where the barrier is complete then, completes it. A complete
    barrier completes with the step of any thread that is parked at it, one that waits
    for the other warps or one that does not, and whether the barrier is complete for
    that thread or for warps that arrived before its own. This is what resets a barrier
    at which every warp only signals its arrival, and what keeps a barrier from being
    left complete with every thread it is complete for gone on: a thread that completes
    the barrier for others stays at it while it is complete again, so a thread goes on,
    with its arrival kept, only from a barrier that is not complete (proved as an
    invariant of the machine, `Step.Sound` in `Logic/Complete.lean`; two versions of the
    argument before this one were refuted in review, the second with a warp of one
    thread). *Rejected: completing a barrier as soon as its count is met, in the
    step of the arrival* (proposed in the review): an effect of a thread changes that
    thread and no other, which the lemmas of the handler rest on. On an RTX 5090 the
    lanes at `barrier.arrive` wait for a lane that comes late, and a warp comes to
    `barrier.arrive 0, 32` twice, also beside a warp that waits.
  - *Bytes without a value* are a list of addresses in a memory (`Mem.vague`), which
    `discard` adds to and a store takes from. `Mem.load` of such bytes is a fault of its
    own kind that the kernel answers by asking the oracle, each time
    (`Mem.loadWith`). So a fact "this load gives v" still says everything a proof needs,
    and the laws of the memory hold as before; the bytes of a read-only region always have
    a value. Bytes can be without a value in global memory and in the shared memory of a
    CTA (the effect `forget`, 2026-12-03: what `cp.async.bulk` with `.ignore_oob` leaves
    of its destination, "indeterminate"; `discard` is the same for global memory, with an
    address elsewhere undefined). Not in local memory: its regions come and go with
    calls, and a region that comes where one was would find the bytes of the old one
    without a value, since freeing a region does not look at the list. The spec's
    "indeterminate" is taken as its "unstable indeterminate": the behaviours with a value
    that may differ from load to load include those with one that does not, each under
    an oracle that gives the same bytes again (so a statement about every oracle that is
    admitted covers them). An `mbarrier` object can be initialized on such bytes: the
    initialization asks that the bytes are there, not what they hold (after a review). *Rejected: a flag in the machine beside the memories*, which every proof
    that loads would have had to carry.
  - *The stack of a call* (`Frame.stack`): where its top is the oracle says when the call
    first uses it, and each `alloca` is where the oracle says, below the stack pointer, at
    a multiple of its alignment, where nothing is allocated; the bytes hold what the
    oracle says. A return frees them with the frame variables, and `stackrestore` frees
    what was allocated since the pointer it is given was the stack pointer; any other
    value is undefined behaviour. An allocation that has no room has no answer that
    fits, as a call that has none (9.1, point 6).

- **The CTAs of a cluster: the shared memory of another CTA, and the barrier of the
  cluster** (2026-12-03; the minimal part of clusters, built before the lock because both
  touch what the kernel does for every load and store, and what a thread is). The launch
  had clusters already: the dimensions, the rank of a CTA, the slices of the shared
  window, and whether a CTA is there for its peers (7.1, 7.2).
  - *Whose memory an access is to* (`Interp.home`). The handler of `load` and `store`
    finds the memory of the access for the thread, as before, with one exception: an
    address in the shared memory of another CTA of the cluster, for an access without a
    state space (a generic address) or one that says `.shared::cluster`
    (`Access.cluster`). Then the memory is that of the CTA whose slice the address is in,
    if that CTA has started and has not exited (2.2.2); if it has not, or no CTA of the
    cluster owns the slice, the access is undefined. An access that names `.shared` is to
    the thread's own CTA, and so is one whose address is formed from the name of a
    variable, with `.shared::cluster` too. On an RTX 5090 a load of the other CTA's
    variable works with `.shared::cluster` and with a generic address, from a register;
    with `.shared`, or from `[s+16777216]`, the launch fails (`cluster.py`). What the
    lemmas of memory say they say for an access to the thread's own memory
    (`home acc addr id s = id`), which holds for every access that names a state space
    other than through `.shared::cluster` (`home_of_space`) and for every access that is
    not to shared memory (`home_of_not_shared`); a step can now also replace the shared
    memory of another CTA (`Touched`). *Rejected: a state space of its own for the
    cluster* (it is a way of naming shared memory, and `StateSpace` is a type of the
    syntax); *turning the address into a generic one in the instruction* (the instruction
    does not know the windows, and the trace would lose that the access named shared
    memory).
  - *The barrier of a cluster has no record* (`Thread.cluster`, `Machine.clusterDone`).
    A thread counts its arrivals. The barrier has completed `k` times once every thread
    of the cluster that has not exited has arrived `k` times; threads only arrive or
    exit, so that stays true and no step has to perform a completion. An arrival by a
    thread that has arrived more often than the barrier has completed is undefined
    ("each thread must arrive at the barrier only once before the barrier completes"),
    and a wait is for the completion that goes with the latest arrival of its thread; a
    wait with no arrival since the last has no meaning here. *Rejected: a record of the
    barrier with the cluster*, which the machine has no place for and which a step of
    one thread would have had to complete for the others.
  - *A thread stands at the instruction* (`ClusterBar.stop`, `Step.clusterGoes`): both
    instructions "cause the executing thread to wait for all non-exited threads from its
    warp". The thread is parked, as at a barrier of the CTA, until every thread of its
    warp that has not exited has come to the instruction too, and at a wait until the
    barrier has completed for its arrival; its step then moves it on alone. The step of a
    parked thread (`Step.resume`) looks at the barriers of the CTA first, as before, and
    at this only for a thread that waits at none, so what was proved of `bar.sync` is as
    it was (`resume_ok` has a fourth outcome).
  - *Aligned*: threads of a warp that come to different `barrier.cluster` instructions
    for the same meeting (the arrival with the same number, or the wait for it), one of
    them aligned, are undefined when the second comes to its instruction; and a thread
    that stands at an aligned one which a thread of its warp exited without coming to
    can step, and its step is undefined. The device ends such a kernel; the model is
    stricter, as for the barriers of a CTA. (The first version compared a thread with
    any thread of its warp that stood at another instruction, and so called a thread
    undefined that went on to the wait while another still stood at the arrival; found
    in review.)
  - *The trace*: that a thread comes to either instruction and that it goes on are
    events (`clusterCome`, `clusterGo`), with the number of the cluster and of the
    meeting. An arrival with release semantics is before every going on from a wait for
    the completion it belongs to (8.9.4); an arrival with `.relaxed` carries nothing.
    `Uniform` asks that the threads of a warp took the same way to an aligned
    instruction, each time one of them goes on from it (after the review: a step does
    not tell two rounds of a loop apart).
  - Not done: the scope `.cluster` of a strong operation, which the trace takes as
    `.cta` (the narrower one); `mapa`, `cvta` and `mov` of the address of a variable, so
    a kernel of the model has the address of the other CTA's variable as a number;
    `.shared::cluster` on vector accesses, `atom`, `cp.async.bulk` and `mbarrier`; a
    proxy fence with `.shared::cluster`, which covers the thread's own CTA only; laws
    for the steps.

- **An `mbarrier` object is state of the CTA, beside its shared memory** (2026-12-02;
  `Cta.mbars`, `Memory/Mbarrier.lean`). The spec calls the object opaque and does not
  give its layout, and "performing any non-`mbarrier` or `mbarrier.init` operations on an
  initialized `mbarrier` object results in undefined behavior". So the object is a
  record found by its address, and its eight bytes are no memory while it lives: an
  ordinary access to one of them has no meaning (`Machine.mbarFree`, in
  `Interp.within`). An invalidation makes them memory again, with bytes the oracle
  gives.
  - *The kernel owns the transitions.* An instruction names an operation of the spec
    and its arguments; the counts, the completion of a phase, and the rule that a wait
    answers yes before an arrival in the next phase are in one place and locked with
    the core.
  - *The state an arrival returns is asked of the oracle.* Its contents are
    "implementation specific", so a program that looks at the bits gets no answer the
    model made up. The object remembers which bits it gave for which phase and pending
    count. Two things are asked of the bits, because the device needs them to do what
    the spec says: the states of two phases of an object next to each other differ (a
    wait tells them apart), and the states of arrivals with `.noComplete` that have the
    same bits have the same pending count, at whatever object of the launch, also one
    that was invalidated since (`mbarrier.pending_count` has the count from such a state
    alone). Bits that fail this are no answer of the oracle: there is no run. Nothing is
    asked of the count of another arrival: a device may give a tag of the phase and no
    more (both points were narrower before a review). The states of an RTX 5090 pass, and
    repeat two phases apart (`scripts/probes/mbarrier.py`, `three phases`). With bits
    that repeat, a state of an older phase is taken for the one that has those bits; a
    statement for every oracle is not about a program that depends on that.
  - *No thread waits at an `mbarrier`.* `test_wait` answers, and `try_wait` "may be
    suspended" and then answers too; when is no matter of the model. So nothing of
    `Step` or `Run` changed, and a kernel that asks in a loop has runs of any length.
  - *What a proof keeps.* A step that performs no operation on an object leaves the
    objects of every CTA as they were (`Step.Kept.mbars`), and an access to shared
    memory asks that its bytes are of no object (`Machine.mbarFree`; true in a CTA
    without objects, `Machine.mbarFree_of_empty`).
  - *An initialization and an invalidation are stores to the eight bytes in the trace*
    (after a review): the bytes become an object, or memory again, so an asynchronous
    copy to them that was not seen complete is not ordered with it.
  - *Operations in flight* (2026-12-02, second step; `Mbar.Signal`, `Interp.deliver`). A
    copy the object tracks (`cp.async.bulk` with `.mbarrier::complete_tx::bytes`) leaves a
    signal with the object. Before every operation on the object, and before the object
    begins to track another operation, the kernel asks the oracle which of the pending
    signals have been delivered: 0 for no more, `i + 1` for the one at place `i`, until
    it says 0 or none is left. Each delivery is the complete-tx of the spec, and can
    complete the phase. So a wait for a phase in which the bytes of a copy were expected
    answers no while the copy is in flight, as on the device, and yes at the wait the
    oracle picks. (A phase the bytes were not expected in can complete before the copy
    does: its count of transactions is 0 without them.)
    - *The theorem* (`Mbar.anytime_eq`): whatever happens to an object, deliveries of the
      system and operations in any order, is the operations with the deliveries directly
      before each, as the kernel has them, followed by the deliveries after the last
      operation. The operations get the same answers. It is about the object alone and
      needs nothing of `Run`. What the kernel's form leaves out is the deliveries after
      the last operation: none is seen, and one can have no meaning (a count out of
      range) without the model finding it. A statement about a kernel that tracks
      operations should end with no signal pending (`Mbars.quiet`).
    - *The handler and the theorem* (`Interp.deliver_landAll`): what the kernel delivers
      before an operation is `Mbar.landAll` of some places, so each operation of the
      handler on an object is one of `Mbar.atOps`. Not proved: a statement for the whole
      machine against a semantics in which a delivery is a step of its own. The theorem
      is about one object, and that is all that is claimed.
    - *An object with a signal pending cannot be invalidated.*
    - *The answer of an operation says which object it was on, the phase it found, and
      what was delivered before it* (`Mbar.Seen`), so the trace has the phase at the
      effect and not at the start of the instruction.
  - *Restriction of the model:* a wait by parity in phase 0 for the phase before names
    no phase.
  - *Checked:* 141 probes of the forms against `ptxas`, and the features on the grid of
    versions and targets (5.1); eleven kernels on an RTX 5090, the same in the model with
    the states the device returned.

- **An instruction asks; it does not compute what the kernel knows** (decided 2026-11-24).
  The first plan had one context record with the launch data, and special registers and
  addresses as plain functions of it. Layer 2 changed the picture: some special registers
  are answered by the oracle, and a variable may have no storage, which makes naming it
  undefined. So both are effects, the rules are stated once in the handler, and an
  instruction cannot get them wrong. The context keeps only plain constants.
- **Failure is of two kinds** (`Failure`): `undefined`, with a reason (`UBReason`: a
  register read before it was written, a variable without storage, a precondition an
  instruction states), and `unsupported`. A program that fails has no continuation.
  These two are all an instruction can raise; that the oracle has no answer is the
  kernel's to say (8.4).
- **Operand access is part of the core** (`Sem.read`, `Sem.write`; decided 2026-11-24).
  Reading a source operand of an instruction of type `t` and writing a destination apply
  the rules that relate `t` to the declared type of a register: the ordinary rule, or the
  relaxed one of `ld`, `st` and `cvt` (`Fit`). Every instruction uses these two programs,
  so the rules are applied in one place and locked with the core. An operand that does
  not fit stops the program as `unsupported`: the decoder should not have let it through.
  A variable, a label and a function mean different things in different instructions and
  are not read by these helpers.
- **`mov` has a rule of its own for special registers** (`Fit.legacy`; 2026-11-25, after
  a review). For old code the spec lets a `mov` read a component of `%tid`, `%ntid`,
  `%ctaid` and `%nctaid` with a 16-bit type, and `%gridid` with a 16-bit or 32-bit type,
  and get the low bits (10.1 to 10.4, 10.10; `SpecialReg.legacy`). `ptxas` accepts exactly
  these, and the GPU gives the low bits (`scripts/probes/operands.sh`, `operands.ptx`).
  The ordinary rule does not have them, so no other instruction gets them; `cvt` reads
  them by the relaxed rule, like any wider register.
- **Which instructions take a special register is for their decoders.** `ptxas` takes one
  only as the source of `mov` and `cvt` (`operands.sh`); the spec does not say so. The
  helpers read one wherever they are asked to.
- **A special register is not read with a floating-point type** (`Fit.acceptsSreg`;
  2026-11-25, after a review). `%envreg0` is a `.b32` register and so compatible with
  `.f32` by 5.2.1, but `ptxas` rejects `mov.f32 f, %envreg0` while it takes
  `mov.b32 f, %envreg0` and, for an ordinary `.b32` register, `mov.f32 f, r`.
- **A component selector needs a vector** (`VarType.selects`), in the helpers as in
  linking (6.2). The component effects take an index below the number of components, so
  an instruction cannot ask for a component a register does not have.
- **Memory is asked for, like registers** (built 2026-11-25). An instruction gives the
  kernel an address, a size and how it accesses (`Access`). The kernel finds the memory
  that holds the bytes for the thread: a generic address is resolved through the
  windows, an address in a named state space is an offset in that space, and the memory
  is the thread's own local memory, the shared memory of its CTA, or global, constant or
  parameter memory (`Interp.locate`, `Machine.mem?`). So an instruction cannot resolve
  an address wrongly. For a variable the instruction passes on what `addrOf` answered,
  which is the memory that really holds the variable: a `.param` variable of a call is in
  local memory.
- **An address in a named state space has a width** (`Windows.spaceBits`; 2026-11-26,
  after a review). The spec says an address is "truncated if the register width exceeds
  the state space address width for the target architecture" (6.4.1) and does not give
  the width. The first version used the 64 bits of the register for every state space,
  so a `.shared` address plus `2^32` was unmapped in the model, while the RTX 5090 reads
  the same word. The width is now part of the windows, 32 bits by default, and an
  address in a named space other than global memory is cut to it; no window is larger
  than a state space has addresses. Measured on the device for `.shared`, `.local` and
  `.const` (`scripts/probes/space-width.ptx`). A global address and a generic address
  use the full address size.
- **A fault is undefined behaviour, with the fault as the reason** (`UBReason.fault`):
  bytes that are not allocated, a store to read-only memory (constant memory and the
  kernel parameters), or an address that is not a multiple of the access size (6.4.1).
  The shared memory of another CTA is not allocated for the thread, so reaching into it
  without `.shared::cluster` is a fault. Memory that was never written is not a fault:
  it holds unknown but fixed bytes (7.2).
- **A component of a vector register is not a safe destination in two cases**
  (2026-11-25, found by `lake exe instrfuzz`; `scripts/probes/component-writes.ptx`;
  `docs/deviations.md`, D1 and D2):
  - *Under a guard that is false.* The spec says the instruction is not executed. With
    CUDA 13.2 on an RTX 5090 a guarded `mov` or `add` to `v.y`, `v.z` or `v.w` leaves the
    value of `v.x` in that component. A scalar destination and `v.x` are left alone, and
    with the guard true the write is done as written.
  - *`add.sat.s32`.* The spec says the sum is limited to the range of the type. With a
    component as destination the device lets it wrap.

  Spec and device disagree, and following either would make the model wrong about the
  other. So the core defines neither form: `Sem.guardSafe` says which destinations an
  instruction under a guard can have, and a decoder rejects the rest as `unsupported`.
  Whether other instructions have the second problem is open; a decoder of an
  instruction that writes a component should be compared with the device first.
- **An integer constant has a value of type `.b128`**: its 64 bits in the low half and zero
  above (6.1).

- **Control flow is the program's result, not an effect**: `next`, `jump`, `call`, `ret`,
  `exit`, or "go to phase k". There is exactly one control decision per instruction.
  Built: `next`, `jump`, `phase`, `call`, `ret`, `exit`. `trap` was planned as one more
  and is a failure of a kind of its own instead (`Failure.aborted`, 2026-12-03): the
  launch ends with it, and nothing of the thread is left to apply a control result to.
- **Register widths are in the type**, so a width mismatch is a compile error. Decoding
  therefore needs the register declarations, which is one reason for `Linked`.
- **`choose` asks for a coded type** (boolean, `w` bits, a bounded number; float values to
  come), so the oracle is plain data and can be replayed from a hardware run. A value is
  written as a number (`Code.toNat`, `Code.ofNat?`).
- **No atomic-update primitive.** A load and a store in one instruction are already atomic
  (section 8.5); the access descriptor marks them as one read-modify-write for the trace.
  Built with `atom.add` (2026-12-01, `Instructions/Atom.lean`): its program is a `load`
  and a `store` with the same descriptor, which says that the two are the halves of one
  atomic operation and gives its `.sem` and `.scope` (`Access.atomic`). The kernel does
  not look at the mark. An effect of its own would have been a second way to change
  memory, with its own laws, for nothing the two do not already say.
- Not effects: bit and float computation, address resolution and special registers (pure
  functions of the context), the width rules, lane access.

### 8.3 `InstrDef`: the plug-in interface

Status: built (2026-11-25) for instructions one thread executes. Decided that the core
holds only the interface, and that it is split in two.

- **Static half, layer 1:** `Decoder Form` (section 6.2), with `decode` and `features`.
- **Dynamic half, layer 3:** for the same `Form`, what a form does when executed:

```lean
structure Semantics (Form : Type u) where
  exec : Form → Prog Eff Control

structure InstrSet (Form : Type u) where
  decoder   : Decoder Form
  semantics : Semantics Form
```

The two halves cannot disagree on the decoded form, because both are stated over the one
type `Form`. The core contains no instructions. How the instruction set is organized
internally (one record per opcode, a table, a sum of per-instruction forms) is the business
of `PTXLean.Instructions`; the core sees one decoder and one semantics, passed as
parameters, as is the feature table. The core compiles, and can be locked, with no
instruction defined.

**How the instruction library is organized** (decided 2026-11-25): one file for each
instruction or family of instructions, each with the same parts: a type `Form` of its
decoded instructions, `decode`, `exec`, and the theorem that what the decoder accepts its
program can execute (`Instructions/Common.lean`). The header of the file says which part
of the instruction is defined, where it follows `ptxas`, what is left out because of a
deviation of the device, and how it was checked. `Instructions/Set.lean` puts the files
together: a decoded instruction is a form of one of them, and the decoder goes by the
opcode. A status such as "pilot" is stated in the file, not in its name.

**The first instructions** (2026-11-25): `mov`, integer `add`, `ld`, `st` and `ret`
(`Instructions/Mov.lean`, `Add.lean`, `Ld.lean`, `St.lean`, `Ret.lean`; the address
operand and the qualifiers the two memory instructions share are in `Address.lean`), each
defined in part and marked as a pilot. `fma` followed on 2026-11-26 (`Fma.lean`, with
`Floats.lean` for what the floating-point instructions share), the first instruction
that rounds and the first that asks the oracle for a value:

- **A floating-point instruction is a function and a thin program.** `Fma.value` gives
  the result for the bits of the operands: the exact result on the values the encodings
  stand for, one rounding, then `.ftz` and `.sat`. It has no part in the machine, so a
  statement about the error of an `fma` is a statement about this function. The program
  reads, takes the value and writes.
- **A NaN result is the oracle's choice, in both precisions.** The spec says single
  precision returns "an unspecified NaN" and that payloads are "supported" in double
  precision, without a rule for whose. `writeFloat` asks the oracle for an encoding and
  asks of it only that it is a NaN (`admitted_writeFloat_nan`); a result that is not a
  NaN asks nothing. This promises less than the device does.
- **The harness answers the oracle as the device does, as far as that is known.**
  `lake exe instrfuzz` gives the model the NaN an RTX 5090 returns at run time
  (`deviceNaN`), so the comparison stays bit for bit. In double precision the device has
  a second answer where the assembler evaluates an `fma` itself (section 12), and the
  harness cannot know when that happens. So a random program replaces a
  double-precision NaN result at once by one fixed NaN (`setp.nan` and a guarded
  `mov`): the choice never shows, and every difference between model and device is an
  observation. A first version set aside every program that had asked for a
  double-precision NaN and then differed; a review showed that this also hid a real
  difference elsewhere in such a program (2026-11-26). This is the first use of "the
  oracle replayed from the device", and it shows its limit.
- **An instruction is a feature of its own where the spec gates it.** `fma.f32` needs
  `sm_20` and `fma.f64` `sm_13`; a form names `fma.f32` or `fma.f64` besides its type
  (2026-11-26, after a review), because a module can use the type without the
  instruction being available.
- **`.ftz` flushes a result that is still below the smallest normal number after
  rounding without a lower bound on the exponent**, which is what the device does where
  the spec does not say (section 12). A first version flushed by the exact value; a
  review found a result on which the device differs (2026-11-26).

`call` came before it on 2026-11-26 (`Call.lean`, with
the rules of 7.1 in `Calls.lean`); what it needed in the core is in 8.5. `bra` and `setp` came before it on 2026-11-26
(`Bra.lean`, `Setp.lean`), with no change to the kernel: a branch is the control result
`jump`, a conditional branch is a branch under a guard, and a comparison is computation
on the values the core's floats already give. The one addition to the core is in the
syntax: `!p`, the complement of a predicate, as an operand (6.1), read by the operand
helper for the type `.pred`. `ld` and `st` are defined for plain accesses:
`.weak` or no qualifier, every state space and generic addresses, the fifteen types, and
a variable or a 64-bit register with an offset as address. What they showed about the
interface:

- **A decoder checks operands with the core's own conditions.** `Sem.canRead` and
  `Sem.canWrite` are the conditions of the operand helpers as checks, and they agree with
  the helpers (`Sem.read_ne_unsupported` and the like). So "what the decoder accepts, the
  program can execute" is a theorem about an instruction set and short to prove
  (`typed_of_decode` in each file and in `Set.lean`). This is a check to ask of every instruction set.
- **A decoder is a parser followed by one type check** (`checked Form.typed`;
  2026-11-25, after a review). The parser recognizes which form an instruction is; the
  check accepts it only if its operands can be read and written with its type. So the
  agreement theorem is one line whatever the parser does (`typed_of_bind_checked`), and
  a parser can be as detailed as the instruction needs.
- **`invalid` and `unsupported` are both claims, and are kept apart** (2026-11-25, after a
  review). `invalid` says the instruction is not PTX; `unsupported` says it is, and is
  not defined here. The first decoders mixed them: a rounding modifier made any `add`
  "unsupported", also `add.rn.u32`, which is not PTX, and two type modifiers made it
  "invalid", also `add.f32.f16`, which is. A decoder now recognizes the form first.
  The qualifiers of `ld` and `st` are read the same way (`Quals.of`): first whether the
  combination is PTX at all (`.release` on a load is not, nor a scope without a
  synchronization, nor a cache operator of the other instruction), then whether the
  form is defined. 218 probes compare the three answers with `ptxas`. For an opcode no file defines, the
  set says `unsupported` if it is one of the reserved instruction keywords of the spec
  (`Instructions.opcodes`) and `unknownOpcode` otherwise.
- **A form names the type of its instruction as a feature** (2026-11-25, after a review).
  The core checks the types of declarations against the target. An instruction can use a
  type no declaration has: `mov.f64` between two `.b64` registers. So each file gives
  `features`, at least the type, and the check of a module tests the instruction too.
- **A form keeps what its spelling needs and means** (2026-11-26, after a review). Two
  spellings of one access can differ in two ways the decoded form must not lose:
  - *in what they need.* `.shared::cta` reads what `.shared` reads, but is PTX 7.8;
    `.param::entry` is PTX 8.3. The first forms of `ld` kept only the state space, so no
    feature table could have told them apart. A form now lists what its spelling needs
    (`Quals.needs`) beside the type of the instruction.
  - *in what they promise.* `.param::entry` says the address is that of a kernel
    parameter, "otherwise behavior is undefined" (9.7.10.8). The first form of `ld`
    turned it into `.param` and then read whatever memory held the variable, also the
    frame slot of a `.param` variable of the body. The form keeps the qualifier, and the
    program makes that case undefined.
- **An offset in an address is a signed 32-bit number** (6.4.1). `ptxas` takes a larger
  one; the decoder follows the spec (STRICTER).
- **Three answers of a decoder are needed, not two**: accepted, invalid, and valid PTX that
  this set does not define (`unsupported`). The first instructions use the third for the
  parts they leave out. A decoder cannot tell an opcode PTX does not have from
  one that is not written yet.
- **Where `ptxas` is narrower than the text of the spec, a decoder follows `ptxas`**: no
  bit bucket as destination of `mov` or `add`, no special register as a source of `add`,
  `.sat` only with `.s32`. A form `ptxas` rejects reaches no device.
- **The comparison with the GPU found two forms the device does not execute as the spec
  says** (8.2; `docs/deviations.md`). They are not defined. One of them needs the decoder
  to know that an instruction is guarded (`LInstr.guarded`, 6.2).

**Collective forms** (2026-12-01, with `shfl.sync`, the first). A form that threads of a
warp execute together has, in place of one program, three for each thread that takes part
(`Semantics.collective`, `Collective`): its *terms* (`meets`), which say which lanes it
names and what has to agree for threads to meet; its *offer*, what it brings, read from
its operands; and its *accept*, what it does once the group has met, given what it
brought and what each lane brought. The kernel does the meeting (8.5). All are ordinary
programs of one thread, so
the laws of operands hold for them as they are, and an instruction still cannot read
another thread's registers: it gets what the others offered.
- *Rejected: one program for the group, with effects that name a lane.* It needs a second
  family of effects and of laws, and gives an instruction the registers of other threads.
- So far the group is lanes of a warp, named by a mask. A warpgroup or a CTA as the group
  comes with the first instruction that has one.
- *An aligned form* (2026-12-01, with `mma.sync`, after a review). `Collective.aligned`
  says that the form is one the whole warp executes at one place. Its group is the 32
  lanes of the warp, its mask is not used, and where the threads stand and what their
  guards say is part of the meeting (8.5). It is a field of the form and not of its
  terms, because the kernel has to know it before it reads an operand.

To come with the first instruction that waits: how a form says what it does in each
phase (8.5). A program can return `phase k`, but `exec` gets only the form and no effect
reads the phase of the frame, so a form cannot yet tell its second phase from its first.
Either `exec` takes the phase, or a form gives one program per phase (found in review,
2026-11-25).

### 8.4 `Interp`: outcomes and nondeterminism

Status: built (2026-11-25) for the effects of 8.2 that are built. The mapping below is
decided.

```lean
/-- The state a program runs against. -/
structure Exec where
  machine : Machine
  oracle  : List Nat := []

/-- Why a run stops. -/
inductive Stop where
  | failed (f : Failure)      -- undefined or unsupported: what a program can do
  | noAnswer                  -- the oracle does not fit the run: only the kernel says this

/-- What is declared where an instruction stands. -/
structure Decls where
  config : Config;  regs : List VarType;  vars globals : List StateSpace

/-- What an effect does when thread `id` performs it. -/
def Interp.handle (d : Decls) (id : ThreadId) : Eff ι → StateT Exec (Except Stop) ι

def Interp.run    (d) (id) (p : Prog Eff α) (s : Exec) : Except Stop (α × Exec)
def Interp.record (d) (id) (p : Prog Eff α) (s : Exec) : List (Prog.Performed Eff)

/-- The entry point: at the instruction the thread is at. -/
def Interp.exec (m : LModule Form) (id) (p : Prog Eff α) (s : Exec) : Except Stop (α × Exec)

/-- What a program can do. -/
def Interp.Behaves (d) (id) (p) (s) (out : Except Failure (α × Exec)) : Prop
```

A run ends with a result and a state, or stops:

| Stop | Meaning |
|---|---|
| `failed (undefined why)` | the spec gives the execution no meaning |
| `failed (unsupported what)` | the model has no semantics for this; never a claim about the spec |
| `failed aborted` | the program stopped the launch (`trap`): a behaviour the spec defines |
| `noAnswer` | the oracle does not fit the run: under this oracle there is no run |

| Kind of underspecification | Mechanism |
|---|---|
| Undefined on a violated precondition | `undefined`; kernel theorems prove it unreachable |
| Undefined on non-uniform warp execution | same, raised by the group-step rule |
| Unspecified value | `choose`: the oracle supplies the value |
| Unspecified computation with a bound | `choose` under an admissibility predicate |
| Implementation-defined | a field of an `Impl` record (warp size, layout, byte order, ...) |

- **The oracle** is an explicit input. Given an oracle, execution is a function, so it can
  be run and tested; quantifying over oracles gives the relational reading. "Bit-exact up to
  nondeterminism" means: for every admissible oracle.
- **The oracle is a list of numbers, consumed in order** (built 2026-11-25). Each stands
  for a value of the type asked for (`Code.ofNat?`). If the list is used up, or the next
  number is not a value of that type, the run stops with `noAnswer`. This is a third way
  for a run to end, beside undefined and unsupported: it says something about the oracle
  and nothing about the program, and the behaviours of a program leave such runs out.
  The alternatives were to wrap a number into the type and to read zeros after the end;
  both would let a replayed oracle that does not match the run pass unnoticed.
- **Only the kernel can say `noAnswer`** (2026-11-25, after a review). In the first
  version it was a third case of `Failure`, which an instruction can raise with `fail`.
  An instruction could then make a run disappear from every statement about behaviours.
  Now `Failure` has the two cases an instruction can mean, and `Stop`, the interpreter's
  own type, adds the third (`Interp.run_fail_ne_noAnswer`).
- **References are checked against the declarations** (2026-11-25, after a review). A
  program is a value and can build any reference: a register number the function does
  not have, a declared register under another type, a variable under another state
  space. The first version acted on all of them: a register written as `.u64` could be
  read as `.u32`. Now the handler takes what is declared where the instruction stands
  (`Decls`) and stops as `unsupported` on a register or variable that is not declared
  there with that type or state space. A decoder passes on the references linking made,
  so this is never met by a correct instruction set; it keeps a wrong one from acting on
  the register file. The alternative, an obligation on every instruction body, would be
  one more thing to check per instruction.
- **One entry point, which checks the thread once** (`Interp.exec`; 2026-11-25, after a
  review). It finds the instruction the thread is at and runs the program under its
  declarations. A thread that does not exist, has exited or is not at an instruction
  executes nothing, whatever the program; the first version noticed this only when the
  program touched a register, so a program without effects, or one that only asked the
  oracle, ran for a thread that was not there. `Interp.run` below it takes the
  declarations as given, and its laws stay unconditional.
- **One predicate for what a program can do** (`Interp.Behaves`; 2026-11-25, after a
  review): the oracle respected what was asked, and the run ended with this result and
  state or with this failure. Its outcomes are of type `Except Failure`, so `noAnswer`
  is not among them. `Admitted` alone is not enough: a run that stops for want of an
  answer is admitted, because nothing was answered wrongly
  (`Interp.not_behaves_of_noAnswer`). A program has at most one behaviour from a state,
  and behaviours follow the structure of a program (`behaves_unique`, `behaves_bind`).
- **One handler, for one thread.** It takes what is declared at the instruction
  and the thread that executes, so it does not depend on the instruction set. What it
  does for each effect is in the table of `Interp/Basic.lean`. Three points:
  - A special register is the value the launch and the position give; a register that
    changes while the launch runs (`%clock`, `%warpid`, ...) is the next answer of the
    oracle, one per read; a register the environment sets that the launch record does not
    list is `unsupported`, not undefined: the device has a value, the model does not.
  - A variable without storage and a register that was never written are undefined, with
    the variable or register as the reason.
  - A thread that does not exist or has exited executes nothing (`unsupported`); the
    entry point sees to it, and `Step` never runs one.
- **What no program can do** is proved once, for every effect, and so holds for every
  instruction an instruction set can define (`Prog.run_rel`): the launch record does not
  change, the state of every other thread does not change, and the oracle is only used up
  from the front (`Interp.run_launch`, `run_thread_of_ne`, `run_oracle`). These are the
  first of the kernel's guarantees (open question 6).
- **Admissibility.** `Impl` carries `admissible : ApproxOp → List FVal → FVal → Prop`. The
  core treats it abstractly, because the spec states these bounds against real functions;
  `PTXLean.Reals` defines it from the spec's ulp, relative and absolute error bounds. `mma`
  accumulation uses the same hook: the allowed results are those of some accumulation order
  and rounding within the stated precision (9.7.16.5.14).
- **What the oracle must respect is stated on the record of a run** (2026-11-25, after a
  review). `choose c ok` carries a proposition, which no handler can test, so the handler
  hands over what the oracle says. `Eff.admits e x` says that `x` is an answer the effect
  `e` permits (for `choose`, that `ok x` holds; every other effect is answered by the
  kernel), and a run is admissible if every entry of its record is admitted
  (`Eff.Admitted`). The behaviours of a program are its admissible runs, and every
  statement of the kernel is about those. For a run of the machine this is
  `Interp.Admitted`. It follows the structure of a program (`Interp.admitted_bind`), and
  for a `choose` it says exactly that the answer satisfies what was asked for
  (`Interp.admitted_choose`); the other effects ask nothing of the oracle. Conditions on
  the answers for special registers (`%smid` below `%nsmid`) go into `Trust`.
- In differential tests the oracle is replayed from the hardware run: oracle-supplied values
  are taken from the observed result and checked for admissibility where that is decidable.

### 8.5 `Step`: transitions

Status: atomicity and phases are decided. Built (2026-11-25): the step of one thread,
with guards and control (`Step.thread`). The rest is provisional.

```lean
/-- A program under a guard. -/
def Step.guarded (g : Option (PredRef × Bool)) (p : Prog Eff Control) : Prog Eff Control

/-- Apply the control result of an instruction to the thread that executed it. -/
def Step.control (m : LModule Form) (t : Thread) : Control → Except Stop Thread

/-- One step of thread `id`: it executes the instruction it is at. -/
def Step.thread (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    Except Stop Exec
```

What is built:

- **A step of a thread** finds the instruction the thread is at, records that its CTA has
  started (7.1), runs the program of the instruction under its guard through
  `Interp.exec`, and applies the control result. It gives the state after the whole
  instruction, or stops; if the program stops anywhere, nothing of it is kept.
- **A guard is read like an operand of type `.pred`**, by the kernel, with the operand
  helper. So a guard that was never written is undefined, and a guard register that is
  not declared stops as `unsupported`, by the same rules as for every operand.
- **Control.** `next` and `jump` move in the current function; a jump to a position the
  function does not have stops as `unsupported`. `phase k` keeps the position. `ret` in
  the kernel function ends the thread (9.7.14.6). `exit` ends the thread. A thread that
  ends gives up its calls and its local memory.
- **Calls and returns** (2026-11-26, `Step/Call.lean`). The choices were agreed before
  building:
  - *A call is one transition and a return is one transition, and the kernel does the
    calling convention.* The `call` instruction only hands over its call site: the
    function, what is passed for each parameter, where each return value goes (`Call`,
    data of the linked program). The kernel reads the arguments in the caller, begins
    the frame of the callee and writes them into its parameters; at `ret` it reads the
    return values in the callee, ends its call and writes them where the call wanted
    them, and the caller goes on after its `call`. The frame of the caller remembers
    those destinations meanwhile. Parameters are registers or `.param` variables on
    either side, and a value in one can be passed to the other; a `.param` variable of
    a call is in the local memory of the thread, so passing is a copy inside one thread.
    No phases are needed.
  - *The frame of the callee comes from the oracle.* The spec fixes no stack layout, and
    a program can observe addresses and what memory holds before it is written. So, as
    at a launch, the regions are not computed: the kernel asks the oracle, for each
    frame variable of the callee, for an offset in the local window and the first
    contents. An answer has to fit (`Frame.fits`, apart from what is allocated); with
    another there is no step (`noAnswer`), so it is no behaviour. Applying a control
    result can therefore use up answers, and `Step.control` takes and returns what is
    left of the oracle (`Step.control_oracle`). Unlike at a launch, every frame variable
    gets a region. `Step.frameAnswers` gives answers that fit if there is room; it is for
    running programs, and a statement about a program holds for every answer that fits.
  - *Stack exhaustion is not modelled.* If the local window has no room for a frame, no
    answer fits and the model says nothing. That the device has room for the calls of a
    program is an assumption (9.1).
  - *A call is matched against the function by one predicate*, `Call.fits`: the number
    of arguments and results, compatible types, and for arrays the same type, size and
    alignment, as `ptxas` checks it. The instruction set checks every call of a module
    with it (`Instructions.check`), and the kernel refuses a call that does not fit, so
    its laws need no assumption about the module.
  - *An unwritten return register is undefined behaviour at the return*, because the
    return reads it, and reading a register that was never written is undefined
    everywhere.
  - *A return does not wait* (decided 2026-11-26, after a review). The spec says a
    divergent return "suspends threads until all threads are ready to return to the
    caller" (9.7.14.6). On an RTX 5090 a returning thread does not wait
    (`divergent-ret.ptx`; `docs/deviations.md`, D5), and the sentence fits the
    processors before `sm_70`. In the core a return is one step of one thread, taken
    whenever the thread is chosen. That contains both: an execution in which threads
    wait as the spec says is one in which they are not chosen meanwhile. So a statement
    about every execution of a program holds under the spec's reading and on the device.
    A statement that a program ends, or cannot deadlock, on a processor that suspends
    returning threads is not supported. If `Run` gets readiness conditions for waiting
    instructions (8.6), a waiting return could be added as a restriction of this one.
  - *The kernel takes nothing of a call site on trust* (2026-11-26, after a review).
    `Call.fits` also says that every register and variable the call names is declared by
    the caller as the call site says, as the handler of the effects checks its
    references (`Decls.hasReg`). The first version read and wrote them unchecked.
  - *What matches* (revised 2026-11-26, after a review): for a value, the number of
    components, compatible types, and the alignment, where a register has the alignment
    of its type; for an array the element type, the dimensions and the alignment; and a
    value of less than 32 bits is not passed at all. The first version compared the size
    of an array instead of its dimensions and ignored the alignment of values.
  - *Indirect calls* (2026-11-27). The call site and the call step are as for a direct
    call. The program of the instruction finds the function: it reads the register that
    holds the address and looks it up among the addresses of the functions, which a
    program can ask for (`Ctx.funcs`); then it hands the kernel a call of that function.
    An address that is no function, and with a list or a table a function that is not
    listed, is undefined behaviour. Two things changed in the core for this. *A call
    that does not match the function it reaches is undefined behaviour* and no longer
    "not defined in the model": through a `.callprototype` it can happen in a valid
    module, and the spec calls it undefined; for a direct call the rules on modules
    still exclude it. *A program can ask for the call tables* (`Ctx.tables`): the list
    of targets of a call through a table is the initializer of an array, and neither a
    decoder, which sees one instruction, nor a running program saw a declaration's
    initializer. This is the one part of a declaration a program sees. An alternative
    was a call site that names a register, with the kernel resolving it; it would have
    put the lookup into the core a second time. `ptxas` accepts the three kinds for
    `sm_120`, and on an RTX 5090 each calls the function whose address the register
    holds (`scripts/probes/indirect-call.ptx`).
  - *Signatures, not only operands* (2026-11-27, after a review). A constant is an
    argument for a parameter of every type it has a value of: `1` for a `.u32` and for a
    `.u64` parameter. So checking the operands of a call against a prototype and against
    the function separately does not say that the function matches the prototype, and
    checking them against each function of a list does not say that the functions have
    one signature. Both are now compared as signatures (`LFunction.signature?`: the
    shapes of the return values and parameters, the same one for one; a register and a
    `.param` variable of the same type and alignment are the same shape).
    *Through a prototype*, the call site names the prototype (`Call.proto`), and the
    kernel's match (`Call.fits`) requires the function to have its signature; otherwise
    the call is undefined behaviour, as the spec says. *For a `.calltargets` directive*
    the spec requires one signature (11.4.2); a linked function keeps the lists of its
    directives (`LFunction.callTargets`), so that the rule is checked on a directive no
    call uses too. For a call table the same is checked at the call that names it.
    `ptxas` checks only the operands, so both rules are stricter than it. Signatures that
    differ only in compatible types (`.u32`, `.s32`) are different here: the spec does
    not say what matching is, and the strict reading only makes more calls undefined and
    more lists invalid.
  - *A call table is an array of one dimension* (after the same review): `ptxas` refuses
    a variable that is not an array and an array of arrays as the list of a call, and
    the spec says "the name of an array".
  - *An indirect `call.uni` is not defined* (after the same review). `.uni` promises that
    the threads of a warp have "identical values for the guard predicate and call
    target". For a direct call without a guard both are the same by construction; for an
    indirect call the target is what each thread has in its register, and the model has
    nothing yet that says what a broken promise does.
  - *An indirect call names a feature* (`indirect call`; PTX 2.1, `sm_20`), as `fma` does
    for its types, so that the feature table can gate it. The availability of the
    directives themselves is not checked (see `TODO.md`).
  - Not built: parameters without a size, functions without a body.
- **The end of a function body is `unsupported`.** The spec does not say what a thread
  does past the last instruction. `ptxas` accepts a kernel without a final `ret`, and on
  an RTX 5090 it ends like one with it (observed 2026-11-25). The core makes no rule of
  that; a kernel a compiler emits ends in `ret`.
- **A thread in a later phase takes no step** (2026-11-25, after a review). The first
  version ran the program of the instruction again, which read the guard again: an
  instruction that had cleared its own predicate and gone to phase 1 was then skipped.
  A guard decides whether an instruction is entered, and is read once. Until forms can
  say what they do in a later phase (8.3), a step of a thread that is in one stops as
  `unsupported`.
- **`Step.Behaves` is what a step can do** (2026-11-25, after a review). `Step.thread`
  takes whatever the oracle says: an instruction that asks for `true`, gets `false` and
  ends the thread gives a state like any other. A step is a behaviour if the oracle
  respected what the instruction asked (`Step.Admitted`) and the step ended in this
  state or with this failure, of the instruction or of applying its control result; its
  outcomes cannot be `noAnswer`. A step behaves without stopping exactly if its
  instruction behaves and the control result applies (`Step.behaves_ok_iff`). An
  instruction that is skipped asks nothing of the oracle (`Step.admitted_guarded`).
  `Run` is to be built on `Step.Behaves`, not on `Step.thread`.
- **A step, taken apart** (`Step.thread_ok_iff`): the instruction found, its phase, the
  declarations, the run of its program, and the control equation, all kept, in both
  directions. A claim about where a branch lands follows from the control equation
  without unfolding the step.
- **What a step cannot do**, for any instruction set: change the launch record, change
  another thread, or use the oracle other than from the front; and afterwards the CTA of
  the thread has started (`Step.thread_launch`, `thread_thread_of_ne`, `thread_oracle`,
  `thread_started`).

To come: environment steps, and waiting in a later phase. Which thread steps next is in
`Run` (8.6).

**A step of a group** (2026-12-01; `Step.step`, `Step.step`, `Step/Group.lean`). At a
collective instruction whose guard holds, the step is that of the group the thread meets:

1. The thread's terms are read. They name lanes by a mask; if they do not name its own,
   the behaviour is undefined, as the spec says for `shfl.sync`.
2. The members are the threads at those lanes that have not exited (`Step.named`). Each
   has arrived if it is at a collective instruction, its guard holds, and its terms are
   the same (`Step.arrival`). If one has not, there is no step: the thread waits
   (`Step.ready`).
3. Only then is the offer of every member read, and then every member does its accept, in
   the order of the lanes, with its lane, what it brought and what each lane brought. All
   of them move on.

It is one transition, and a schedule names it by any one of its members.

- *Why one transition.* What a member gets is what the others had when they arrived, and
  they cannot change it while they wait. So a meeting in two phases with a record in the
  machine has the same results, with more state and more interleavings. Reading every
  offer before any accept is what makes `shfl.sync r, r, ...` an exchange.
- *A guard that fails skips the instruction for that thread alone* (after review). The
  first plan let such a thread take part in the meeting and bring nothing, so that the
  others would not wait for it. That is not what the device does: with two instructions
  in a row, each under a guard that holds for one of two lanes, the lanes exchange
  through the two instructions, and a lane waits until a neighbour that skipped the
  instruction has exited (`scripts/probes/shfl.py`, `two-guards`, `guard-wait`). A thread
  whose guard fails has not executed the instruction, which is what the spec's "have
  executed `shfl.sync`" asks for.
- *Threads meet by key and mask, not by position.* Two `shfl.sync` in two branches meet
  (`two-sites`). Threads that name each other with different modes or masks never meet:
  no step is enabled, and the launch does not end. That is not undefined behaviour.
- *A lane that brings nothing* (not named, no thread, or exited) is for the instruction to
  deal with: `shfl.sync` takes bits from the oracle, because the spec calls the result
  unpredictable and not the behaviour undefined. The device gives 0.
- *An aligned instruction is executed at one place, by the whole warp* (2026-12-01, with
  `mma.sync`, after two reviews; `Step.alignedAt`). The rule above lets two instructions
  of the same text in two branches meet, which is right for `shfl.sync` and wrong for
  `mma.sync`: "all threads in the warp must execute the same `mma` instruction", under a
  condition that "all threads in the warp evaluate [...] identically, otherwise behavior
  is undefined", and undefined "if all threads in the same warp do not use the same
  qualifiers, or if any thread in the warp has exited". This is read at the time the
  instruction is executed. A thread executes an aligned instruction when it is at it and
  its guard holds. For such a thread:
  - the members are the 32 lanes of the warp. A lane the launch gave no thread stops the
    step as something the model has no meaning for (`unsupported`): the spec speaks of
    all threads of the warp and does not say what a warp of fewer does. A thread that
    has exited makes the behaviour undefined. These are two cases, kept apart;
  - a thread has arrived when it is at the same place: the same function, position and
    phase, on the same visit (`Step.position?`; visits are the next point). A thread
    that executes another aligned instruction makes the behaviour undefined: neither
    could ever go on, and on the device such a kernel hangs (`scripts/probes/mma.py`,
    `two-sites`, `two-types`). A thread that is somewhere else is waited for;
  - with all at the place, they meet if the guard holds for all. If it fails for one,
    the behaviour is undefined, and so it is if their terms differ. A guard or terms
    that cannot be read is a failure of the step.

  A thread whose guard fails does not execute the instruction and goes on alone, as at
  any instruction; its step is undefined if a thread of its warp is at the place, on the
  same visit, with a guard that holds (`Step.alignedMixed`). So a condition that is not
  evaluated identically is undefined whichever of the two threads steps.
  - *Which evaluations of the condition are compared: visits* (2026-12-02, after a
    review). The threads of a warp come to the instruction one by one in the model, and
    in a loop one can be a round ahead of another. The rule above compared any two
    threads at the place, and so called this kernel undefined under the schedule that
    lets lane 0 run ahead: two rounds, the guard of the `mma.sync` false for every lane
    in the first and true for every lane in the second. Lane 0, in its second round with
    a guard that holds, stood beside a lane still in its first with a guard that fails.
    The kernel is valid, and runs on the device (`mma.py`, `rounds`). So "evaluate the
    condition identically" is read by visits: what a thread finds the `n`-th time it
    comes to the instruction is compared with what the others find their `n`-th time. A
    meeting moves all 32 at once, so all have executed the instruction equally often,
    and the visit is told by how often a thread has passed the instruction without
    executing it. Each thread keeps that (`Thread.passed`, written by `Step.pass` when a
    thread passes an aligned instruction; nothing a program does reads it), and a place
    includes it. Then:
    - threads at the instruction on different visits are not compared: the one behind
      has a guard that fails and goes on, or one that holds, and then it executes the
      instruction on a visit on which the other passed it, which is undefined;
    - a thread that has passed the instruction more often than the one that executes it
      makes the behaviour undefined wherever it is now (`Step.ahead`): its guard failed
      on that visit. Before, the other waited until the first exited;
    - guards that agree on every visit give no undefined behaviour under any schedule,
      which is what the spec asks for. Guards that differ on a visit are undefined
      under every schedule that brings both threads to that visit.

    Strict on purpose: a thread that passes the instruction in code the others do not
    come to, and later executes it with them, is undefined here, because its visits are
    counted differently. The spec asks that the condition be evaluated identically "in
    conditionally executed code", and that thread evaluated it once more.

    *What visits do not find* (2026-12-02, noted with barriers after a review): a
    condition that is a branch around the instruction and not a guard on it. A lane
    that branches around the `mma.sync` in the first round of a loop and comes to it in
    the second has passed it as often as a lane that waits at it since the first: not
    at all. They meet, where the spec has undefined behaviour. Visits tell the rounds
    of a loop apart only for guards. See `Uniform` in 9.1.
  - *Rejected, after a review: the guard as part of the meeting.* In the first version a
    warp whose guards all failed met to skip the instruction in one step, so that a
    thread could not skip alone, come round a loop and meet threads that still waited
    from the round before. But then a warp of which some threads never come to the
    instruction (they branch around it) waits for ever where no thread executes it: on
    the device, and by the spec, such a kernel goes on (`skip-then-shfl`). The rounds
    of a loop are told apart by visits instead (above); the note here once said that the
    worry about them misread the spec, and the kernel with two rounds showed it did not.

  That every member finds the same meeting, and so that the step is the same whoever
  names it, is proved for these too (`Step.meeting?_eq_of_mem`, by
  `Step.collective?_of_position`: two threads at the same place are at the same
  instruction). On the device a missing lane counts as zeros: with 16 threads, or with
  half of the lanes exited or under a failing guard, the others get C. The model follows
  the spec there.
- *Whether threads meet is decided before any data is read* (after review). At first an
  offer held the terms and the data together, and a thread's step read the whole offer of
  every thread its mask named. So a thread reported the failure of another thread's
  instruction, an operand never written, although the two did not meet and it should
  have waited. Now the terms are read first; a thread whose guard or terms cannot be read
  has not arrived, and that failure is for its own step to report. Only the offer of a
  thread that takes part is read, and if that fails the step of the group fails.
- *The oracle is asked by an accept only* (after review). Guards, terms and offers are
  read without being executed (`Step.peek`): what they change is dropped. An oracle
  question there would get an answer that nothing uses up and that `Run.Behaves` holds to
  nothing, so such a program has no step (`unsupported`).
- *A thread that waits takes no step* (after review). `Step.Takes`, the relation for what
  a step can do, says that the thread can step. As executed a step of a waiting thread
  stops, and the relation had that as a failure of the instruction; it is no outcome at
  all (`Step.not_takes_of_not_ready`).
- *All have arrived before any offer is read* (after a third review). With three lanes
  named, two at the instruction and one not yet, a lane failed on the unwritten source of
  the other lane that was there, although it should still have waited for the third. The
  meeting is now two passes: first that every named thread has arrived, from guards and
  terms alone; then the offers. That is the order of the spec's pseudocode too.
- *The same step, whoever names it* (`Step.meeting?_eq_of_mem`, `step_eq_of_mem`,
  `takes_iff_of_mem`; proved). Every member of a meeting finds the same meeting: the same
  terms, the same threads in the order of their lanes, the same offers. So the step, the
  threads it advances, its outcomes and the answers of the oracle that are left are the
  same whichever member a schedule names.
- *The laws* (`Core/Logic/Group.lean`, `Instructions/Steps.lean`; 2026-12-01).
  - A meeting follows from facts about its members (`Step.meeting_eq`): each is at a
    collective instruction, its guard holds, its terms are those asked for
    (`Step.arrived_of`), and its offer reads as given.
  - The members then do their parts one after the other (`Step.Accepts`), and each part is
    an ordinary step of that thread, of the instruction set that executes its accept
    (`Step.acting`). So every law about a step of a thread applies as it is.
  - The step of the group has exactly that outcome (`Step.takes_group`):
    `Step.Takes ... out ↔ out = .ok s'`. Existence, uniqueness, that the thread could
    step, and that the oracle was held to what was asked are one statement.
  - What is known of a member is what is known of a thread alone, its frame
    (`Step.InCall`), and a step gives the frame of each member afterwards and what it
    left as it was (`Step.KeptAll`): global, constant and parameter memory, the shared
    memory of every CTA, the launch record, the answers of the oracle and every other
    thread. That list is all `Step.KeptAll` says, and `Step.Kept` for a thread alone. A
    step also marks the CTA of its thread as started, which is not in the list (found in
    a review, 2026-12-01; the descriptions said "everything else"). No invariant for a
    warp was needed. An operand and a guard are described by the frame alone
    (`Step.Operand`, `Step.Guard`): a scalar register, a component of a vector register
    (added after the same review, with `Comp.exchange_comp` as its use), or a constant;
    so that they hold in every state in which the thread is in that call,
    whatever the other members have written in the meantime.
  - `Shfl.step_group` is that for `shfl.sync`, when every source lane is the lane of a
    member: each member has the `a` of its source lane in its destination and is one
    statement further, and the oracle is not asked.
  - `Shfl.step_group_asked` is the general law, of which the one before is a case. Some
    members have a source lane that is the lane of no member. Each of these takes what
    the oracle says, one answer of 32 bits each, and the answers stand at the head of the
    oracle in the order of the lanes of the members that ask. The step has exactly one
    outcome: each member has in its destination the `a` of its source lane or its answer,
    the oracle has what came after the answers, and the memories, the launch record and
    the other threads are as they were. The law is about an oracle that begins with such answers; any 32 bits are
    one. It says nothing of an oracle that is too short or begins with a larger number.
  - A step of a thread that asks is `Step.InCall.step_setDest_with`: as the law for an
    instruction that sets a register, with the answers that are left as a parameter.
  - *Applied* (`Tests/Instructions/ShflLaw.lean`): 32 lanes with any values `x i` in a
    register that is both source and destination of `shfl.sync.bfly`; after the step lane
    `i` holds `x (i ^^^ 1)`, named by any of the 32 threads. And two lanes that both take
    lane 2, which is not named: with an oracle that begins with any `n0` and `n1`, lane 0
    ends with `n0`, lane 1 with `n1`, and the rest of the oracle is left, named by either
    thread. And two lanes whose source is the component `%vb.y` of a vector register
    (`Comp.exchange_comp`). The state is not computed in any of them.
- *The accept gets its lane from the kernel* (the same day). The offer of `shfl.sync` read
  `%laneid` to tell the accept where the thread is. The kernel knows the lane, which is
  what the table of offers is indexed by, and passes it.
- *What stays as it was.* `Step.thread` and every law about it. At an instruction that is
  not collective `Step.step` is `Step.thread` (`Step.step_of_plain`), and a module
  without a collective instruction is `Step.Plain`, an instance a proof about such a
  kernel declares once (`Kernels/Dot/Proof.lean`).
- *Laws for a step of an aligned warp* (2026-12-01; `Logic/Group.lean`,
  `Instructions/Steps.lean`).
  - `Step.meeting?_aligned_eq`: the meeting from facts about the threads of the warp:
    each is running and at the place of the thread that names the step, its guard holds,
    it has the same terms, and its offer reads as given. `Step.brought_warpOf` is what
    they brought as a table by lanes. With `Step.takes_group` the step has exactly one
    outcome, as for a group named by a mask.
  - `Step.InCall.step_setDests`: a step of a thread that sets several registers, with the
    frame afterwards written out (`Step.writeRegs`); `Step.Operands` for a list of
    operands described by the frame.
  - `Mma.step_group`: for integer `mma.sync`, with the 32 threads at the same statement
    and place, each with its seven sources in its frame: exactly one outcome, in which
    every lane has its four elements of D (`Mma.element`, from what all lanes brought)
    in its destinations and is one statement further. Nothing is asked of the
    destinations but that they are declared registers of 32 bits: they may be the
    accumulators.
  - `Mma.element_of_holds`: if the lanes hold the fragments of matrices A and B as the
    spec lays them out (`Mma.Holds`), the element of a thread is the sum of the products
    of its row of A and its column of B, plus its own element of C, wrapped or limited.
  - *Applied* (`Tests/Instructions/MmaLaw.lean`, `matmul_in_place`): 32 lanes with the
    fragments of any integer matrices A, B and C in their registers, and the accumulators
    as destinations; after the step every lane holds its fragment of `A B + C`, named by
    any of the 32 threads. The state is not computed.
  - *After a review of these laws:* a destination twice is undefined behaviour (6.4.3),
    as for a vector load, so `Mma.Member` asks for different registers, and what a
    destination holds afterwards is a law of its own (`Mma.readReg_result`,
    `Step.readReg_writeRegs`). And a law said nothing of the local memory and the carry
    flag of a thread that took the step, which are not in its frames: `Step.Kept` and
    `Step.KeptAll` now say that a thread that still runs has both as they were
    (`Step.Own`), for every law of a step.
  - `Step.InCall.takes_pass` (2026-12-02): a step of a thread whose guard fails at an
    aligned instruction, with no thread of its warp at the place on the same visit whose
    guard holds: exactly one outcome, the thread one statement further, and what `Kept`
    lists as it was in the state with the pass recorded (`Step.pass`), as a step that
    writes the carry is said relative to the state with the new carry. The laws of a
    step of the warp ask that the 32 threads have passed the instruction equally often
    (`Step.passes`); a step of any other instruction keeps that number (`Step.Own`).
- *Not done:* laws for the undefined cases of an aligned warp; the law of `shfl.sync` for a form with a second destination; a
  whole launch of a kernel with `shfl.sync`, which needs the part of `Run`
  about steps of several threads in any order; groups other than lanes of a warp.

One transition is one of:

1. **A thread step**: one thread executes the instruction at its pc.
2. **A group step**: a set of threads positioned at the same collective instruction execute
   it together. The definition declares its group (warp, warpgroup, CTA) and, for `.sync`
   forms, a member mask. The step is enabled when the participants have converged.
   Violations the spec declares undefined (executing thread outside its mask, an exited
   participant, differing qualifiers) yield undefined behaviour.
3. **An environment step**: a transition not owned by a thread, which completes an in-flight
   operation such as an asynchronous copy. In-flight operations are data records in the
   machine state, never suspended programs.

- **Atomic instructions, phases for waiting (decided).** An instruction is one atomic
  transition. An instruction that waits (a barrier, a wait on an async group) is a fixed
  sequence of phases; each phase is an atomic transition that is enabled only when its
  readiness condition holds. The thread stores the phase index, which resets when the pc
  advances. Example, `bar.sync`: phase 0 is always enabled and records the arrival,
  completing the barrier if this is the last arrival; phase 1 is enabled once the barrier
  has completed and moves on.
- **Barriers: arrive, park, and one step that completes** (2026-12-02, with `bar.sync`;
  `Step/Basic.lean`). The second phase is not a step of each waiting thread, as the
  example above has it. A thread that executes `bar.sync` signals its arrival (the effect
  `arrive`) and stays at the instruction in phase 1: it is parked, and cannot be
  scheduled while its barrier is not complete. When it is complete, the step named by
  any thread that waits there moves all the waiting threads on at once and takes the
  arrival from every thread that had arrived (`Step.release`), so that the barrier is as
  before its first arrival: "the waiting threads are restarted without delay, and the
  barrier is reinitialized". One step for all needs no count of the times a barrier
  completed, which a step for each waiter would need to know its own.
  - *Where the state is.* A barrier has no record of its own. What is known of it is
    which threads of the CTA have arrived since it last completed, and each thread keeps
    its arrivals (`Thread.arrivals`: the barrier, the thread count, whether it waits,
    whether the instruction was aligned, and where it stands). So what a step leaves as
    it was needs no new part: a step of another thread leaves a thread as it was
    (`Step.Kept.others`), and a step of the thread keeps its arrivals (`Step.Own`).
  - *When it is complete, and for whom* (`Step.participants`). Without a count the
    barrier is complete when every thread of the CTA that has not exited has arrived, and
    for all of them. It is looked at when a waiting thread is to step and not when a
    thread arrives, because such a barrier also becomes complete when the last thread
    that was not there exits. With a count `b` it is complete when `b / 32` warps have
    arrived, and for the threads of the first so many that arrived; an arrival has its
    place in the order (`Arrival.stamp`). A warp has arrived when all its threads have
    (`Step.warpArrived`); an arrival stays with a thread that has exited, see below. On an RTX 5090 (`scripts/probes/bar.py`):
    threads that exited, before or while others wait, are not waited for; one warp is a
    count of 32; a count of 64 with one of two warps exited is never reached; sixteen
    threads of a warp whose other sixteen exited are that warp (which the model does not
    follow, see the second review below).
  - *After a review (2026-12-02): only the warps that count are let go.* At first a
    barrier with a count was complete when enough warps had arrived, and then every
    thread that had arrived was moved on: also a thread whose own warp had not arrived,
    which then ran ahead of its warp, and warps beyond the count. Now the step moves the
    threads of the warps the barrier completes for, and only one of those can name it
    (`Step.completes?`). The others go on waiting, for the next time. With more warps
    arrived than the count asks, the first by arrival are taken, as a device that
    completes a barrier the moment the count is reached would have it.
  - *After a second review (2026-12-02): with a count, only whole warps.* A warp counted
    as arrived when every thread of it that had not exited had arrived, as the spec's
    "all non-exited threads from its warp" reads, and its place in the order was that of
    its last arrival. So an exit could make a warp count, with a place before warps that
    had arrived already: three warps, a count of 64, thirty-one threads of the first
    wait, then the second and the third arrive and the barrier is complete for those
    two; then the last thread of the first exits, and the first warp took the place of
    the third. A barrier that is complete must stay complete for the same threads until
    its step is taken, since which waiter is scheduled first is the schedule's. To place
    such a warp rightly its exit would need a place in the order of arrivals, in a state
    no thread keeps. Instead a warp of which a thread has exited does not count at a
    barrier with a count, and a thread that waits at one in such a warp has no meaning
    (`Step.broken`: it can be named, and its step is `unsupported`). Then nothing but
    the step that completes the barrier changes which warps it is complete for: a warp
    that arrives later is later in the order (its last arrival has a stamp above all
    that are there), a warp that has arrived consists of parked threads, and an exit
    makes no warp count. It is tested (`oneLeaves` in `Tests/Instructions/Bar.lean`)
    and proved as a statement about two states (`Step.counted_stable`, 2026-12-02): if
    the barrier is complete in a state, then in every state of the launch in which the
    threads of the warps that had arrived are as they were, and every warp that has
    arrived since is later in the order, it is complete for the same threads. What the
    other threads did in between does not matter. `Interp.arrived_stamp` gives the
    second condition for an arrival: its stamp is above all that are there. For the
    proof the warps that have arrived are listed from the warps of the CTA
    (`Step.warps`, `Step.warpStamp`, `Step.counted`) and not from the arrivals; what the
    definitions give is the same. *Not proved* (asked for in a third review): that the
    steps of a launch satisfy the two conditions, which needs that a thread with an
    arrival that waits is parked, a fact about an instruction set and not about a
    state. The barrier without a count is not touched: there, "non-exited threads"
    stays as the spec has it.
  - *An arrival stays when its thread exits* (2026-12-03; `Thread.halt`). An arrival is
    what the thread signalled to the barrier ("marks warps' arrival at barrier"), and it
    is taken by the completion of the barrier and by nothing else. A thread that waits
    does not exit, so this is about `bar.arrive`: a warp that arrived, went on and
    returned before the other warps came has arrived all the same, the barrier
    completes for its threads too when the count is met, and that takes their arrivals
    (`arrive and return` of `bar.py`, which the device completes; before, the thread
    took its arrival along and the others waited for ever). So an exit neither makes a
    warp count nor stops it counting, and what a barrier with a count waits for
    depends on the threads only through their arrivals at it: `Step.counted_stable`
    asks no more than that these are as they were. A thread of a warp that exited
    *without* arriving is as before (`Step.broken`), and for an aligned barrier a
    thread is missing only if it exited without arriving (`Step.missing`). The threads
    a completion changes can now include one that has exited; it stays exited
    (`Step.running_resume`, `Step.step_not_running`, which replace the lemma that
    every thread a step changes is running). *Rejected: a record of the warps'
    arrivals with the CTA*, to which an exit would have had to move the arrival: the
    record of a thread is there after its exit, and one place for an arrival is less
    than two.
  - *Which threads are parked* (`Step.parked`): those in a later phase of a form the
    instruction set marks as one a thread waits at (`Semantics.waits`). A module without
    such a form, and without a collective one, has only ordinary steps (`Step.Plain`),
    and that is decided from the module, not from a state.
  - *Aligned* (after the same review). `bar.sync` is `barrier.sync.aligned`: "all threads
    in CTA will execute the same `barrier{.cta}` instruction", and under a condition only
    if "all threads in CTA evaluate the condition identically, otherwise behavior is
    undefined". Three rules, each on the strict side:
    - arrivals at one barrier, one of them aligned, are at one instruction, whichever
      came first (the first version looked at the arriving thread's instruction only, so
      the verdict depended on the order). Two threads of a warp at different ones:
      undefined. Two warps at different ones: no meaning (`unsupported`), and not
      undefined, because the spec's own example of a producer and a consumer has warps at
      `bar.arrive` and at `bar.sync` on one barrier, and the device lets two warps at two
      `bar.sync` meet (`two instructions`);
    - when a barrier with an aligned arrival completes, a thread that was asked for and
      has exited makes the step undefined (`Step.missing`): it did not execute the
      instruction the others execute. The first version let it through, as for the
      unaligned form. This is stricter than the device, which does not wait for such a
      thread in either form; the spec's "non-exited threads" is kept for `barrier.sync`
      without `.aligned`;
    - an aligned barrier under a guard is not defined (the decoder says so). A thread
      whose guard fails passes an instruction that others execute, and to tell that from
      a thread that is only later needs the visits `mma.sync` has (`Thread.passed`).

    Not found: a thread that is alive, never comes to an aligned instruction, and does
    not exit. The others wait for it.

    *Not found either, and it matters* (2026-12-02, after the second review): threads
    that come to the same aligned instruction by different ways. Two threads in a loop
    of two rounds, thread `t` executing `bar.sync 0` in round `t` and branching around
    it in the other: they do not "evaluate the condition identically", the spec calls
    it undefined, and here thread 0 in its first round and thread 1 in its second are
    at one instruction and the barrier completes for both (`rounds` in
    `Tests/Instructions/Bar.lean`). The function and position say where a thread is,
    not how it came there. Nothing a thread keeps tells the two apart: each has executed
    the instruction as often as the other, and a branch around an instruction is not a
    pass of it (`Thread.passed` counts guards that fail). What would tell them apart is
    the way each took, and comparing ways is too strict to be of use: a kernel in which
    threads branch differently before a barrier that all of them then execute, as in
    `if (i < n) s[i] = x[i]; __syncthreads();`, is valid, and to see that the barrier
    is not under that condition is a fact about the control flow of the function, not
    about a state. So it is not a check of the step. It is an obligation of whoever
    states a theorem about a kernel with an aligned instruction, listed in `Trust`
    (9.1), and a check on the trace of a run (`Trace.Uniform`, 7.3): `rounds` is not
    uniform. The same holds for `mma.sync`.

    *Nor: a thread of the CTA that leaves for good without coming to an aligned barrier
    with a count* (after a third review). With a count the step asks only for the warps
    that take part, so `bar.sync 0, 32` completes for one warp while the other has
    returned without executing it. But an aligned instruction is one "all threads in
    CTA" execute. A state cannot tell a thread that exited without coming to the
    instruction from one for which the barrier completed earlier, so this too is left
    to `Trace.Uniform`, which asks of every thread of the CTA that it goes the way the
    barrier's threads took.
  - *Laws* (2026-12-02; `Logic/Barrier.lean`, `Logic/Shared.lean`,
    `Instructions/Steps.lean`).
    - `Step.takes_of_at`: at an instruction that is not collective, what the step can do
      is what the step of the thread can do, in any module. A module with a barrier is
      not `Plain`, so its proofs go through this for the ordinary instructions.
    - The arrival: `Bar.step_arrive`, from `Step.InCall.step_park`. The thread is in the
      same call at the same instruction, in phase 1, with the arrival besides those it
      had (`Step.Arrivals`); what `Kept` lists is as it was in the state with the arrival
      recorded (`Step.arrivedAt`), as a step that writes the carry is said relative to
      the state with the new carry. `Interp.arrived_ok` says when an arrival has a
      meaning, from what is known of the other threads of the CTA.
    - The step that completes: `Step.takes_release`, with exactly one outcome,
      `Step.release`; `Step.release_spec` says what that state is (memories and launch
      as they were, the threads it did not complete for as they were, each one it
      completed for released) and `Step.released_of` what a released thread is;
      `Step.completes?_of_all` is the case without a count, all threads arrived.
    - Shared memory: `Step.InCall.loads_shared`, `stores_shared`, `step_store_shared`,
      and `Ld.step_shared`, `St.step_shared`. An access that names `.shared` is to the
      shared memory of the thread's CTA at the address cut to the width of a state
      space, so these need nothing about where the windows are, where the laws for
      global memory need `GlobalApart`.
    - *Applied* (`Tests/Instructions/BarLaw.lean`): for a CTA of any number of threads
      at `bar.sync 0`, the step of a thread that has not arrived has exactly one outcome,
      in which it waits and the others are as they were (`arrive`); and when all wait,
      the step named by any of them has exactly one outcome, in which every thread is at
      the next instruction with no arrival left (`meet`). The states are not computed.
    - *While a thread has not arrived* (after the second review):
      `Step.not_ready_of_fresh`. A thread that waits at a barrier without a count cannot
      be scheduled while a thread of its CTA that has not exited has no arrival at that
      barrier (`Step.participants_none_of_fresh`; a barrier without a count is never
      `broken`). Applied as `wait` in the same file: with one thread of the CTA still
      before `bar.sync 0`, no thread that waits there can be named.
    - *A kernel* (2026-12-02; `Kernels/Exchange`, 9.4): a row of threads that each
      write a word, wait at `bar.sync 0` and read their neighbour's word, proved under
      every schedule with these laws.
    - *A barrier that is complete has a thread whose step completes it* (2026-12-03;
      `Logic/Complete.lean`). A barrier has no record of its own and completes with the
      step of a thread that is parked at it, so one that was complete with no thread at
      it would stay complete, and a thread that came to it again would be refused. That
      this does not happen was argued in a comment and is now proved, as an invariant
      of the machine (`Step.Sound`): true at the start of a launch (`Sound.init`), kept
      by every step (`Sound.step`, `Sound.exec`), and with it a complete barrier has a
      thread that is parked and ready (`Sound.ready`), whose step completes the
      barrier or reports the undefined behaviour of the barrier, an aligned barrier
      that a thread exited without coming to or a reduction among arrivals of other
      kinds (`Step.step_of_completer`).
      - *The condition on the instruction set* (`Step.Orderly`). The kernel alone does
        not give the invariant: a program may record an arrival and go on to the next
        instruction. An instruction set is orderly if a step that records an arrival
        records one and parks the thread at a form that waits; an arrival that does
        not wait for the other warps names a thread count; the forms that record
        arrivals are not those of `barrier.cluster`; and the part of a thread in a
        group step records nothing.
      - *What the invariant says.* Of each thread: one arrival at a barrier at most;
        an arrival that waits is the latest, and the thread is still at its
        instruction; an arrival that does not wait names a count. Of a CTA: the
        arrivals at a barrier name one count; a thread that has gone on from an
        arrival that does not wait, with the arrival kept, is of one of the warps the
        barrier completes for next; and every complete barrier has its thread.
      - *Why it holds.* A thread goes on with its arrival kept only from a barrier
        that is not complete, so fewer warps than the count asks for have arrived
        then, its own among them. A warp that arrives later is behind it in the order
        (`arrivedWarps_grow`), so the completion that comes takes that warp. A
        completion takes the arrival of every thread that had gone on. So if the
        barrier is complete again right after it, no thread that has an arrival left
        has gone on, and a thread of the first warp in the order is at it. (If it is
        not complete again, the thread that completed it for others may go on now,
        with its arrival kept, as from any barrier that is not complete.)
      - *No exit is excluded*, where the comment had "while no thread exits". An exit does not make a barrier
        with a count complete, since an arrival stays when its thread exits; and at a
        barrier without a count every arrival waits, so a waiter is there.
      - *Checked on runs* (`Tests/Instructions/Bar.lean`, `orphans`): in every state
        of five runs, among them the two counterexamples of the reviews and two with
        exits, no barrier is complete without a thread that is parked, ready, and
        named by `completes?` or `passes?` for it; and no run stops.
      - *PTX is orderly* (2026-12-03; `Instructions/Orderly.lean`,
        `Instructions.orderly`), so the theorem is about every state that a run of a
        module of PTX reaches from the start of a launch
        (`Instructions.complete_has_step`; a run is the steps of a schedule, steps of
        groups and of parked threads among them, none of which stops; a schedule one
        of whose steps stops has no state after it, and the states before are
        covered). It is proved from the programs, without running them
        (`Logic/Orderly.lean`, `Step.orderly_of_parks`). An arrival is here one at a
        barrier of a CTA or at the barrier of the cluster (`Eff.arrive`, `Eff.bring`,
        `Eff.cluster`, which is also the wait at `barrier.cluster.wait`); an arrive-on
        at an `mbarrier` object is an operation on memory and not one of them.
        - a program none of whose effects is such an arrival (`Interp.Calm`,
          `Eff.quiet`) leaves the thread with its arrivals, what it has done at the
          barrier of its cluster, and in the same function, position and phase
          (`Calm.run_stands`); the control result of an instruction keeps the first
          two also over a call, a return and an exit (`Step.control_kept`). This is
          every program but those of the barriers, and what a thread does in a group
          step;
        - the program of a barrier has effects that are no arrivals and then one
          arrival at most, as its last effect, after which it says that the thread
          stays in a later phase (`Step.Parks`: a bound on what the program does, which
          a program without an arrival meets too); `bar.arrive`, which does not wait
          for the other warps, names a count. What the handler does at that arrival is
          what `Step.Arrives` asks (`Interp.arrived_elim`);
        - a thread waits at every form that records an arrival at a barrier of a CTA
          (`Instructions.waits_of_arrives`).
        A program is shown to be calm by the tactic `calm`: it follows the binds and
        the case distinctions of the program, introducing what they bind, and closes
        what is left with an assumption or a lemma it has been given (`calm_leaf`: a
        rule for each program instructions are made of; a program that is a bind
        underneath its name is also followed without a rule). It builds a proof the
        kernel checks, so it can fail but not prove too much. An instruction that is
        added needs a theorem of one line and a case in `Instructions.parks_exec`, and
        one that is executed by a group a theorem for its `accept` and a case in
        `Instructions.calm_accept`; a program that signalled an arrival and went on
        would leave a goal that no rule closes.
  - *Not built:* laws for the steps of `bar.arrive`, `bar.red` and `barrier.cluster`,
    and for the undefined cases of a barrier.
- **Asynchronous copies** (2026-12-02, pilot 9; `Instructions/CpAsync.lean`).
  `cp.async` "initiates an asynchronous copy operation" from global to shared memory and
  "control will return to the executing thread before the copy operation is complete";
  `cp.async.commit_group` makes a group of the copies of the thread that are in none;
  `cp.async.wait_group N` waits "till only N or fewer of the most recent
  cp.async-groups are pending".
  - *The copy is performed in the step that initiates it.* The source is read and the
    destination written at once; the thread keeps the numbers of its copies and their
    groups (`Thread.copies`; the effects `initiate`, `commit`, `await`), and a wait
    takes no time. This is one of the times a device may choose.
  - *Why that is enough: the trace.* The load and the store of a copy carry its number
    (`Access.copy`) and are, in the trace, operations of an agent of its own: after what
    its thread did before it initiated the copy, before what the thread does after a
    wait that saw it complete, and ordered with nothing else (7.3). "Once an
    asynchronous copy operation is initiated, modifying the source memory location [...]
    or reading from the destination memory location before the asynchronous operation
    completes, exhibits undefined behavior" (9.7.10.28.1): every such access conflicts
    with an operation of the copy and is not ordered with it, so the trace is not
    `Synchronized`, also when the access is by the thread itself, and also when a
    barrier lies between and the thread has not waited. In a synchronized trace no
    operation of another agent that conflicts with the copy lies between its initiation
    and the wait (a load of the source may), so it makes no difference to what is
    loaded when in between the copy is performed.
  - *What it costs, and what may be claimed* (narrowed after a second review). A
    statement about a kernel with `cp.async` holds of the device only together with
    `Trace.Synchronized` of its traces, and only as a statement about what the kernel
    loads and about the memory after the waits. The state of the model between the
    initiation and the wait already has the copied bytes, where the device may still
    have the copy pending: a behaviour that ends just after a `cp.async` is
    synchronized, and its shared memory is not what the device need have then. So a
    claim about every prefix, as the exchange kernel's invariant makes, does not carry
    to the bytes of a copy that no wait has seen complete. That a copy can be moved to
    its initiation without changing what a synchronized execution loads, and its final
    memory, is argued and not proved (9.1, with assumption A1).
  - *Rejected.* Completion as an entry of the schedule of its own, as planned first: it
    adds interleavings that a synchronized execution cannot tell apart, and makes the
    schedule something else than a list of threads, which every law about a run would
    have to follow. A check in the handler of `load` and `store` against copies in
    flight, which would make the step itself undefined for an early access: every
    memory law and every kernel proof would carry that no copy is in flight. (A review
    was asked before building, and chose the same.)
  - *Undefined in the step:* two copies of one group to the same bytes
    (9.7.10.28.3.2), and an access that faults (a misaligned address ends the launch
    on the device).
  - *Checked:* 43 probes of the forms against `ptxas`; twenty kernels of one thread on
    an RTX 5090 (`scripts/probes/cp.py`), the same in the model
    (`Tests/Instructions/CpAsync.lean`). On the device a load before the wait finds the
    copied bytes; nothing is taken from that.
  - *Not built:* a source size and `ignore-src`; cache hints; `cp.async.bulk`;
    completion through an `mbarrier`; laws for these steps; a kernel with a theorem.
- Reasons: in `Synchronized` executions another thread cannot observe a state inside an
  instruction, so finer steps add interleavings without adding behaviours we could trust;
  per-instruction lemmas are statements about one transition; every transition is total
  because effect programs are finite.
- Accepted consequences: weak accesses appear atomic, although the spec guarantees
  whole-value atomicity only for strong operations (8.10.3), which only a racy program could
  observe; waiting instructions are written as small state machines.
- *The first instruction that rests on it* (2026-12-01): `atom.add` loads, adds and
  stores in one step, and that is all that makes it atomic. What follows from it is a
  theorem about every schedule (`counter`, `Tests/Instructions/AtomLaw.lean`): threads
  that each add a number to one word with one `atom.add` never fail, and when they have
  all exited the word holds the sum, whatever the order of their steps; and there is a
  schedule under which they all exit. It is the first statement about a launch of
  several threads that quantifies over the schedule. Its proof is an invariant of the
  reachable states, kept by every step of a running thread (`Atom.step_global`,
  `Ret.step`); for that the core has that global memory stays apart from the windows
  after a store (`GlobalApart.store`), that a place that was stored to can be stored to
  again (`Mem.store_after_store`), and that a machine in which no thread runs is done
  (`Machine.done_of_not_running`). On an RTX 5090 up to 1024 threads add to one word, and
  what they get back and what the word holds are what one order of the additions gives
  (`scripts/probes/atom.py`).
- *The same from a launch* (2026-12-02, after a review; `Kernels/Counter`). `counter` is
  about threads that stand at the `atom.add` with their registers set, and no launch of
  its module reaches such a state: a thread begins with nothing in its registers. The
  kernel of `Kernels/Counter` loads the address from its parameter, reads `%tid.x`, adds
  one, and then adds to the word. `Counter.counts` is about every launch of it, of any
  grid and block: with the address of a word of global memory that can be read and
  written as the argument, no behaviour fails under any schedule; whenever all threads
  have exited the word holds the start value plus the sum of `%tid.x + 1` over the
  threads of the launch; and some schedule ends. The invariant says of each thread that
  has not added at which of four stages it is and what its registers hold by then
  (`Stage`), so a thread may be anywhere in its setup while others add; a step of the
  setup moves one thread a stage on and changes nothing the others see (`Inv.kept`, from
  `Step.Kept`). The start is what `Machine.init` gives (`start`): every thread of the
  launch in a call of the kernel at its first instruction, and parameter memory with the
  argument. It is the first theorem here about a launch of many threads from its
  beginning, and it uses nothing of the core that the dot product and `counter` did not,
  except that whether a place can be stored to does not depend on the value
  (`Mem.store_any`).
- *One step is too much for a narrow scope.* "Two atomic operations (`atom` or `red`) are
  performed atomically with respect to each other only if each operation specifies a
  scope that includes the other. When this condition is not met, each operation observes
  the other operation being performed as if it were split into a read followed by a
  dependent write" (9.7.15.5). A launch is on one GPU, so `.gpu` and `.sys` include every
  thread and one step is what the spec says. With `.cta` or `.cluster` two threads of
  different CTAs or clusters may lose an addition, and a model in which the instruction
  is one step would prove that they do not. Those scopes are not defined
  (`Instructions/Atom.lean`). Defining them needs the split as a second way to execute the
  instruction, in two phases, chosen by who else is at the location; that is for later.
- Which enabled transition runs next is given with the run, as a schedule (8.6). It was
  first planned as a question to the oracle.
- Each thread has its own pc and call stack, as on `sm_70` and later (3.2).
- **`.uni` is a promise of the program, not a hint without meaning** (corrected
  2026-11-25, after a review). For `bra.uni` the spec says the active threads of the
  warp are guaranteed to agree on the guard and the target (9.7.14.3). Under that promise
  the ordinary update of each thread's pc is right. What a program is that breaks the
  promise has to be decided, and recorded as a precondition, before a `.uni` form is
  supported.
- **`.uni` without a guard is defined; under a guard it is not** (decided 2026-11-26).
  An unguarded `bra.uni L` has no predicate, and its target is a label, the same for
  every thread, so the promise holds for every program and the form means what `bra L`
  means. The same will hold for a direct `call.uni`. Under a guard the promise is about
  the predicates of the other threads of the warp, which the program of one thread
  cannot see: that form stays `unsupported` until the kernel has group steps. `ret.uni`
  stays `unsupported` too. Compilers emit `.uni` on unconditional branches and direct
  calls, which is why the unguarded forms matter.
- Guards (`@p`) are handled by the kernel: a false guard skips the instruction.

### 8.6 `Run`: executions and behaviours

Status: begun (2026-11-30) with runs of thread steps; group steps, environment steps and
waiting are open. Multiply-add fusion is built (2026-11-29), and not as the relation on
modules this section had first.

`Run` iterates `Step` from a launch to completion and defines the behaviours of a module.

**Runs** (`Run/Basic.lean`, `Run/Lemmas.lean`, 2026-11-30).

- *A schedule* is the list of the threads that step, in order. Which thread steps next
  is not the program's choice; it is given with the run, as the oracle's answers are.
  It is a list of its own and not a question to the oracle, as was planned first: the
  answers an instruction is given and the order of the threads are then independent, a
  law about one thread does not speak of scheduling, and a log of device results can be
  replayed without scheduling answers between them.
- *Executed and allowed*, as for a step (8.5). `Run.exec` is the run as executed, one
  `Step.thread` for each thread of the schedule; it takes whatever the schedule and the
  oracle say. `Run.Behaves` is what a launch can do: every step is a behaviour
  (`Step.Behaves`) of a thread that was running when its turn came, and a step that
  fails is the last. There is one implementation of a step; `Run.Behaves` is `Run.exec`
  with these conditions (`Run.behaves_cons` takes it apart step by step). "For some
  schedule and some oracle the evaluator gives this state" would be too much (2026-11-30,
  after a review): `Step.thread` goes on after an answer the instruction does not
  permit, and gives a step of a thread that has exited an outcome.
- *Prefixes and whole launches.* A behaviour is a prefix of an execution: the empty
  schedule is one, and so is one that stops in the middle of a loop. What a kernel
  computes is a statement about `Run.Completes`, a behaviour after which every thread
  has exited, and it has two halves: that the launch ends (`Run.Ends`), and that every
  run that ends does so in the state claimed. Without the first the second can hold of a
  kernel that never ends.
- *Laws.* Behaviours one after the other are a behaviour, and a behaviour splits at
  every point of its schedule (`Run.behaves_append`); a schedule has at most one
  behaviour from a state; a run does not change the launch record or a thread that takes
  no step, and uses the oracle from the front only.
- *One thread* (`Run.Sole`, which holds at the start of a launch of one CTA of one
  thread and is kept by its steps). The schedule of a behaviour is determined by its
  length. If the launch ends, it does so under one schedule and in one state, every
  behaviour is a prefix of that run, and none fails (`Run.completes_unique`,
  `Run.behaves_of_completes`, `Run.not_fails_of_ends`). So for one thread, to show that
  the launch ends in a state is to show everything; no fairness is needed. When that
  thread has exited, every thread has (`Run.done_of_sole`).
- *Steps of one thread in a row* (`Run.Reaches sem m id k s s'`: the schedule of `k`
  steps of thread `id` is a behaviour from `s` to `s'`). No step, one step, and two
  stretches one after the other, whose numbers of steps add up (`Reaches.refl`,
  `Reaches.step`, `Reaches.trans`); this is how a proof goes through a program, with the
  count as part of the statement. If every thread has exited at the end, the launch ends
  there (`Reaches.ends`).
- *Checked* (`Tests/Core/Run.lean`, `Tests/Instructions/Run.lean`): schedules of two
  threads that share nothing give the same state in either order; the launch of 48
  threads ends when each has taken its steps; and for the loop kernel of the law tests,
  from the laws of its last three steps: the launch ends, in that state only, and no
  behaviour fails.
- *Open.* Fairness, which a statement that a launch of several threads ends needs. That
  steps of threads that share nothing commute, as a theorem. A schedule names threads;
  a step of a group is named by any one of its members (8.5); with environment steps a schedule will name transitions of another kind too.

**Steps that advance several threads** (2026-12-01). A schedule is still a list of
threads, and a thread names the step it takes, alone or with its group (`Step.step`). So
a thread that a schedule does not name may have been advanced. `Step.movers` are the
threads a step advances; a thread that no step of a run advances is as it was
(`Run.Unmoved`, `Run.exec_thread_of_unmoved`), and in a module without a collective
instruction that is every thread the schedule does not name
(`Run.exec_thread_of_not_mem`, under `Step.Plain`). A thread that waits at a collective
instruction is not eligible (`Step.ready`, a conjunct of `Run.Admitted`): a schedule that
names it is no behaviour, so naming it cannot make a launch fail while the thread it
waits for could still step (both after a review). The theorems for one thread hold as
they were: a step advances its own thread and threads that are running
(`Step.running_of_mem_movers`).

**Multiply-add fusion.** "`mul`/`add` and `mul`/`sub` sequences with no rounding modifiers
may be optimized to use fused-multiply-add instructions on the target device" (9.7.3.5).

- *What the assembler does* (`scripts/probes/fusion.py`, 66 programs on an RTX 5090, each
  assembled six ways). Which pairs are fused is a data-flow analysis inside `ptxas`, not a
  pattern in the text. It follows a product through `mov`, also of a bit type, through
  `neg`, across branches, around a loop, and through a `.local` variable whose address is
  not taken. It does not follow it through other memory, through `abs`, `min`, `selp`, a
  scaling or a conversion, or across a call. A rounding modifier on either instruction,
  `.ftz` on one of the two only, `.sat` on the `mul`, or any other use of the product
  prevents it. How far it goes depends on the optimization level, and with `-O0` or
  `--fmad false` nothing is fused. `nvcc` contracts some products itself into `fma.rn`
  and leaves the other `add`, `sub` and `mul` without a rounding modifier; with
  `--fmad=false` it gives every one `.rn`.
- *The model* has two pieces, and does not reproduce that analysis.
  - A register can hold an exact value besides its bits (`Exact`, in the register file of
    a call). A `mul` without a rounding modifier leaves its exact product with its
    destination; `mov` copies it; every write of the register drops it. So the product
    travels with the value, through branches and loops, with no analysis.
  - *One value for each element* (2026-12-01, found by the pilot on packed types). The
    entry of a component is a list, element 0 first: one value for a scalar type, two for
    `.f16x2`, whose `mul` leaves a product in each element. With one value only, the
    second product of a packed `mul` had no place, and after the lock none could be made.
    The entry stays one for the component: a whole `mov` copies it and a write drops it,
    as before.
  - *The mark names the type* (the same day, after review). An entry has a mark that says
    which instructions may use it (`Exact.tag`, a number the instruction set gives a
    meaning; `Instructions.fusionTag`). It was the width of the type and `.ftz`, which
    gives `.f32`, `.f16x2` and `.bf16x2` one mark; and a `.b32` register is an operand of
    all three, with `mov.b32` taking the entry along. An `add.bf16x2` would have used the
    exact products of a `mul.f16x2`, which are not the numbers it reads from the same
    bits. The mark is now the type itself, by its place among the types the spec names,
    with `.ftz` (`fusionTag_inj`). No two types that are defined so far had the same
    mark, so nothing that was checked changes.
  - The assembler's choice at an `add` without a rounding modifier: 0 for no fusion, 1 to
    use the exact product of the first source if it holds one, 2 for the second. The
    launch lists the choices the assembler may make at an instruction (`Launch.choices`),
    and only 0 where it lists nothing. One choice listed is the choice every time the
    instruction runs, and nothing is asked. Where several are listed, the oracle says
    which each time the instruction runs (`Sem.choice`, `Interp.Allows`,
    `Allows.behaves_choice_bind`). The fused `add` rounds the exact product plus the
    other operand once, as `fma` does.
  - *Why each time the instruction runs* (2026-12-01, found by `instrfuzz` with the
    optimizer on, and decided after a review; `scripts/probes/fusion-packed.py`,
    `f16-loop`). Until then the launch gave one choice for an instruction, "fixed for the
    launch, as the choice of an assembler is". It is not: in a loop of three rounds in
    which the product is also an operand of the next round, `ptxas -O3` fuses the `mul`
    and the `add` in the last round only. It unrolls the loop, and in the first two
    copies the product has another use. The same instruction of the text is fused in
    some of its executions and not in others, in half and in single precision, and no
    one choice for it gives what the device computes. With the three choices listed and
    the answers "no, no, left" the model has it (`Tests/Instructions/MulHalf.lean`).
    - *What the launch still says.* Which choices the assembler may make is the launch's,
      not the oracle's: it is a fact about how the module was assembled. A module
      assembled with `ptxas -O0` lists nothing, so the choice is 0, the oracle is not
      asked, and every statement and test of that launch is as it was. An assembler that
      does choose once for an instruction is a launch that lists that one choice.
    - *What is claimed.* A statement for a launch that lists the three choices
      everywhere holds for every sequence of choices, which is more than any assembler
      does. That a behaviour is allowed does not say it was observed: of the three
      results the model has for an `add` of two products, the device gave two, one with
      each setting of the optimizer. A bound proved for every sequence is the useful
      direction; a claim that an execution exists on a device needs the device.
    - *Rejected: a sequence of choices for each thread in the launch*, used up one for
      each such `add`. It says the same, and needs a counter in the state of a thread.
      *Rejected: leaving one choice for an instruction*, which makes "for every choice of
      the assembler" a statement about assemblers that do not unroll.
  - *A packed `add` has one choice, for every element* (2026-12-01;
    `scripts/probes/fusion-packed.py`, 24 programs on an RTX 5090, each at `-O0` and
    `-O3`). With the optimizer on, `mul.f16x2` and `add.f16x2` are fused in both
    elements, each with its own product, on either side and through a `mov.b32`; so are
    `mul.bf16x2` and `add.bf16x2`. An element is not fused on its own: a scalar product
    packed beside another value (`mov.b32 p, {h0, h1}`) is added as its rounded bits, also
    where one element has its product on the left and the other on the right. So
    `fusedSum` takes the element and uses the choice of the instruction for each.
  - *Taking a packed value apart and putting it together* (the same probe, after review).
    A packed product that is unpacked (`mov.b32 {h0, h1}, m`) and packed again in the
    same order is fused as before. Packed with the halves swapped it is not, and a scalar
    `add.f16` of one half is not fused either: the assembler follows the whole value
    through a pair of moves that changes nothing, and not an element. No `mov` that packs
    or unpacks is defined yet. What it has to do when it is: the unpacking `mov` gives
    each half the exact value of its element, under a mark that names the packed type and
    the position, which no scalar instruction uses; the packing `mov` puts the entry
    together again where every half carries such a value of one type, and otherwise
    leaves none, so that scalar products packed side by side are not fused. That allows a
    fusion after a swap, where `ptxas` has none, as the model allows other fusions the
    assembler does not choose. The entry of a component and its mark (`Exact`) are enough
    for it; nothing in the core has to change.
- *What this gives.* An addition is fused only where a product reaches it: `x - x` on a
  loaded value is zero under every choice. With `.ftz` the exact product is used as it
  is, before the flushing a `mul.ftz` on its own would do (`a = c = 2^-126`, `b = 1/2`:
  fused `1.5 * 2^-126`, not fused `2^-126`, as on the device). The result of such an
  `add` is one of at most three values (`fusedSum_cases`), which is the local statement a
  proof of an error bound uses.
- *Rejected: a relation on modules* (`Fuses P P'`, the behaviours of `P` being those of
  every `P'`). Which `add` reads the product of which `mul` would have to be a static
  data-flow analysis in the definition, and the link between `P` and `P'` a theorem of
  its own. *Rejected: no tracking at all*, an `add` that may take either operand as any
  exact value that rounds to it (2026-11-29, after review). It is sound for bounds, but it
  gives `x - x` a nonzero result where no product exists, and with `.ftz` it misses the
  fused result above. A behaviour is also used to say that an execution exists, and
  there a result no assembler gives is a false statement.
- *Three ways fusion disappears*, different in kind. A rounding modifier on the
  instructions is in the program (`Instructions.explicitRounding`, decidable for a
  module); `nvcc --fmad=false` and `ptxas --fmad false` are assumptions about how the
  module was compiled; that `-O0` fuses nothing is an observation about this assembler.
- *More than fusion* (2026-11-29, found by `instrfuzz`). With its optimizer on, the
  assembler does more to these instructions than fuse them, and to instructions with a
  rounding modifier too (`docs/deviations.md`, D9 to D13). For one afternoon the model
  declined each case as it was found. Then the model was made to be of a module assembled
  without the optimizer (9.1), and the cases are defined as the spec has them. Under that
  assumption nothing is fused either: the choices of a launch are all 0, and the other
  choices say what the spec allows an assembler to do.
- *Open.* The model allows a fusion wherever a product reaches an `add`, also where
  `ptxas` chooses not to. A product that was stored to memory and loaded again is not
  fused in the model; the optimizer of `ptxas` does fuse one that went through a `.local`
  variable whose address is not taken, which is outside the model (9.1). `sub` and `neg` are not defined yet; when they are, `neg` negates the product
  and `sub` uses it. A statement about every choice of the assembler is one about a launch
  that lists the three choices, for every oracle; with `Run` it is a statement about the
  behaviours of a module.

**What is taken of the device** (2026-12-01; `Launch.accuracy`, `Sem.accuracy`). For a
floating-point `mma.sync` the spec fixes no number: "the accumulation order, rounding and
handling of subnormal inputs are unspecified". A bound on its error is therefore not a
fact of PTX. It is an assumption about a device, and the model keeps it where it keeps
what else is fixed for a launch and not decided by the program: in the launch record.

- The launch lists bounds by name (`accuracy : List (String × Rat)`), the name and the
  meaning of the number being the instruction set's. An instruction reads what is listed
  (`Sem.accuracy`, an effect that changes nothing and asks nothing of the oracle) and
  holds the oracle's answer to it; with nothing listed it holds the answer to nothing
  more than the spec says. So a launch without a listing is the reading from the spec
  alone, and a law about such an instruction takes "the launch lists this bound" as a
  hypothesis, which every step keeps, because no step changes the launch record
  (`Step.step_launch`).
- *Why not a hypothesis about the oracle's answers.* The instruction could leave the
  result open always, and a theorem could assume that the answers were accurate. For one
  step that is the same. For a kernel the assumption has to say that every answer given
  to such an instruction was accurate for the operands it had then, which needs the
  record of the run to be stated. With the bound in the launch, `Run.Behaves` already
  holds the oracle to what each instruction asked.
- A bound that is listed is not proved, for any device. It is listed on evidence
  (`scripts/probes/`), and belongs to what a theorem about a kernel has to trust
  (section 10, the trusted base). A theorem holds for whatever bound is listed.
- Measured on an RTX 5090 for `mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32`, on
  12800 elements of several kinds: the error is at most `2^-22.2` of the sum of the
  magnitudes of the sixteen products and the accumulator. Relative to the largest of
  them it varies with the inputs, from `2^-22.2` to `2^-19.6`, so the sum of the
  magnitudes is the scale a bound should have.
- The field, the effect and its laws: `Interp.run_accuracy`,
  `Interp.behaves_accuracy_bind`, `Step.enters_accuracy`.
- *The first instruction that reads it* (2026-12-01, `Instructions/MmaFloat.lean`):
  `mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32`, an aligned collective form as the
  integer one, with fragments of its own (four registers of A and two of B to a lane).
  Each thread asks what the launch lists under `MmaFloat.contract`, and the oracle
  chooses its four elements of D, each held to `MmaFloat.allowed`:
  - with a bound `β` listed, for an element whose sixteen products and accumulator are
    numbers that are not subnormal, with `S` the sum of their magnitudes and `S (1 + β)`
    within the format: a number at most `β S` from the exact sum (`within`). The products
    are exact rationals: two half-precision numbers multiply without error in any format
    of single precision or more;
  - otherwise anything: nothing listed; a NaN, an infinity or a subnormal number among
    the inputs ("handling of subnormal inputs [is] unspecified"); or a sum that could
    leave the format.

  The model does not compute what a device gives, so the comparison with the device is
  the other way round: for a kernel both compute, the 128 results of an RTX 5090 are
  results the model allows with `2^-21` listed, and not all of them with `2^-26`
  (`Tests/Instructions/MmaFloat.lean`). On the device the layout was checked with
  matrices of one element each whose product is exact, and the bound on matrices of five
  kinds (`scripts/probes/mma.py`, `float-layout`, `float-bound`).
- *Laws* (2026-12-01). `MmaFloat.step_group` (`Instructions/Steps.lean`): the 32 threads
  at the instruction, the launch listing a bound or nothing, and the oracle beginning
  with four values for each lane, in the order of the lanes, each one that
  `MmaFloat.allowed` allows: the step has exactly one outcome, every lane has its four
  values in its destinations, and the oracle has what came after them. It rests on
  `behaves_results_bind` for the questions to the oracle and on
  `Step.InCall.step_setDests_with` in the core. What an allowed value is, as a number:
  `MmaFloat.allowed_bound` in exact rationals, for inputs that stand for numbers `a k`,
  `b k` and `c`; and over the reals, with sums, `MmaFloat.allowed_bound_real`
  (`PTXLean/Reals/Mma.lean`):
  `|d - (Σ a k * b k + c)| ≤ β * (Σ |a k * b k| + |c|)`.
  *Applied* (`Tests/Instructions/MmaFloatLaw.lean`): a symbolic step of a warp of 32 with
  any source registers and any allowed answers (`float_step`), and the bound for an
  element in terms of matrices of numbers (`element_within`).
- *The other direction: every step that is taken* (2026-12-02, after a review). The law
  above begins from answers that are allowed, and the bound from an allowed value: a
  proof about a kernel had to supply the answers first. What it needs is the converse:
  of any step that `Step.Takes` admits, with nothing assumed about the oracle.
  `MmaFloat.step_group_inv` says that such a step was given, for each lane, four values
  the bound allows, so that `step_group` applies to it. It rests on
  `Interp.behaves_choose_bind_inv` in the core (a behaviour of a program that begins
  with a question is a behaviour of what follows with an answer the question permits;
  the oracle answers or has no answer, it does not fail) and on `behaves_results_inv`
  and `behaves_accept_inv` for the form. So a step with an answer the bound does not
  allow has no outcome, and neither has one for which the oracle has too few answers.
  *Applied* (`float_step_within`): if the registers hold fragments of matrices of numbers
  and the launch lists `β`, a step of the warp that is taken does not fail, and every
  element of every lane afterwards is a number within `β` times the sum of the
  magnitudes of its terms of its element of `A B + C`.
- *Not done:* the other floating-point forms; an entry for a device other than this RTX
  5090; the same converse for a `shfl.sync` that asks.

## 9. Layer 4: reasoning

### 9.1 `Trust`: what is assumed

Status: built (2026-12-04; `Core/Trust/Basic.lean`, `Core/Trust/Lemmas.lean`,
`Instructions/Trust.lean`). What was decided with it, and the module, first; the list of
what is assumed, as it grew with the pilots, follows.

`Trust` is the one place that says what a theorem about a kernel has to establish so that
it says something about a device, and what is then still taken on faith.

- *The links to the device are text, not axioms* (decided 2026-12-04). Every theorem
  stays a statement about the model, and the check of the axioms a theorem depends on
  keeps listing the standard ones only. *Rejected: an abstract device in Lean with the
  links as axioms.* A kernel theorem could then conclude about "the device", but the
  axioms could not be checked against anything, and a wrong one would make every theorem
  that uses it worthless without a sign of it.
- *One form for a theorem about a kernel* (decided 2026-12-04): `Trust.Meets sem m pre
  post`, with a precondition on the launch and the memory it starts with and a
  postcondition on the machine at the end. Until then each of the three kernels had a
  statement of a shape of its own. It has three parts (two at first; the third came
  with the review of the whole core).
  - `Trust.Runs`: from the start of every launch that satisfies `pre`, under every
    oracle and every schedule, the run does not fail; if every thread has exited, `post`
    holds; and the launch can be finished from where the run stands, by some schedule
    under some answers of the oracle from there on.
  - `Trust.Traces`: the trace of every such run is `Trace.Synchronized` and
    `Trace.Uniform`.
  - `Trust.Settles`: when every thread has exited, no `mbarrier` object has a signal
    pending. The model checks a delivery when an operation on the object asks for it, so
    one that is never asked for is never checked; a kernel that returns with an arrival
    of the system pending in a phase where none is legal would pass `Runs`, and on the
    device the arrival comes. It asks more than is needed (a signal whose delivery is
    legal in every order could stay), which is the weaker premise that was open.
  - *"Can be finished", not "ends".* Fairness is not in the model (11), so a schedule
    that never gives a waiting thread its turn, or an oracle that answers "not yet" to a
    thread that asks in a loop, is a run that goes on for ever. What is said is that no
    state a run reaches is one the launch cannot end from. The answers of the oracle
    from there on are free, because the run has not asked for them yet; that is also
    what covers an oracle that is too short, and it is the statement of progress for a
    kernel that asks an `mbarrier` in a loop (10, question 4).
  - *What that does not say* (from a review). Not that the launch can be finished under
    the oracle it was given: a word that is no answer to the next question is not
    repaired by adding to it. And not that a device finishes: the schedule that ends the
    launch is one of the model, and a device may never take it (8.5, a return in a warp
    that diverged). A theorem of the form says that nothing goes wrong, that the result
    is right if the launch ends, and that the model does not exclude the end.
  - *What is asked of a launch* (`Trust.Begins`): `Machine.init` accepts it, so it is
    admissible and the module is one the model is for (`LModule.inScope`); and the
    variables the code names have storage (`Start.placesNamed`): those the kernel and
    the functions it reaches by name mention, not those of a function reached only
    through an address loaded from memory.
  - *For PTX*, `Instructions.Meets src m pre post` puts beside it that `m` is the
    checked module (`Instructions.checkModule`). The check is less than "valid PTX":
    the availability of some directives and the `debug` option of `.target` are not
    checked.
  - *Not in the form: explicit rounding.* A module that names a rounding mode
    everywhere has nothing to fuse; for another the launch lists what the assembler may
    have made of each instruction, the oracle says which on each execution, and a
    theorem about every launch and oracle is about every such choice.
  - *Not in the form: a condition on the oracle* (from a review). `pre` is about the
    launch and its memory. Where the model holds an answer to a bound (an approximate
    result; for the floating-point `mma.sync` a bound the launch lists), a theorem about
    every oracle is about the allowed answers. Where it takes any answer of the right
    width (the bits of a NaN), it is about more than the device does. A theorem
    that needs a bound the model does not hold the oracle to cannot be stated in the
    form; the bound has to become part of what the step allows. So it was done for
    `%smid` in the review of the core (11): the handler holds it below `%nsmid`.
- *One assumption about memory* (decided 2026-12-04): A1, for synchronized executions.
  A kernel that is race free and not synchronized, the counter of `atom.add`, has a
  theorem about the model, and no link to the device is claimed for it. An assumption
  for atomic operations can be added as a second one without a change to a definition.
- *What the form gives* (`Trust/Lemmas.lean`): the launch does not fail
  (`Runs.not_fails`), `post` holds wherever it ends (`Runs.post_of_ends`), and it can
  end (`Runs.ends`); a stronger precondition and a weaker postcondition; and for a
  launch of one thread, `Runs` from a run that ends under every oracle (`runs_of_sole`).
- *The kernels in the form* (2026-12-04): `Dot.runs` and `Exchange.runs`, each with its
  contract as `Given` and `Promised` (`Kernels/Dot/Trust.lean`,
  `Kernels/Exchange/Trust.lean`), both from the theorems that were there. They are not
  the same statements: the theorems that were there finish the launch under the oracle
  as it is, and `Dot.correct` has the oracle untouched at the end, which a postcondition
  on the machine cannot say. The counter is
  not put into it: its theorem says that the launch can end from the start, not from
  every state a run reaches, and its trace is not synchronized.
- *Not proved: `Trust.Traces` for either kernel*, so no kernel has `Instructions.Meets`
  yet. For the exchange it is the proof about every schedule that was open (9.4). For
  the dot product, one thread and no aligned instruction, there is nothing to order and
  nothing to compare; but that every memory operation of the trace is by the thread
  itself and none by an asynchronous copy is a fact about the programs of the
  instructions, as `Calm` is (8.5), and no theorem states it yet. Both are checked by
  evaluation on launches (`Tests/Kernels`). After the lock, by the rule of section 11:
  they add lemmas and change no definition.

The list. Each item is a named predicate where it can be one.

1. **`Synchronized trace`** (`Trace.Synchronized`, built 2026-12-02; 7.3): any two
   memory operations of different agents that overlap, at least one a store, are
   ordered by *happens-before*, computed from the trace: the order of an agent's own
   operations, the completion of a barrier, the initiation and the observed completion
   of an asynchronous copy, the phases of an `mbarrier`, the barrier of a cluster, and
   (2026-12-03) the Fence-SC order, the release and acquire patterns of strong loads
   and stores, and a strong write that is observed (7.3). Thread start and end are not
   edges; fewer edges make the premise harder to have.
   - *What the new edges ask of A1* (stated after a review). The Fence-SC order and
     which write a read observes are taken from the run of the model: the order of its
     trace, and the last write before the read. A statement about every schedule of
     the model covers the device only if every execution of the device is one of them
     with *its* Fence-SC order and *its* observations. That is part of what A1 assumes,
     under its premise `Synchronized` and not under race freedom: strong operations
     that are not ordered can behave as no interleaving does (the store-buffering
     example of 8.10.6 with `fence.acq_rel`, where both loads return zero). It is as
     unproved as the rest of A1.
   - *What the check is about* (stated after a review). The memories of the model: byte
     arrays that do not alias, one address for a byte. Two mappings of one allocation
     at different addresses would pass as disjoint; the model has none, and a launch
     whose host memory has them is outside it. Operations are in the generic proxy but for
     those of a tracked bulk copy, which are in the asynchronous proxy (7.3).
     Operations are compared by their bytes: a vector access is one operation for each
     element (8.2.4; one on all its bytes until 2026-12-03), and operations of different
     widths conflict when they share a byte.
   - *`RaceFree`* (`Trace.RaceFree`) is the spec's own notion (8.7.1): conflicting
     operations are ordered, or morally strong relative to each other: both strong, an
     atomic operation or a load or store that names a synchronization, each with a scope
     that includes the thread of the other, through the same proxy, on the same bytes. A synchronized trace is race free (`Trace.raceFree_of_synchronized`).
     The counter (`Kernels/Counter`) is race free and not synchronized; its theorem is
     about the model under every schedule and does not rest on A1.
   - *Asynchronous copies.* The model performs a copy when it is initiated (8.5). A1 is
     taken to include that, for a synchronized execution, what the threads load and the
     memory after the waits are as with a copy performed at any time the spec allows.
     It does not include the bytes of a destination before a wait has seen the copy
     complete.
   **Assumption A1**: for executions satisfying this, the spec's memory model (chapter 8)
   allows no outcome beyond the sequential ones, at any granularity of interleaving. The
   argument would go through the Coherence and Causality axioms (8.10.1, 8.10.6) and the
   reordering of race-free blocks; it is not proved. Race freedom in the spec's own sense is
   not enough, because conflicting strong operations are not a data race (8.7.1) yet may
   behave non-sequentially without `fence.sc`.
2. **Assembled without the optimizer** (decided 2026-11-29). The model is of a module
   assembled by `ptxas -O0`, and loaded as that binary. The CUDA driver assembles PTX
   text with the optimizer on, and so does `ptxas` by default; a statement of the model
   says nothing about such a binary.
   - *Why.* With its optimizer on, the assembler evaluates and rewrites instructions
     from what it knows of their operands, and the result is not always what the device
     computes at run time: an `add` of a constant merged into a following `add.sat`, a
     saturating sum replaced by a constant also for a NaN, two multiplications by
     constants combined, `add.rn` of two known operands rounded the wrong way at a tie
     (`docs/deviations.md`, D9 to D13). What the assembler knows of an operand is a
     data-flow fact a decoder does not see, so these cannot be carved out form by form,
     and the list is not known to be complete.
   - *What it gives.* With `ptxas -O0` the device agreed with the model on every random
     program tried (`lake exe instrfuzz`, which assembles that way by default), and
     nothing is fused: the assembler's choice (8.6) is 0 at every instruction.
   - *One exception so far* (2026-12-01, found by the same fuzzer). `add.sat.s32` of two
     constants, the first `-2^31`, does not give the limited sum with `ptxas -O0`, and
     does with the optimizer on (`docs/deviations.md`, D14). That form can be seen by a
     decoder, and is not defined. So "without the optimizer" does not mean "as the spec
     says" by itself; it is the assumption under which the differences found so far could
     be carved out form by form.
   - *What it costs.* The binary a proof is about is not the one the driver would make
     from the same text, and it is slower.
   - *Multiply-add fusion* stays in the model as what the spec allows an assembler to
     do (8.6). A module in which every floating-point instruction names its rounding
     mode (`Instructions.explicitRounding`) has nothing to fuse under any assembler that
     keeps to the spec.
3. **Admissible oracle**: the values the oracle supplies respect the spec's bounds.
4. **Target and version floor**: `LModule.inScope` (`Config.hasSemantics` of all the code of the module, and PTX 7.0 or later).
6. **Room for the calls**: the local memory of a thread has room for the frames of the
   calls the program makes, placed as the oracle says (8.5). If it has not, there is no
   answer that fits and the model has no behaviour for the program; the device would
   overflow its stack. So a statement "every behaviour of the program ..." is to be read
   together with "and an answer that fits exists at every call", which
   `Step.frameAnswers` gives when there is room.
5. **Storage for what the code names**: `Layout.placesNamed` for the static variables
   named by the kernel and the functions it can reach, `Frame.placesNamed` for the frame
   variables of every call, `Start.placesNamed` for both when a launch begins (7.2). Assumption: the assembler keeps every variable an
   instruction of the code names. A variable it drops has no storage on the device, and
   the core then asks nothing of it.

7. **Aligned instructions are reached alike** (`Uniform`; 2026-12-02, after a review of
   barriers). An aligned instruction (`mma.sync`, `bar.sync` and `barrier.sync.aligned`)
   is one that all threads of the warp, or of the CTA, execute, and "in conditionally
   executed code" only if all of them "evaluate the condition identically, otherwise
   behavior is undefined". The step finds the cases a state shows: threads at different
   aligned instructions, a thread that exited, and for an aligned collective
   instruction a guard that holds for one thread and fails for another on the same
   visit (8.5; an aligned barrier under a guard is not defined at all). It does not find threads
   that come to the same instruction by different ways, in different rounds of a loop
   for one, and gives such an execution a meaning where the spec gives none.
   - *What is assumed of an execution.* Every time an aligned instruction is executed,
     the threads that execute it together have evaluated alike every condition the
     instruction is executed under. For a kernel in which every thread executes the same
     aligned instructions in the same order, each the same number of times in each round
     of each loop, that holds.
   - *How it is to be discharged.* Unlike the items above it is a property of the model's
     own executions, so it can be proved and not only assumed: as a predicate on the
     trace of an execution, proved for each kernel, as `Synchronized` is.
   - *The predicate* (`Trace.Uniform`, 2026-12-02; 7.3). The threads a barrier completes
     for by an aligned instruction took the same way to it, the same instructions in
     the same order from the start of the launch; every thread of the CTA goes that way
     too (its way in the whole trace begins with it, or it is still on it and has not
     exited), whether the barrier completes for it then or not; and the threads of an
     aligned group took the same way. The second part was added after a review: with a
     thread count a barrier completes for some warps, and the first version did not ask
     anything of the others.
   - *Arrivals are compared too* (2026-12-04). At first the predicate spoke of the
     barriers that complete. A barrier that never completes had no event: with
     `bar.sync 0, 64` and one warp of two returned the trace was uniform while the
     launch could not end, and with `bar.arrive 0, 64` in a branch only one warp takes
     it was uniform in a launch that ends, where the spec gives the execution no
     meaning. Now the arrival of a thread by an aligned instruction is an event that
     says so (`Event.arrive`), and every thread of the CTA has to go the way the thread
     took to it. The comparison at a completion stays as it was.
   - *What it still does not say.* A trace is of a finite part of a run. A thread that
     is on the way to an aligned instruction and never comes to it, because it waits
     somewhere else for good, is on the way in every trace. So a theorem for the device
     needs, besides `Uniform`, that the launch can be continued to its end from every
     state it reaches, as `exchanges` has it.
   - *It is the strict form.* Threads that branch differently before an aligned
     instruction that none of the branches is a condition of are valid by the spec and
     not uniform. A guard is no branch: a thread whose guard fails takes its step at the
     instruction all the same. The exchange kernel, the one kernel with a theorem that
     has an aligned instruction, has no branch.
   - *The form that accepts such threads comes after the lock* (decided 2026-12-04), as
     a second predicate beside this one. How it is to be added, so that the review of
     the core can check that no definition has to change for it:
     - A *skeleton* of the code: a set of places of each function, with the aligned
       instructions in it and the branches they are executed under. The predicate
       compares the ways of the threads on the places of the skeleton only. With every
       place in the skeleton it is `Uniform`.
     - A check on the code that the skeleton has enough places: for a place outside it,
       every place its instruction can go to leads to the same next place of the
       skeleton. The next place is given with the skeleton and checked instruction by
       instruction, so the check needs no fixed point. A loop outside the skeleton that
       threads go round different numbers of times is accepted by it, which is what the
       spec allows: no aligned instruction is executed under its condition.
     - What it asks of the instructions: the places a form can go to. That is given
       beside the instruction set, as a function with a theorem that no program goes
       anywhere else, the way `arrives` is given for `Step.Orderly` (8.5). It is not a
       field of the plug-in interface.
     - A call into a function that has a place of the skeleton, and the return from
       it, are places of the skeleton.
     - What the places a form can go to have to include (from a review, 2026-12-04): the
       next instruction when a guard fails, the instruction itself when it is resumed
       in a later phase, the exit, every function an indirect call can reach, and the
       place in the caller a return goes to.
     - The check says which place of the skeleton is next *if one is reached*. A loop
       outside the skeleton may never leave; that the launch ends is asked beside the
       predicate, as it is now. And where a statement depends on the round of a loop,
       the branch of the loop has to be in the skeleton.
     Not built, and not tried on a kernel. A review found nothing in the events of
     `Trace`, the plug-in interface, `Step` or `Run` that would have to change for it.

8. **The launch is alone** (`docs/coverage.md`, decision 6; written down here on
   2026-12-04). The machine is one launch with the memory it starts with: no other grid
   runs while the launch does, no host thread touches its memory, and no cluster of the
   launch is cancelled before it starts.
9. **Room on the device** (from a review, 2026-12-04; see item 6). In the model a call
   or an `alloca` for which the local window has no room has no answer, and so no
   behaviour. That the stack of the device is as large as the model's window is not
   known, and is assumed where a kernel calls or allocates.

What A1 does not cover, said again because a postcondition can step outside it (from the
same review): the bytes of the destination of an asynchronous copy that no wait has seen
complete, at the end of a launch as well; and memory that the host has mapped at two
addresses.

Most of these are properties proved about a specific kernel or checked by inspection. What is
taken on faith is the link behind each one; the list of those links is at the head of
`Core/Trust/Basic.lean`.

### 9.2 `Logic`: what is derived

Status: begun (2026-11-27) with operands and single steps; the rules for runs are open.

Theorems only, so Lean checks all of it and it adds nothing to what must be trusted. It is
part of the core because it does not depend on any instruction and every law about an
instruction is stated with it.

- **What a law about an instruction looks like.** It is about the program of the form:
  from a state in which the operands have these values, the program has this behaviour,
  with the state afterwards given (`Interp.Behaves d id (exec f) s (.ok (c, s'))`). A
  program has at most one behaviour from a state, so one behaviour is all of them
  (`Interp.behaves_iff_of_behaves`): the law says that the program does not fail, what
  the result is, and that nothing else changed, since the state afterwards is written
  out. Where the oracle is asked, the law has the answer as a hypothesis.
- **Operands** (`Logic/Operand.lean`). `Interp.Reads d id t a s x`: thread `id` reads the
  operand `a` as the bits `x`. It covers a register, a component, a constant, `!p` and a
  special register the launch gives, so a law is stated once for all operand kinds.
  `Interp.Writes d id t a s` and `Interp.setDest id t a v s`: the destination can be
  written, and the state afterwards. Two rules carry a proof through a program:
  what follows a read behaves as it does with the value read, and what follows a write
  as it does from the state `setDest` gives (`Reads.behaves_bind`,
  `Writes.behaves_bind`). With them the laws of `mov` and `add` are three lines each
  (`Mov.behaves_exec`, `Add.behaves_exec`), and no proof unfolds the interpreter.
- **From a program to a step** (`Logic/Step.lean`). `Step.At m id s st d`: the thread is
  about to execute the statement. `Step.behaves_iff`: if the program of the statement
  behaves with a control result and that result applies to the thread, the step has
  exactly that outcome; `Step.behaves_next` for an instruction that goes on to the next
  one, and `Step.behaves_goNext_setDest` for one that sets a destination, with the
  outcome as the state `Step.goNext id (Interp.setDest ...)`. The guard is handled here once: under a guard that holds the instruction behaves
  as without it, and under one that does not hold it does nothing.
- **Operands are known before the step, and the program runs after its entry**
  (2026-11-27, after a review). A step first marks the CTA as started, and the program
  of the instruction runs from that state. Reading an operand and writing a destination
  commute with that entry (`Step.Enters`), so what is known of the operands in the state
  before the step is carried over (`Interp.Reads.enter`, `Interp.Writes.enter`,
  `Step.setDest_enter`), and a law about a step takes its hypotheses on the state
  before it. For registers this holds whichever thread enters. For memory it is stated
  for the thread that makes the access (`Interp.Loads.enter`, `Interp.Stores.enter`,
  `Step.storeAt_enter`), which is all the lift to a step needs: a thread sees the shared
  memory of its own CTA whether or not the CTA is marked. For the entry of a thread of
  another CTA the same is true of today's accesses and is deliberately not stated
  (2026-11-27, after a review): once accesses to the shared memory of the other CTAs of
  a cluster are defined, that entry makes memory reachable that was not
  (`Machine.sharedOwner?`), and a law that says otherwise would have to be withdrawn.
- **A question to the oracle** (`Logic/Oracle.lean`). A law about an instruction that
  asks has the answer as a hypothesis: what follows a question behaves as it does with
  the answer, from the state with that answer used up, if the answer is one the question
  permits; an answer it does not permit is no behaviour, so a law says nothing about
  it. Writing a destination does not look at the answers that are left.
- **The laws of `fma`** (`Instructions/Fma.lean`, bit-exact, without Mathlib). For a value
  that is not a NaN: the destination is set to the encoding of `Fma.value`, and the
  oracle is not asked; that the value has an encoding is a hypothesis here and a theorem
  in `PTXLean.Reals` (9.3). For a NaN: the destination is set to the next answer of the
  oracle, if that is a NaN of the type, and an answer that is not is no behaviour. Both
  come from the laws of `writeFloat` (`Instructions/Floats.lean`), which every
  floating-point instruction will use. Floating-point `add` with a rounding modifier
  (`Instructions/AddFloat.lean`, 2026-11-29) is the second: the same three laws, with
  the exact sum in place of the exact `a * b + c`. Mixed-precision `add`
  (`Instructions/AddMixed.lean`, 2026-11-29) is the third, and the first with operands
  of two types: its value is that of the single-precision `add` on the value of the
  16-bit operand, because every number of `.f16` and of `.bf16` is a single-precision
  number and the conversion changes nothing.
- **A packed type** (`Instructions/AddHalf.lean`, 2026-12-01; the pilot of the archetype).
  Half-precision `add` has the scalar types `.f16` and `.bf16` and the packed types
  `.f16x2` and `.bf16x2`. A packed value stays plain bits in a `.b32` register; the
  instruction takes its operands apart with `DataType.lane`, computes each element with
  the value function of the scalar instruction in the format of the element, and writes
  the results as one value (`writeFloats`, with `DataType.pack`). The core needed nothing
  new for this; what it needed was for fusion (8.6).
  - *One question for the instruction.* If no element is a NaN the encodings are written
    side by side and the oracle is not asked. Otherwise it is asked once, for the whole
    value, and what is asked fixes every element that is not a NaN (`fitsValues`): a NaN
    in one element does not make the other one free. So an instruction uses at most one
    answer, as every instruction so far. *Rejected: one question for each NaN element*,
    which makes the number of answers used depend on the data in more ways, for no gain.
  - *The laws* are those of `writeFloat` with a list of values in place of one: for
    results without a NaN the destination is set to `packed t ns`, whose element `i` is
    the encoding of value `i` (`lane_packed`); with a NaN it is set to the answer, if
    every element of the answer is a result for its value. For the scalar types the
    value written is the one encoding (`AddHalf.packed_f16`, `packed_bf16`).
  - *On the device* (RTX 5090, `ptxas -O0`): 2,800 records with independent elements,
    42,000 element results, agree with the model in every bit
    (`Tests/Instructions/AddHalfGpu.lean`); 484 of the records have a NaN in exactly one
    element of the `.f16x2` result. A NaN of the device is `0x7fff` in both formats, which
    the model does not say. The scalar instruction gives the bits of an element of the
    packed one.
  - *A value for each element, or nothing is written* (after review). `writeFloats` stops
    the program if the values are not as many as the type has elements. Without the test
    a list that is too short was written with zeros in the missing elements, or asked the
    oracle for them. `AddHalf` always gives the right number (`length_values`,
    `length_fused`); the test is for the instructions that use the helper next.
  - *The instruction is a feature of its own* (after review). Half-precision `add`
    "requires `sm_53` or higher", and a register of type `.f16` does not: the type as a
    feature is not enough. The `.f16` and `.f16x2` forms name
    `Instructions.halfFeature`, the one feature `ptxas` has for half-precision arithmetic
    and comparison; the `.bf16` forms name `add.bf16` and `add.bf16x2` (PTX 7.8, `sm_90`).
  - *Half-precision `mul`* (`Instructions/MulHalf.lean`, 2026-12-01) is the second
    instruction of a packed type, and the one that leaves exact products in the elements:
    its values are those of the single-precision `mul` in each element, written with
    `writeFloats`, and without `.rn` and `.sat` the destination holds the exact product
    of each element under the mark of the type (`MulHalf.kept`, `usable_kept`). 42,000
    element results of the device agree with the model
    (`Tests/Instructions/MulHalfGpu.lean`).
  - *Fusion in a packed type, end to end* (`Tests/Instructions/MulHalf.lean`). 22 kernels
    with a half-precision `mul` and `add` are run under each of the three choices of the
    assembler. Under choice 0 the model has what the device gives with `ptxas -O0`, and
    under the choice for the side of the product what it gives with the optimizer on, in
    both elements and for both formats, with different operands in the two elements
    (`scripts/probes/fusion-packed.py`): through a `mov.b32`; not with `.rn`
    on either instruction, with `.sat` on the `mul`, or with `.ftz` on one of the two
    only; with `.ftz` on both, the exact product is used where `mul.ftz` alone gives
    zero; of two products the device takes the left one, which is choice 1; and the
    products of one type are not used by an `add` of another type of the same width.
  - *Not done:* the laws as steps of a thread (`Instructions/Steps.lean`), an application
    of the laws to a kernel, and a bound over the reals for an element.
- **An approximate result** (`Instructions/Floats.lean`, `Instructions/Rcp.lean`,
  2026-11-29). Where the spec bounds the error of an instruction and does not give its
  result ("the maximum ulp error is 1"), the instruction has a set of results, and the
  oracle chooses one: `writeAmong` asks for an encoding whose value a test allows, the
  same mechanism as for a NaN result. So the instruction has no value function; it has
  the test, `Rcp.allowed`, and a statement about a program with such an instruction is
  about every allowed result. The laws are those of a NaN result with the test in place
  of "is a NaN": the destination is set to the answer if it is allowed, and an answer
  that is not allowed is no behaviour. The instruction always asks, also where one
  result is allowed.
  - *Which unit.* The spec does not say whether the unit in the last place is the one at
    the exact value or the one at the result. `withinUlps` takes the larger, which allows
    more, so a statement proved for every allowed result holds under either reading. An
    infinity counts as the power of two above the largest number, and a zero or an
    infinity has the sign of the exact value.
  - *No device function.* An RTX 5090 gives the correctly rounded reciprocal for about
    87 of 100 operands and a neighbour for the others; another device may differ. The
    model has the set of the spec only. The device is tested for membership: on every
    one of the 2^32 operands outside Lean (`scripts/probes/rcp-exhaustive.c`), and on a
    sample with the model's own test (`Tests/Instructions/RcpGpu.lean`).
  - *The harness replays the device.* The model cannot predict an approximate result, so
    `instrfuzz` runs the device first: its module logs every approximate result as it is
    computed, and the model is run with the log as the answers of the oracle, each tested
    against `Rcp.allowed`. Everything else stays compared bit for bit.
- **Control flow** (2026-11-27). The laws of `bra` and `ret` are about the control result
  only; what they do to a thread is in the lifts: `Step.behaves_goTo` for a jump to a
  position the function has, `Step.behaves_halted` for a `ret` in a kernel. The guard is
  two conditions on the state before the step, `Step.GuardHolds` (no guard, or one that
  holds) and `Step.GuardFails`: under the first a statement behaves as the program of its
  form, under the second the step does nothing and the thread goes on
  (`Step.behaves_skipped`), whatever the instruction. So a conditional branch is the law
  of `bra` under one or the other. Both are inductive predicates and not functions that
  match on the guard, so that using them on a concrete machine does not make Lean
  evaluate the machine.
- **Two results.** `setp` writes two destinations; a destination that can be written can
  still be written after another one was set (`Writes.after_setDest`), so its law takes
  both conditions on the state before.
- **Memory** (`Logic/Memory.lean`, 2026-11-27). `Interp.Loads d id acc t addr s v`: the
  thread loads the value `v` from the address. `Interp.Stores d id acc t addr s` and
  `Interp.storeAt id acc t addr v s`: the store is possible, and the state afterwards.
  Each has a lemma that gives it from the memory the thread has (`loads_of_mem`,
  `stores_of_mem`), and the rule that carries a proof past it. The address operand of
  the memory instructions has its own notion in the instruction library,
  `Addr.EvalsTo`, for a variable with an offset and for a register. The laws of `ld` and
  `st` are then three lines each. The handler needed no change. `storeAt` makes the
  checks of the handler (2026-11-27, after a review): it is the state after the store
  when the store ends, and the state as it was when the handler stops, for instance for
  an access that leaves the variable it names (`run_store_eq`). A first version skipped
  that check and changed the neighbouring variable.
- **Stores of bytes** (2026-11-28). The state after a store and the facts about it are
  defined and proved once for a store of bytes (`Interp.storeBytesAt`,
  `run_storeBytes_eq`, `run_storeBytes_of_mem`); `storeAt` for one value and
  `storeVecAt` for a vector are that with the bytes of the value or of the vector
  (`Sem.pack`), and `Stores` and `StoresVec` say that the store ends. For a vector store
  the sources are read first, as a list (`Interp.ReadsAll`, an inductive predicate of
  the core's own).
- **Vectors** (2026-11-28). `Interp.LoadsVec d id acc t n addr s vs`: the thread loads the
  `n` values `vs` of type `t` as one vector, with `loadsVec_of_mem` from the memory.
  `Interp.setDests`: the state with several destinations set, one for one;
  destinations that can each be written can be written one after the other
  (`behaves_writeAll`, from `Writes.after_setDest`). The law of the vector `ld` is the
  scalar one with these two in place of `Loads` and `setDest`, and the lift to a step
  is `Step.behaves_goNext_setDests`.
- **Calls and returns** (`Logic/Call.lean`, 2026-11-27). The law of `call` is short: its
  program asks the kernel for a call of the function it names, or of the function whose
  address its register holds and which it can reach (`Call.behaves_exec`,
  `Call.behaves_exec_indirect`). What the step does is the kernel's, and is said once:
  `Step.behaves_call` and `Step.behaves_ret` give the one outcome of the step, the
  thread as `Step.call` or `Step.ret` leaves it; for a call the answers of the oracle
  that are left belong to the outcome. When the kernel makes a call is stated as an
  equivalence in two halves (`Step.call_eq`, `Step.call_ok`): the thread is in a call,
  the function has a body, the call matches it, the arguments can be read, the oracle's
  answer is the regions of the frame variables, they can be allocated, and the
  parameters can be written. Each condition is a run equation of one part of the kernel,
  which were given names for this (`argValues`, `setParams`, `setDests`); `Step.ret_eq`
  and `Step.ret_ok` are the same for a return. Where the thread is afterwards holds
  without looking at values: after a call in a new frame at the first instruction of
  the function, above the unchanged frame of the caller (`Step.call_frames`,
  `Step.at_callee`); after a return at the instruction after the `call`
  (`Step.ret_frames`, `Step.at_return`). Both rest on `Step.SameCall`: passing values
  changes registers and local memory of a thread and nothing else, and a thread that
  has ended is in the same call only as one that has ended. For registers: after a call
  a register parameter holds the value passed for it, if no later parameter is a
  register with the same number (`Step.call_readReg`, `Step.call_readReg_reg`); the
  condition is needed, because the kernel takes any list of parameters and with one
  register twice the last value stays. After a return the thread is written out
  (`Step.ret_reg`, `Step.ret_none`). A first version (before a review on 2026-11-28)
  only said that the kernel writes a register parameter and then the others, which is
  not yet what the register holds afterwards, and its `SameCall` held between an ended
  thread and a thread with one call. Not yet: what a `.param` variable holds afterwards as a load sees
  it, and the statement from a call to its return, which is about several steps.
- **A weakest-precondition calculus was considered and not built.** The two rules above
  are what it would give for operand access, and a law with the state afterwards written
  out already says what did not change. Whether more is needed shows with memory, with
  instructions that ask the oracle, and with runs.
- **Assertions are Lean predicates on the state.** There is no assertion language.
- **What is still known after a step** (`Logic/After.lean`, `Instructions/Steps.lean`,
  2026-11-30). A law gives the state afterwards written out, which is enough for one
  step and not for the body of a loop: after each step a proof needs to know again where
  the thread is, what its registers hold, and that memory is as it was.
  - *What is carried along is the frame.* `Step.InCall s id fr rest`: thread `id` is
    executing a call whose frame is `fr`, with `rest` the frames of its callers. Position
    and registers are read off the frame, with the laws on frames that existed
    (`Frame.readReg_writeReg_same`, `Frame.readReg_writeReg_of_ne`) and the new ones for
    going to another instruction. From it come the hypotheses of the laws: the thread is
    at the instruction at the position of the frame (`InCall.at`), a register reads as
    the frame has it and can be written, a guard on a predicate register holds or fails.
  - *What a step leaves as it was* is `Step.Kept id s s'`: global, constant and
    parameter memory, the shared memory of every CTA, the launch record, the answers of
    the oracle, and every other thread. It is reflexive and transitive, so it goes along
    a run, and a thread that was the only one that could run still is (`Kept.sole`).
  - *The steps.* For a program that behaves in a given way: a register is set and the
    thread goes on (`InCall.step_setDest`); nothing changes and it goes on, or its guard
    skips it (`step_next`, `step_skip`); it jumps (`step_jump`); a `ret` in a kernel ends
    the thread (`step_ret`). Each says that the step is a behaviour, gives the frame
    afterwards, and gives `Kept`. `Instructions/Steps.lean` puts the laws of `mov`,
    integer `add`, `setp`, `bra` and `ret` in that form.
  - *No calculus.* There are no triples and no rule for loops. A loop is an induction on
    what is left of it, with a statement about frames as the hypothesis, and
    `Run.Reaches.trans` (8.6) puts the stretches together.
  - *Checked* (`Tests/Instructions/Loop.lean`): a kernel that adds up the numbers below
    1000. From a state that is only described (the thread is in a call of the kernel at
    the head of the loop, three registers hold `n`, `i` and `a`, with `n` any number),
    `5 (n - i) + 2` steps reach the end of the loop with the sum in the register and
    what `Step.Kept` lists kept. With the three steps before and the return: the launch ends
    after 5006 steps, proved without a step being evaluated. The step function agrees
    on the first rounds (in the build) and on the whole launch (evaluated once,
    2026-11-30: position 8 and the sum 499500 after 5005 steps, every thread exited after
    5006).
  - *Memory in a launch* (`Logic/Launch.lean`, `Memory/Regions.lean`, 2026-11-30). The
    laws of loads and stores ask where an access is located; a statement about a kernel
    says that memory holds values and that the launch got arguments. In between:
    `Step.GlobalApart` (no region of global memory meets a window, at the start and after
    steps that keep global memory), under which a load that `Mem.load` allows on global
    memory is a load of that value and a store that `Mem.store` allows ends
    (`InCall.loads_global`, `InCall.stores_global`); a step that stores to global memory
    gives the frame one further, global memory as the memory with the value stored, and
    `Kept` from the state with that memory (`InCall.step_store_global`); a kernel
    parameter is in parameter memory at its place and loads as the bytes of its argument
    (`InCall.addr?_param`, `InCall.loads_param`). About the start: every thread is in
    one call of the kernel with regions that fit it (`inCall_init`), parameter memory is
    the regions of the arguments (`Machine.param_init`, `Start.paramRegions_get`), and a
    place has the size and alignment of its declaration (`Launch.paramsOk_get`).
    `Instructions/Steps.lean` has `ld`, `ld` of a kernel parameter, `fma` with a result
    that is not a NaN, and `st` to global memory as steps.
  - *Not yet:* what a load gives after a store, at the level of steps (the memory laws
    `Mem.load_store_same` and `Mem.load_store_disjoint` say it of the memory, and the
    first kernel stores once, after its last load); accesses to the other state spaces
    and through generic addresses; a NaN result and the other floating-point instructions
    as steps; a write to a component of a vector register, or by an instruction with two
    results; the local memory and the carry flag of the thread, which `InCall` does not
    mention; calls.
- **Open:** laws for reads the oracle answers; laws that say when a step is undefined.

### 9.3 `PTXLean.Reals`: values over the reals

Status: begun (2026-11-27). Outside the core, and the only library that uses Mathlib.

A value of the core is a rational number, and so is the exact result of an addition, a
multiplication or an `fma`. So what rounding does to a value is a statement about
rationals, and it is proved for rationals. Statements about programs are over the reals,
because that is where analysis is, and the real functions the spec bounds an
approximation against (`sqrt`, `ex2`, `sin`) have no rational values. So each statement
is given a second time for the real number a value stands for.

- **The real view** is partial: `FVal.toReal?` gives the real number of a finite value
  and of a zero, and nothing for an infinity or a NaN. A theorem then says: if the exact
  result is in the range of the format, the result is a number, and so far from it. The
  extended reals were considered and left out: they would complicate every bound.
- **Rounding** (`Reals/Round.lean`), for every format and rounding mode, and an exact
  value whose magnitude is at most the largest finite number. The result is a number.
  Its distance from the exact value is at most half a unit in the last place to nearest
  and one unit otherwise. In terms of the exact value `q`, the distance is at most
  `relErr * |q|` or at most `absErr`, whichever is larger, and at most `relErr * |q|`
  when `q` is not below the smallest normal number; as an equation, the result is
  `q * (1 + δ) + η` with `|δ| ≤ relErr`, `|η| ≤ absErr` and one of the two zero. For
  single precision to nearest the two constants are `2^-24` and `2^-150`, for double
  precision `2^-53` and `2^-1075`. `.rm` does not go above the exact value, `.rp` not
  below, `.rz` not away from zero.
- **How it is proved.** `roundRat` computes a number of units and multiplies by the unit.
  `FloatFormat.roundValue` is that product as a function on rationals, and the distance
  follows from the choice between the two neighbouring multiples
  (`RoundingMode.pick`). That the result is no infinity needs that the largest finite
  number is a multiple of the unit at every smaller magnitude; this holds for every
  format the core can describe, so the theorems have no condition on the format.
- **A rounded result is a number of the format** (`Reals/Encode.lean`, 2026-11-27). The
  value `round` returns has an encoding, for every exact value that is not a NaN and
  every rounding mode, also beyond the largest finite number; and decoding the encoding
  of a value gives the value back, zeros with their sign. Both are for a format laid out
  like the IEEE 754 ones (`FloatFormat.Ieee`: a sign, subnormal numbers, infinities, an
  exponent field of at least two bits), which `.f16`, `.bf16`, `.f32` and `.f64` are.
  **A condition on the format is needed** (noted in a review): the rounding theorems
  hold for every format, but a result need not have an encoding. `.ue8m0` has no zero,
  and `2^-129` rounded toward zero in it is a zero. For the instructions: the rounding
  step with `.ftz` or without and `.sat` keep this, so the value of `fma` is a NaN or
  has an encoding for all operands and forms, `writeFloat` does not stop on it, and what
  a later instruction decodes from the destination is the value the bounds are about.
- **Not proved yet:** that no number of the format lies between the result and the exact
  value; that rounding is monotone and leaves a number of the format unchanged; anything
  beyond the largest finite number (to nearest the result is still the largest finite
  number up to half a unit beyond it).
- **What the instructions do around rounding** (`Reals/Floats.lean`), on numbers. The
  exact product, sum and `x * y + z` of numbers is that number. An input with `.ftz` is
  zero if it is below the smallest normal number and unchanged otherwise. A result with
  `.ftz` is stated twice (2026-11-27, after a review). Exactly: it is zero if
  `flushes fmt m q` holds for the exact value `q`, and the rounded value otherwise, where
  `flushes` is the test the instruction makes (8.3), on rationals: `q` rounded to the
  precision of the format without a lower bound on the exponent is not zero and below
  the smallest normal number. And as far as an error bound needs it: it is zero and `q`
  is below the smallest normal number, or it is the rounded value. The second follows
  from the first and does not fix the result; an instruction that never flushed would
  satisfy it. A `q` that is not below the smallest normal number is never flushed, for
  every format. `.sat` clamps to the range from 0 to 1, and clamping does not move two
  numbers apart.
- **The value of `fma`** (`Reals/Fma.lean`), for operands that are numbers `x`, `y`, `z`.
  Plain: the value is `x * y + z` rounded, so the rounding theorem applies as it is; the
  condition is that `x * y + z` is not beyond the largest finite number. With `.ftz`:
  the value is close to `x * y + z` of the flushed inputs, within the relative error
  or within the smallest normal number (`2^-126` for `.f32`, where the plain bound has
  `2^-150`); flushing the inputs moves the exact result by at most the smallest normal
  number times `|x| + |y| + 1`, and not at all if no input is subnormal. With `.sat`:
  the value is a number from 0 to 1 for all operands, and as close to the clamped
  `x * y + z` as the plain value is to `x * y + z`. Each is given for rationals and for
  reals, and for `fma.rn.f32` and `fma.rn.f64` with the constants written out.
- **An executed `fma`** (`Reals/Fma.lean`, 2026-11-27). `ReadsNum d id t a s fmt x`: the
  thread reads the operand `a` as bits that stand for the number `x`. The law of the
  program over the reals (`behaves_exec_real`, and with `.ftz` and with `.sat`): if the
  sources read as the numbers `x`, `y`, `z` and the destination can be written, the
  program has one behaviour, and in it the destination holds a number within the bound.
  It is the bit-exact law (9.2) put together with the bound on the value and with the
  encoding theorem, which removes the hypothesis that the value has an encoding. The law
  of one step (`step_real`; `f32_rn_step` and `f64_rn_step` with the constants): the
  step has exactly one outcome, which is the state with the destination set and the
  thread at the next instruction, so that what else is unchanged can be read from it.
- **Not yet:** the step-level laws with `.ftz`, `.sat` or a guard; an application of the
  step law to a linked program, which needs a place for tests that use Mathlib; that a
  later instruction reads the destination as the number it holds.
- The first use on a kernel is the dot product (9.4), through the value of `fma` and not
  through the laws of steps.
- **Results that are not rational: computed enclosures** (2026-12-08, decided with the
  user). The spec bounds `ex2`, `tanh`, `lg2`, `sin` and `cos` against a real function
  whose values are not rational, and the instruction library has no real numbers. Such an
  instruction computes, in exact integer arithmetic, a narrow rational interval that
  contains the exact value (`PTXLean/Instructions/Enclosure.lean`, written by the unit of
  `ex2`; a later unit of the group extends it), and allows a result if it is within the
  bound of the spec of some point of the interval. Where the interval is not a point this
  allows slightly more than the spec, the safe side. The other way was considered and not
  taken: the instruction allows what is near "some value" that is not computed, and the
  bound is a hypothesis in this library. The enclosure keeps what every unit has: the
  model can be evaluated, recorded device results are checked by the kernel, and the
  random programs test a device result for membership. **Owed here:** the proof that an
  enclosure contains the real value (`Enclosure.lean` states it for each function); until
  it is there, the enclosures are checked against high-precision references in the tests
  and probes, and a theorem over the reals about such an instruction has that containment
  as a hypothesis. `sqrt` and `rsqrt` need none of this: their bounds are rewritten
  exactly with squares.

### 9.4 `Kernels`: theorems about programs

Status: begun (2026-11-30). Three kernels: one of one thread, with its statement, the
proof of it, and the bound against the exact result; one of every thread of a launch,
with a theorem about every schedule (2026-12-02); and one with a barrier, with a theorem
about every schedule that includes that every behaviour can be continued to the end
(2026-12-02).

A kernel with a theorem about it is neither core nor instruction nor test. Each has a
directory in `Kernels/`, outside `PTXLean/` and free of Mathlib (2.1).

**One module for the proof and for the device.** A kernel is defined once, as a syntax
tree (`Kernels/Syntax.lean` has short names for its parts). That value is linked for the
theorems and printed for the assembler (`PTX.Print.module`), so the text that is run
cannot drift from the kernel that is proved; no copy is kept as text.

**The module is the checked module** (2026-12-02, after a review). Linking asks nothing
of versions and targets: a module with `szext` under PTX 7.0 links, and a machine starts
on it. So each kernel has two theorems beside its linked module: `valid`, that the
module passes the check of the instruction library with the feature table
(`Instructions.checkModule`), and `checked`, that what the check returns is the module
its theorems are about (from `link_of_check`: the check adds conditions and does not
change what is linked). An edit of a kernel that makes it invalid PTX for its version
and target stops the build.

**The statement before the proof.** What is to be proved about a kernel is a definition
(a `Prop`), written and checked by Lean before the lemmas for it exist; the proof is
later a theorem of that type. So the statement is not shaped by what turned out to be
easy to prove, and the repository has no `sorry`. Until the proof exists the statement is
tried in two ways: on launches that can be evaluated (`Tests/Kernels`), where what it
asks for holds and the run ends in the state it gives; and against the device on random
inputs.

**The dot product, one thread** (`Kernels/Dot`).

- *The kernel* (`Dot.module`): a loop over two arrays of `n` single-precision numbers
  that adds up the products with `fma.rn.f32` from `+0`, keeps the sum in a register and
  stores it once at the end. Seventeen instructions, `.version 7.0`, `.target sm_80`; a
  launch takes `9 n + 10` steps.
- *What it is compared with* (`Dot.ref`): the same sum as a function of two lists of
  bits, with no mention of the kernel. It has no value if a sum on the way is a NaN.
- *The statement* (`Dot.Correct`). Given: a launch with one thread, in any layout, with
  any values of the environment and any oracle; the arguments `x`, `y`, `out`, `n`;
  global memory at the start holds `n` words at `x` and at `y` where loads can read them
  (`Dot.words?`: allocated, at a multiple of four); `Dot.ref` of them has a value; the
  value can be stored at `out` (`Mem.store` on the memory of the start). Then the launch
  ends (`Run.Ends`), global memory is the memory of the start with the value stored at
  `out`, constant memory is as it was, and no answer of the oracle was used. With the
  laws for one thread (8.6) that is all the launch can do.
- *What is not asked.* That the three ranges are apart: the kernel stores after the last
  load, so the output cell may be one of the elements, and the sum is that of the values
  at the start. That the addresses do not wrap around: memory at the start lies below
  `2^64` (`Start.memOk`).
- *A NaN* is left to a statement of its own: the oracle chooses its bits, so the cell
  holds some NaN, and it is the first statement that follows the answers of the oracle
  through a loop. The bound over the reals has a condition on the range that excludes
  it.
- *Checked.* `Tests/Kernels/Dot.lean`, evaluated: three elements, one and none; the
  output cell on an element; both arrays the same; another layout, with three
  allocations far apart, one read-only, and the parameters elsewhere in their window;
  what the model does where the statement asks for something that is missing (a
  misaligned array, elements that are not allocated, a cell that is not allocated or not
  writable: undefined behaviour); a NaN on the way. `lake exe dotcheck`: the printed
  module assembled by `ptxas -O0` and run on an RTX 5090, with the buffer afterwards
  compared with the model's and the output cell with `Dot.ref`
  (`scripts/probes/kernelrun.c` launches a kernel with several arguments). 2026-11-30:
  309 cases with 14,721 elements, nine of them with a NaN, no difference; 49 more with
  the optimizer on, none. The
  inputs tell rounding modes apart: with `fma.rz` in place of `fma.rn` the device gives
  another sum in 19 of 20 cases of twenty ordinary numbers.
- *The proof* (`Dot.correct : Dot.Correct`, `Kernels/Dot/Proof.lean`, 2026-11-30). The
  statement is proved as it was written; it did not have to change. The proof follows
  the thread: what the launch gives (`start`: the frame, the places of the four
  parameters and parameter memory, from `Machine.init`), six steps before the loop, the
  loop by induction on the elements left with one round of nine steps as the step of the
  induction, and the store and the return. What is carried is the frame (`Inv`: position
  and the six registers that live across a round), `Step.GlobalApart`, and `Step.Kept`.
  A launch with `n` elements takes `9 n + 10` steps, as counted by `Run.Reaches`. No
  step is evaluated; the only evaluation is of closed facts about the kernel (which form
  each of the seventeen instructions decodes to, its registers and parameters). It
  depends on `propext`, `Classical.choice` and `Quot.sound` and on no other axiom.
  `Dot.correct_all`: under the same conditions every way the launch ends is that one,
  and no behaviour of it fails. In `Tests/Kernels/Dot.lean` the theorem is applied to
  the launch of three elements.
- *The bound over the reals* (`Kernels/Reals/Dot.lean`, 2026-11-30). With `u = 2^-24`:
  for `n` pairs of numbers (finite or zero), if
  `(1 + u)^n (Σ |x_i y_i| + 2^-126) ≤ 2^128 - 2^104`, then `Dot.ref` has a value, it
  stands for a number `r`, and `|r - Σ x_i y_i| ≤ ((1 + u)^n - 1) (Σ |x_i y_i| + 2^-126)`
  (`Dot.ref_bound`); for `n u < 1` the factor is at most `n u / (1 - n u)`
  (`Dot.ref_bound_gamma`).
  - The condition is on the inputs and says that no sum on the way can overflow. So it
    also gives what `Dot.Correct` had to ask for, that no sum is a NaN, and that every
    sum has an encoding, which the theorem about the bits could not show without the
    reals.
  - The bound is in terms of `Σ |x_i y_i|`, not of the result, which cancellation can
    make zero. `2^-126` covers sums so small that they are rounded to a multiple of
    `2^-149`: `2^-150` each, which is `u 2^-126`.
  - It is a statement about the function `Dot.ref` alone, by induction on the pairs left
    for any sum so far (`Dot.fold_bound`), from the error of the value of one `fma`
    (`Fma.f32_rn`) and that the value is read back as it was written (`Fma.f32_decode`).
    No step of a machine is in it; the laws of steps over the reals (9.3) were not
    needed, because the theorem about the bits had already reduced the kernel to
    `Dot.ref`.
  - `Dot.correct_real` puts the two together: for a launch as in `Dot.Correct`, with
    arrays of numbers that meet the condition and an output cell that can be stored to,
    the launch ends, the cell holds bits that stand for a number `r`, global memory is
    otherwise as it was, and `r` is within the bound of the exact dot product of the
    numbers in the arrays at the start. It depends on `propext`, `Classical.choice` and
    `Quot.sound` only.
  - On the arrays of the tests (three elements) the error is 24 % of the bound
    (computed once with rationals).
- *Open.* The statement for a NaN on the way, and for arrays with an infinity in them.
  The kernel with `mul` and `add` without rounding modifiers, and the kernel on many
  threads (`TODO.md`).

**A counter, every thread of a launch** (`Kernels/Counter`, 2026-12-02). Five
instructions: load the address of a word from the parameter, read `%tid.x`, add one, add
the result to the word with `atom.global.add.u32`, return. `Counter.counts` is the
theorem of 8.5 from the launch: for any grid and block and any layout, no behaviour fails
under any schedule, the word holds the start value plus the sum of what the threads add
whenever all have exited, and some schedule ends. It is stated directly as a theorem and
not first as a definition: the statement is the one `counter` had
(`Tests/Instructions/AtomLaw.lean`), with the launch in place of the prepared state.
`Tests/Kernels/Counter.lean` runs launches of 1, 6 and 64 threads under several
schedules and applies the theorem to one. The module, printed (`PTX.Print.module`) and
assembled with `ptxas -O0`, was run once by hand on an RTX 5090 (2026-12-02): from 7, 16
CTAs of 64 threads gave 33287 and one CTA of 1024 threads gave 524807, the sums. Not
done: a harness that does this, as `dotcheck` does for the dot product; the hand-written
kernel of `scripts/probes/atom.py`, which is run with the other probes, has the same five
instructions and two more that store what each thread got back.

**Neighbours across a barrier** (`Kernels/Exchange`, 2026-12-02).

- *The kernel* (`Exchange.module`, eleven instructions): the buffer is a row of records
  of two words, one for each thread of the block and one more. Thread `t` computes the
  address of its record from `%tid.x` (`cvt.u64.u32` and three doublings), writes
  `8 * t` to its first word, waits at `bar.sync 0`, reads the first word of record
  `t + 1`, and writes what it read to its second word. No two threads write the same
  word; the only word one thread writes and another reads is written before the barrier
  and read after it.
- *The theorem* (`Exchange.exchanges`). For every launch of one CTA that is a row of `n`
  threads, with a buffer whose record words can be stored to and whose word behind the
  records holds `x`: no behaviour fails, whatever the schedule; when all threads have
  exited, every record holds what its thread gave and what the next thread gave (`x`
  for the last); and every behaviour can be continued to one after which all threads
  have exited. The last is more than the counter has (there, that some schedule ends):
  no schedule leads to a state from which the launch cannot end.
- *The proof* is an invariant in two phases (`Inv`, `PhaseA`, `PhaseB`). Before the
  barrier completes every thread is on its way to it or waits at it, with how far it
  has come and what its registers hold (`Pre`); after it, every thread is on its way
  from it or has exited (`Post`). A step of an ordinary instruction is the step of its
  thread (`Step.takes_of_at`) with the law of the instruction, and leaves the rest as
  it was (`Moved`, which also says which word it stored to). A thread that waits has no
  step while another has not arrived (`Step.not_ready_of_fresh`), and when all wait the
  step named by any of them completes the barrier (`Step.takes_release`). Progress is
  by running each thread to the barrier, completing it, and running each to its end.
- *Hypotheses.* The block is `⟨n, 1, 1⟩`, so that `%tid.x` is the number of the thread;
  `n ≤ 2^32`; and the records and the word behind them end below `2^64`. A review
  noted that the first follows from the limits of a launch and the second reserves four
  bytes behind the last access; both are kept as they are.
- *Checked*: launches of one and three threads in the model under schedules, the
  kernel without the barrier (another result under one schedule), and the theorem
  applied to a launch (`Tests/Kernels/Exchange.lean`); the kernel as printed from the
  module on an RTX 5090 with 3, 64, 100 and 1024 threads, twenty launches each
  (`scripts/probes/bar.py`, `neighbours`).
- *Not proved:* `Trace.Synchronized` and `Trace.Uniform` of its traces for every
  schedule (they are checked for the schedules of the tests); a kernel that uses the
  barrier twice; the same on shared memory, which needs the address of a variable in a
  register (`mov` of a name is not defined).

## 10. Open questions

1. **The effect set.** The list of section 8.2 has unplaced items. The split between
   primitives and helpers is decided for operands (helpers in the core) and to be confirmed
   by the pilot.
2. **Readiness conditions.** Waiting is a readiness condition per phase (decided); its form,
   presumably a read-only program, is not fixed.
3. **Collective instructions.** Decided (2026-12-01): two programs per thread, an offer and
   an accept, joined by the kernel in one step of the group (8.3, 8.5).
4. **Completion of in-flight operations.** Whether the kernel defines what completing each
   kind of record does, or the instruction definition supplies a completion program.
   For `cp.async` neither (2026-12-02): the copy is performed when it is initiated, and
   that it is in flight is a matter of the trace (8.5). That does not carry to completion
   through an `mbarrier`: a wait there answers no while an operation is in flight, and
   the device does (`scripts/probes/mbarrier.py --timing`). Decided (2026-12-02, with a
   review): the object keeps the signals that are pending, and before each operation on
   the object the oracle says which of them have been delivered, in which order; the
   kernel checks that each is one that is pending, and computes the phase and the answer
   of a wait itself. Nothing but an operation on the object can see its state, so this
   has the runs a delivery at any time has; that is to be a theorem about the object
   alone, against a relation that delivers one signal at a time, and not an assumption.
   The data of a copy is performed when it is initiated, as for `cp.async`, with the
   order in the trace. Built (8.2): the object, the operations of a thread, the signals
   of `cp.async.bulk` with their delivery, and the theorem about one object
   (`Mbar.anytime_eq`), which says the operations get the same answers; it is not a
   statement about the runs of the machine.
5. **Interpreters and how they relate.** Decided: one handler, a function of the machine and
   an oracle; the relational reading is "for some oracle" (8.1); the record of a run comes
   from `Prog.log` with that handler, and what the oracle must respect is stated on it
   (8.4). The events of `Trace` are read off that record (7.3; decided 2026-11-25).
6. **What the kernel guarantees.** The step-level theorems that instruction proofs rely on,
   and the proof calculus. The first are there for one program of one thread (8.4); those
   for a step and a run, and the calculus, are open.
7. **Trusted base.** A precise statement of what has to be trusted: Lean, the core
   definitions, the instruction definitions and the syntax tree as input; the parser is only tested.
8. **`Synchronized` and atomics.** In its strict form the predicate excludes concurrent
   `atom`/`red` updates to one location, which the Atomicity axiom (8.10.3) allows. Relaxing
   it needs a further argument. The accesses of an `atom` carry a mark for that
   (`Access.atomic`, 8.2), and the theorem about a counter (8.5) is stated of all schedules
   without the predicate; what the predicate says of such accesses is to be decided with
   `Trace`. Proposed for then (2026-12-02, after a review): two predicates and not one
   with an exemption. `Synchronized` stays as assumption A1 has it, every conflicting pair
   ordered by happens-before, atomics included; `RaceFree` is the spec's weaker notion,
   in which morally strong operations do not race, and it is what a kernel such as the
   counter can be proved to have. That a counter of atomics behaves sequentially is then
   argued for that case, not obtained by weakening the premise of A1. Built so
   (2026-12-02): `Trace.Synchronized` and `Trace.RaceFree` (7.3, 9.1).
9. **Events that no program performs.** The record of a step lists the effects of its
   program. The completion of a barrier, the exit of a thread and, later, the completion
   of a copy are steps of the kernel, so their events have to come from the step
   machinery, and a theorem has to say that leaving the events out gives the step as it
   is defined now (noted in a review, 2026-12-02). Decided otherwise (2026-12-02): the
   trace is computed beside the run from the states the steps begin in, so the step
   carries no events and there is nothing to leave out (7.3).

## 11. Conditions for locking the core

1. **Pilot instructions**, one per archetype, in the order of `docs/scoping.md`, section 4
   (what an inference kernel is made of first), including one added after 7.0, one
   deprecated form and `mma.sync`. They confirm or overturn the
   provisional parts of this note.
   Met (2026-12-03): every archetype has its pilot (`mov` and `add`, `addc`, `fma`, `rcp`
   and unrounded `mul`, `add.f16x2`, `ld` and `st`, `atom`, `bra` and `call`, `bar`,
   `shfl.sync` and `mma.sync`, `cp.async`, the special registers and `activemask`), with
   `szext` as the one added after 7.0 and `vote` without `.sync` as the deprecated form.
2. **Coverage pass.** For every instruction family in the spec, one line stating which
   effects and which state it needs, without implementing it. The scoping read only sampled
   the instruction chapter, so this pass is what shows whether the closed effect list and
   state inventory are sufficient, and which families start as `unsupported`.
   Done on 2026-12-02 (`docs/coverage.md`). Most of the chapter fits; five additions are
   small; six points need a decision, of which one is a mechanism the core lacks and
   that is in scope: completion of an asynchronous operation that a program can ask
   about (`mbarrier`).
   Met (2026-12-03): the five additions and the mechanism are built, the other decisions
   are confirmed.
3. **An end-to-end proof** on a small kernel with an error bound, through `PTXLean.Reals`.
   Met (2026-11-30): the dot product, `Dot.correct_real`.
4. **Differential tests** of the pilot against the GPU.
   Met for the pilots: random programs on registers, memory, branches and calls
   (`instrfuzz`, with floating point) and a device probe for each of the others. The
   random programs are run by one thread, and the oracle is not replayed from the
   device; that is not a condition.

**What comes before the lock, and what does not** (decided 2026-12-04). The four
conditions are met, and the list of what is left had grown with every pilot, whether or
not an item had to do with the lock. The rule from here on: an item comes before the
lock only if doing it could change a definition under `PTXLean/Core`. What only adds
(a lemma, a form of an instruction, a theorem about a kernel) comes after. By that rule
four steps are left, in this order:

1. *One step on `Trace`* (7.3). Done on 2026-12-04, and smaller than listed here at
   first: an arrival at a barrier by an aligned instruction is compared when it happens
   (9.1, item 7), and a bulk copy that completed in an earlier phase is before the phase
   in which its thread arrives at the object again (7.3). The third point, `Uniform` in
   the form that accepts threads that branch differently before an aligned instruction
   none of the branches is a condition of, does not change a definition: it is a second
   predicate, and comes after the lock (9.1, item 7).
2. *The module `Trust`* (9.1): what every theorem about a kernel assumes, stated once.
   It has to be there before instructions and kernels are written against it. With it,
   that the model has more layouts of the stack than the device. Done on 2026-12-04:
   the form `Trust.Meets`, and the dot product and the exchange in its part about runs.
3. *One review of the whole core.* Done on 2026-12-04, in seven parts: the layers, and
   one reading for the question whether the core is closed. What it found and what was
   done is in `TODO.md` (the lock list). In short: rules of validity the check did not
   have, a `.noreturn` function that returned, three orders in the trace the spec does
   not give, a kernel that leaves a signal pending at an `mbarrier`, and thirteen places
   where a family still to come needs a definition. Four of those were closed (the read
   of `red`, a meeting that orders memory, a barrier reduction into a component, the
   size of an element of a variable); the others are listed below as outside this
   version. The rule as it was written before the review:
   A definition that gives a wrong meaning is corrected.
   One that gives no meaning where the spec gives one is recorded as not defined and is
   not built. The review also holds the items moved behind the lock against the rule:
   one that turns out to need a definition of the core comes back before it. This is the
   step whose size is not known in advance.
4. *The lock.* The CI workflow runs on GitHub and rejects a change to a definition under
   `PTXLean/Core`. A file of lemmas can still be added; the form of the check is decided
   with this step. Done on 2026-12-04, but for the first run of the workflow on GitHub:
   - *What is locked is what the core says, not its files.* `core.lock` lists every
     constant of the modules under `PTXLean.Core` that is not a theorem: the
     definitions, the inductive types with their constructors and recursors, the
     instances, and what Lean generates for them (5915 of them), each with a hash of
     its type and its value. `lake exe corelock --check core.lock` (`Harness/CoreLock.lean`)
     fails if one of them is gone or has another type or value.
   - *What stays free.* A theorem is not in the list: a proof can be rewritten, a lemma
     added or restated, a comment corrected. A new definition is allowed too, in an old
     file or a new one: what a locked definition depends on is in its value, so nothing
     that is locked can come to depend on it. *Rejected: a lock on the files*, by their
     checksums. It is simpler, but then every added lemma and every corrected comment
     in a file of the core would be a change to the lock, and the changes that matter
     would be lost among them.
   - *What it is not.* The hash is Lean's structural hash of an expression, which is
     short: the lock is a tripwire for a change made by mistake or in passing, not a
     seal. It depends on the version of Lean; a new toolchain needs the lock written
     again.
   - *How the core is changed after the lock.* On purpose: the change, the lock written
     again (`lake exe corelock --write core.lock`), a row in the decision log that says
     why, and a review, in one commit. The diff of `core.lock` then shows which
     definitions changed.
   - *Not locked*: `PTXLean/Instructions`, where the instructions that are there are
     pilots defined in part and the rest is to be written; `Kernels`, `Tests`, the
     harness.
   - Tried: the check holds with a comment changed, a lemma added and a definition
     added, and fails with the body of a definition changed and with a field taken
     from a structure.

*Outside this version*, and not built before the lock:

* Aligned barrier instructions at different places on one barrier, and an aligned
  barrier a thread has exited without coming to (8.5): two warps at `bar.arrive` and at
  `bar.sync`, which are aligned forms, as the producer and the consumer of the spec's
  own example are written; and "barriers exclusively waiting on arrivals from exited
  threads are always released" for an aligned form. Such a program has no meaning here.
  The model then says nothing about it, which is the safe side. Both patterns have a
  meaning with the unaligned forms `barrier.arrive` and `barrier.sync`
  (`Tests/Instructions/Bar.lean`), so this leaves out a spelling and not a way to
  write a kernel. (Corrected after a review on 2026-12-04: the first version of this
  list named the unaligned forms.)
* Environment steps, waiting in a later phase, fairness and a statement of progress
  (8.5, 8.6). No family of the coverage pass needs them: a copy is performed when it is
  initiated, and the signals of an `mbarrier` are delivered as the oracle says (10,
  question 4).

* What the review of the whole core found that an instruction family would need and the
  core does not have (decided 2026-12-04, with the user: these stay outside; their forms
  have no meaning here, as `unsupported`, or as undefined behaviour where the handler
  looks for an object in the CTA of the thread and finds none; one that is added later
  reopens the core by a recorded change):
  - bulk copies in groups of their own, beside those of `cp.async`, and the wait that
    covers the reads only (`cp.async.bulk` with a bulk group, `wait_group.read`,
    `applypriority.async.bulk`);
  - an `mbarrier` object of another CTA of the cluster: a remote arrival, a copy it
    tracks, `.multicast`; the handler looks for the object in the CTA of the thread;
  - `st.async` and `red.async`, and the release and acquire patterns of strong
    asynchronous operations;
  - `tensormap` and the tensor copies: a third proxy, and a fence in one direction for
    a range of addresses;
  - a bulk copy with `.ignore_oob`, as one strong operation with bytes left
    indeterminate;
  - `mbarrier.layout::v1` with its conditional phase and its report (PTX 9.3, which the
    local `ptxas` cannot assemble);
  - an aligned barrier under a guard, and a barrier with a count at an unaligned
    instruction where a lane of the warp has exited;
  - the byte selectors of the video instructions (`r.b0`, `r.h1`, `.b7654`), a load
    with `.unified` on its address, and the readonly proxy: the syntax tree has no place
    for them;
  - `prefetch` with `valid_addr`, which needs to ask whether bytes are there without
    reading them; `mma.sync` on a warp that is not full; and `trace.mark` with a
    metadata label.

*After the lock*, as additions: the laws for the steps of the newer instructions (`bar.arrive`,
`bar.red`, `barrier.cluster`, `cp.async`, `mbarrier`, the stack instructions),
`Synchronized` and `Uniform` proved of every schedule of the exchange kernel, the weaker
form of `Uniform`, the further theorems about the dot product, the forms of instructions that are not defined yet, and
the rest of the differential tests.

*What the lock is not.* A proof written after the lock can still find a definition that
is wrong. The lock does not say that this cannot happen. It says that such a change
needs a reason, a review and an entry in the decision log. The proofs about barriers
(8.5) were done before the lock because the barrier is the most intricate definition of
the core.

## 12. Assumptions to test

- *Confirmed on an RTX 5090* (`scripts/probes/`, 2026-11-17): the layout the core assumes.
  - Memory is little-endian for 16-, 32-, 64- and 128-bit accesses; the spec does not say.
  - Element `i` of a vector access is at the address plus `i` times the element size, and
    `.x` is element 0. A `.v2 .u64` access and a `.b128` access of the same bytes agree, so a
    vector register is the concatenation of its components with component 0 in the low bits.
  - *Vector loads* (`vector-load.ptx`, `vector-misaligned.ptx`, 2026-11-28). Each element
    is extended on its own to the width of its register, with the sign for a signed type.
    A register of the address can be among the destinations: the address is read first.
    A vector load under a false guard writes nothing, also into a vector register (a
    guarded write to one component is another matter, D1). A vector load at an address
    that is a multiple of the element size and not of the size of the whole vector ends
    the launch with a misaligned-address error, as 5.4.2 lets expect; if only one of its
    elements is used afterwards the assembler loads that one alone and nothing faults.
    A list of `.b128` registers does not get the elements as the spec says
    (`vector-load-b128.ptx`; `docs/deviations.md`, D7), so that form is not defined.
  - *Vector stores* (`vector-store.ptx`, `vector-store-misaligned.ptx`, 2026-11-28). Of
    each source the low bits are stored, also from a `.b128` register; a list can have
    constants, components and the same register twice; a vector store under a false
    guard stores nothing; one at an address that is not a multiple of the size of the
    whole vector ends the launch with a misaligned-address error. A vector store of an
    integer or floating-point type from wider registers of a bit type converts the values
    (`vector-store-narrow.ptx`; `docs/deviations.md`, D8), so that form is not defined.
  - The elements of a packed value are adjacent bit fields with no carry between them
    (`add.u16x2`, `add.u8x4`, `add.f16x2`), and padding sits above the element
    (`cvt` to `.e2m3x2`).
  - Where the spec says "upper bits" it means the most significant ones (`cvt` to `.f16x2`,
    `.e4m3x2`, `.e2m1x2`).
  - Which lane is called "lane 0" is a naming choice of the core and cannot be wrong; the
    points above are what makes lane `i` the element at the `i`-th lowest address.
- *Confirmed on an RTX 5090* (2026-11-21), all part of `scripts/probes/run.sh`:
  - `initializers.ptx`: an address stored by an initializer is the one `mov` and `cvta`
    give at run time, for a `.global` variable, a `.const` variable, a function and the
    `mask()` bytes; a generic address stored this way can be loaded through; a variable
    without an initializer reads as zero.
  - `address-width.ptx`: a `.u32` variable initialized with a 64-bit address gets all 64
    bits, so the four bytes after it are overwritten. The core rejects the declaration
    (6.1). Found when the probe above was first run.
  - `shared-extern.ptx`: `.extern .shared` arrays of open size all have the same address,
    after the `.shared` variables of the module; with a size they are placed apart.
  - `param-window.ptx`: the window of the kernel parameters is part of the global window,
    for `isspacep`, `cvta.to` and `ld.global`.
- *Confirmed on an RTX 5090* (2026-11-24), `frames.ptx` in `scripts/probes/run.sh`: the
  address of a `.local` variable is in the local window; two `.local` variables of a call
  do not overlap; one declared with `.align 16` is at a multiple of 16; a recursive call
  has its own copy of a `.local` variable at another address, and writing it leaves the
  outer copy alone; a parameter whose address is taken is read by `ld.local` at that
  address; a vector register written one component at a time and stored whole has
  component 0 at the lower address.
- *Confirmed on an RTX 5090* (2026-11-24), `ids.ptx` in `scripts/probes/run.sh`, for a CTA
  of 5 by 7 by 3 threads and for 6 by 4 CTAs of 33 threads in clusters of 3 by 2:
  `%laneid` is the linear thread index modulo `WARP_SZ`, which is 32; the lane masks are
  those of that lane; a shuffle from lane 0 reads the thread at the start of the run of
  32; `%clusterid` and `%cluster_ctaid` are quotient and remainder of `%ctaid` by
  `%cluster_nctaid`; `%cluster_ctarank` is the linear index of `%cluster_ctaid`;
  `%nclusterid` is `%nctaid` divided by `%cluster_nctaid`; the fourth component of the
  vector registers is 0; `%dynamic_smem_size` is the size asked for.
- *Confirmed on an RTX 5090* (2026-11-24), `cluster-shared.ptx`: the shared memory of the
  CTAs of a cluster lies in slices equally far apart, in the order of rank; the address
  `mov` gives for a `.shared` variable differs by CTA and says whose it is;
  `isspacep.shared` is true only at the CTA's own slice, `isspacep.shared::cluster` at
  all; after the CTAs have met at a cluster barrier, an `atom` through the address `mapa`
  gives reaches the other CTA's variable. The first version of the probe added to a
  shared counter it had not set, before any barrier, and gave a generic address to the
  `.shared::cluster` form of `mapa`; repaired after review, with the same result. Every
  CTA stored the distance it measured to the same word, so the output showed one
  measurement; a counter now shows that all eight measure 16 MB (after a second review).
- *Confirmed on an RTX 5090* (2026-11-24), `smem-size.ptx`: with a used `.shared` array of
  100 bytes, an unused one of 1000 and D bytes of dynamic shared memory, for D of 0, 28
  and 300, the dynamic memory begins 112 bytes after the array, `%total_smem_size` is
  112 + D rounded up to a multiple of 128, and `%aggr_smem_size` is 112 + D + 1024. The
  unused variable is not counted.
- *Confirmed on an RTX 5090* (2026-11-24), `global-persist.ptx`: a `.global` variable
  declared as 7 and incremented by the kernel reads 7, 8 and 9 in three launches of the
  loaded module. After reloading the module it read 7 again (observed, not in the probe).
- *Confirmed on an RTX 5090* (2026-11-24), `launch.sh`: the driver and `Launch.admissible`
  agree in 20 cases, 11 refused and 9 accepted, among them a module for `sm_80` launched
  in clusters. Two more cases show the device's bound on the size of a cluster, which is
  not modelled.
- *Observed with `ptxas` 13.2, not modelled* (2026-11-24), fifteen cases in `limits.sh`: a
  kernel may use 49,152 bytes of `.shared` variables on `sm_120` and `sm_100f`, 232,448
  on `sm_90a` and `sm_100a`, 101,376 on `sm_120a`, and one byte more is rejected; the
  count is per kernel, of the variables it uses, with padding; the option `-arch` decides,
  not the `.target` line. `sm_107a` is not known to this `ptxas`.
- *Confirmed on an RTX 5090* (2026-11-24), `shared-64k.ptx`: a kernel with 65,536 bytes of
  `.shared` variables under `.target sm_120` runs when the driver compiles it, and
  `%total_smem_size` is 65,536. The driver refuses 101,377 bytes (observed, not in the
  probe).
- *Confirmed on an RTX 5090* (2026-11-24), `shared-extern-sized.ptx`: an
  `.extern .shared` array of 16 bytes that nothing defines is stored to and read back,
  with no dynamic shared memory; it lies 16 bytes before the defined variable.
- *Confirmed on an RTX 5090* (2026-11-24), cluster-other-kernel in `run.sh`: the same
  result when the aligned byte is used by a second kernel that is not launched.
- *Confirmed on an RTX 5090* (2026-11-24), cluster-unused in `run.sh`: `cluster-shared.ptx`
  with an unused `.shared` byte aligned to 32 MB gives the same result, with slices
  16 MB apart. With an unused array of 16,777,217 bytes it assembles to the same object
  file and runs the same (observed, not in the probe).
- *Confirmed on an RTX 5090* (2026-11-24), `smem-size.ptx`: `%reserved_smem_offset_begin`
  is 0, `_end` 288 and `_cap` 1024, the same in both CTAs of a cluster (the last
  observed, not in the probe).
- *Observed, not relied on* (RTX 5090, 2026-11-24): `%warpid` was 2, 3 and 0 for three
  consecutive warps of a CTA and changed between launches; `%smid` was the same within a
  CTA and differed between CTAs; `%gridid` changed from launch to launch; `%nwarpid` was
  48 and `%nsmid` 170; with 1000 bytes of dynamic shared memory `%total_smem_size` was
  1024 and `%aggr_smem_size` 2024; the reserved shared memory was offsets 0 to 1024, and
  the first `.shared` variable was at 0x400. The core takes all of these from the launch
  record or the oracle.
- *From the spec only:* the special registers of versions 9.4 and 9.5 (per-CTA global
  memory, locality domains) with their scopes, and the forms of their values
  (`Launch.valueOk`). `ptxas` here stops at 9.2.
- *From the spec only:* that a CTA must make sure of a peer's shared memory before it
  reaches into it (2.2.2). Not probed: the model only removes a promise.
- *Not tested:* that a CTA which waits for another CTA of its grid can hang because the
  device starts that one only later. The model allows it (7.1).
- *Observed, not relied on* (RTX 5090, 2026-11-22): a `.u32` register read before it was
  written gave `0x00fffdc0` twice. The core gives such a read no value (7.1).
- *From the spec only:* uninitialized memory holds "an unknown but constant value"
  (8.2.6). The core takes this for `.local` variables too.
- *Confirmed on an RTX 5090* (2026-11-25), `operands.ptx` in `scripts/probes/run.sh`, in
  the CTA with `%ctaid.x` = 65541 of 65600: a 16-bit `mov` of `%ctaid.x` and of
  `%nctaid.x` gives the low 16 bits, and a 32-bit or 16-bit `mov` of `%gridid` its low
  bits; `mov.b128` and `st.b128` of the constant -1 give ones in the low 64 bits and zero
  in the high 64.
- *The device differs from the spec* (RTX 5090, CUDA 13.2, 2026-11-25),
  `component-writes.ptx` in `scripts/probes/run.sh`: a guarded write to a component of a
  vector register other than `.x`, with the guard false, puts the value of `.x` there;
  and `add.sat.s32` into a component is not limited. The core defines neither form
  (8.2). Every such case is recorded in `docs/deviations.md`. The probe records what the device does, so a toolkit that changes it is noticed.
- *Confirmed on an RTX 5090* (2026-11-25), `lake exe instrfuzz 200`: 200 random programs
  of `mov` and `add`, 13,600 instructions, give the same registers in the
  model and on the device. They cover the six integer types of `add` and `.sat.s32`,
  the twelve types of `mov`, guards, constants at the edges of the types, components of
  a vector register, and the special registers the position gives, with the 16-bit
  reads of `%tid`, `%ntid`, `%ctaid` and `%nctaid`.
- *Confirmed on an RTX 5090* (2026-11-25), `lake exe instrfuzz 300 100`: 300 random
  programs of `mov`, `add`, `ld` and `st`, 30,900 instructions, give the same registers
  and the same bytes of memory in the model and on the device. A program loads and
  stores in a `.global`, a `.shared`, a `.local` and a `.const` array and in a host
  buffer, by the name of the variable or through a register, with a state space or with
  a generic address, in all fifteen types, into wider registers and from wider
  registers. So the model's resolution of addresses, its byte order, and the extension
  and truncation rules of 9.4.1 agree with the device, apart from deviation D3.
- *Confirmed on an RTX 5090* (2026-11-26), `lake exe instrfuzz 300 30000`: 300 random
  programs of `mov`, `add`, `ld`, `st`, `setp` and `bra`, 45,422 statements, give the same
  registers and memory in the model and on the device. They cover every comparison of
  `setp` with every type it is defined for, with NaNs (quiet and signalling), infinities,
  both zeros and subnormal numbers among the operands, `.ftz`, pairs of destinations, the
  bit bucket, and the Boolean operators with a predicate, its complement or a constant;
  and branches forward under a guard, plain and with `.uni`, and counted loops. So the
  ordered `ne` is false with a NaN on the device too, and `.ftz` compares a subnormal
  number as zero. The run found an assembler crash, recorded as A11 in
  `docs/deviations.md`. After a review, `lake exe instrfuzz 300 40000` (44,969
  statements, no difference) added what the first run did not have: predicate constants
  of more than 32 bits, and double constants as `.f32` operands, among them NaNs with
  payloads and numbers at the ends of the range of a single.
- *Confirmed on an RTX 5090* (2026-11-26), `lake exe instrfuzz 300 60000`: 300 random
  programs with calls, 45,491 statements in the kernels and about five calls each, give
  the same registers and memory in the model and on the device. Each program has three
  device functions with random bodies (parameters in registers, a value in parameter
  memory, arrays in parameter memory), called with registers, constants and `.param`
  variables, under guards and with `.uni`. So the calling convention of the core agrees
  with the device: what is passed and returned, constants converted to the type of the
  parameter, the registers of the caller kept, the registers of the callee its own, and
  memory written by a callee seen by the caller. Not covered by the random programs:
  recursion (checked in Lean, and `frames.ptx` on the device) and the addresses of
  frame variables, which a program of this kind does not look at.
- *Observed on an RTX 5090, where the spec is silent* (2026-11-26), `fma.ptx` in
  `scripts/probes/run.sh`, with the same cases as examples in
  `Tests/Instructions/Fma.lean`:
  - A single-precision `fma` whose result is a NaN returns `0x7fffffff`, whatever NaNs
    the operands are (`fma-nan.ptx`). A double-precision one at run time returns the NaN
    of its second operand if that is one, else of the third, else of the first, made
    quiet, with its sign, or `0xfff8000000000000` if no operand is a NaN (infinity times
    zero). But with constant operands, where the assembler evaluates the instruction
    itself, it returns another operand's NaN in some cases: one instruction, two answers.
    A first probe, with constants, had suggested "the first NaN operand"; random programs
    showed the difference. The core builds no rule in: the result is a NaN the oracle
    chooses, and this is why.
  - `.ftz` makes a result zero if it is below the smallest normal number after rounding
    to the precision of the format without a lower bound on the exponent ("after
    rounding" in the sense of IEEE 754, 7.5). So `(1 - 2^-24) * 2^-126`, which has 24
    bits, is zero in every rounding mode, although rounding in the format would give the
    smallest normal number; `(1 - 2^-46) * 2^-126` is the smallest normal number when
    rounding to nearest. The spec says "flushes subnormal inputs and results to
    sign-preserving zero" and not which. The instruction library follows the device
    (`Instructions.roundFtz`), checked on 25,032 results of the device, most of them near
    that boundary (`scripts/probes/fma-vectors.py`, `Tests/Instructions/FmaGpu.lean`); the
    rule "the exact value is below the smallest normal number" fails 72 of them.
  - `.sat` gives `+0` for a NaN (as the spec says), and also for `-0` and for every
    negative result; a subnormal positive result stays.
- *Observed on an RTX 5090, where the spec is silent* (2026-11-26), `nan-const.ptx` in
  `scripts/probes/run.sh`: a double NaN constant as an `.f32` operand of an instruction
  keeps its sign and the upper 23 bits of its payload and becomes quiet. The spec says
  only that a constant "is converted to the appropriate floating-point size" (4.5.2).
  `Const.toBits?` has this rule (`Const.nanToSingle`); before, it took no NaN, and a
  decoder called `setp.nan.f32 p, f, 0d7ff8000000000000` invalid. In an initializer
  `ptxas` stores the default NaN whatever the payload, and the core still takes none
  there.
- *Confirmed on an RTX 5090* (2026-11-26), `pred-const.ptx` in `scripts/probes/run.sh`:
  `mov.pred` and `selp` read every 64-bit constant that is not zero as true (4.5.3). The
  third source of `setp` is cut to 32 bits first; that is deviation D4.
- *Confirmed on an RTX 5090* (2026-11-26), `space-width.ptx` in `scripts/probes/run.sh`:
  the address width of the `.shared`, `.local` and `.const` state spaces is 32 bits. A
  64-bit register that holds the address of a variable plus `2^32` or `2^63` reads the
  variable. Adding less leaves the variable: the device then reports an illegal access
  for `.shared` and reads zeros for `.local` and `.const`; the model has a fault there.
- *The device and the assembler differ from the spec* (2026-11-25): a signed load of
  less than 64 bits into a `.b128` register is sign-extended to 64 bits only
  (`wide-load.ptx`; D3), and a 32-bit load from shared memory into a component of a
  vector register crashes the assembler (A10). `ld` does not define either
  (`docs/deviations.md`).
- *Observed with `ptxas` and on an RTX 5090, no rule made of it* (2026-11-25): a kernel
  without a final `ret` is accepted and ends like one with it (8.5).
- *From the spec only:* "the condition code register is not preserved across calls"
  (9.7.2). The core gives the carry flag no value after a call begins or returns. Not
  probed: the sentence removes a promise, so no observation could contradict the model.
- *Cannot be tested here:* `.address_size 32`. `ptxas` of CUDA 13.2 refuses 32-bit
  addressing on every target. The core keeps it, from the spec only.
- *Confirmed with `ptxas` 9.2:* an `a` target also satisfies the `family` rules of its own
  architecture and of earlier ones in its family.
- `.ue4m3` and `.ue5m3` are taken to be `.e4m3`-like without the sign bit (subnormals, a zero,
  one NaN encoding). The local toolkit cannot assemble them.
- Fusion is the only value-changing transformation `ptxas` performs; the spec says "in particular".
- Assumption A1 (section 9.1) cannot be tested, only argued.

## 13. Decision log

All on 2026-11-16.

| Decision | Where |
|---|---|
| Dynamic semantics only for `sm_70` and later | 5.1 |
| Sequentially consistent executable core; memory events keep their qualifiers; the trust condition is a named predicate. The spec's axiomatic memory model is not formalized now | 7.3, 9.1 |
| Fusion is nondeterministic, with a predicate under which the choice disappears (how it is modelled changed on 2026-11-29) | 8.6 |
| One Lake package with three libraries; boundaries enforced by an import check | 2.1, 2.2 |
| Lean v4.35.0 with Mathlib `v4.35.0`; Lean's module system in all three libraries | 2.1, 2.3 |
| Architecture: a small kernel with plug-ins; instruction meanings are effect programs read by interpreters | 3 |
| One instruction is one atomic transition; waiting instructions are sequences of phases | 8.5 |
| The core is closed: no open extension of state or effects. This replaced an earlier decision that the core state be extensible | 3, 7.1 |
| In-flight operations are data records in the machine state | 8.5 |
| The core holds only the interface for instruction definitions, never the definitions | 8.3 |
| Module structure of the core in five layers | 4 |
| A coverage pass is a condition for locking | 11 |
| Low-level choices are recorded as provisional and validated by the pilot, not by review | 1 |
| Where `ptxas` accepts more than the spec, the core follows the spec and the tests record the difference | 5.2 |
| Where `ptxas` and the spec give different values, the core follows `ptxas` if it can and rejects the program otherwise; it never asserts a value the toolchain does not produce | 6.1 |
| Constant expressions are evaluated in the core, not by the parser | 6.1 |
| Syntax types are free of self-nesting: flat lists with markers, shallow operands | 6.1 |
| The instruction interface is split: decoding and features in layer 1, execution in layer 3, both over one decoded-form type | 6.2, 8.3 |
| The core names a feature for each declarable type and each special register and checks it itself; availability still comes from the feature table (2026-11-17, after review) | 6.3 |
| Labels live in the block scopes with registers and variables; directive labels are bound at the directive (2026-11-17, after review) | 6.2 |
| Rules on names and declarations are recorded as `ptxas` probes with matching Lean examples, like the type rules (2026-11-17, after review) | 6.2 |
| Module-level names become known in declaration order, like names in a block (2026-11-17, after review) | 6.2 |
| `check` is compared with `ptxas` on random modules (`lake exe linkfuzz`); for rules the spec leaves open the assembler is the reference (2026-11-17) | 6.2 |
| A `.branchtargets`, `.calltargets` or `.callprototype` directive carries its label in the syntax tree (2026-11-17, found by fuzzing) | 6.1 |
| A later `.target` is a statement of a function body or part of the header, never a module item; every linked instruction carries the configuration in force (2026-11-18, after review) | 5.1, 6.2 |
| Repeated declarations of a module variable are one variable; where `ptxas` does not compare them (state space, alignment) the core requires agreement (2026-11-18, after review) | 6.2 |
| A decimal literal is in range exactly when the C library's conversion is, as in `ptxas` (2026-11-18, found while testing the printer) | 6.1 |
| The fuzzer counts a rejection as intended only if the error is of the expected kind and the module is valid once that cause is repaired (2026-11-18, after review) | 6.2 |
| Memory is one store per state space and owner, made of regions; an access must lie inside one region (2026-11-20) | 7.2 |
| The memory layout is an input with stated conditions, not computed by the core; so is the capacity of a state space (2026-11-20) | 7.2 |
| Initializers are linked: elements are bits or resolved addresses, and the layout turns them into bytes (2026-11-20) | 6.2, 7.2 |
| Where `ptxas` stores other bytes for an initializer than the spec says, or bytes it leaves unset, the core rejects the initializer (2026-11-20) | 6.1 |
| An address stored without `mask()` needs a variable as wide as an address (2026-11-21, found on the GPU) | 6.1 |
| A layout places names; `.extern .shared` arrays of open size may share an address (2026-11-21, after review) | 7.2 |
| The parameter window counts as global for `isspacep` and `cvta.to`; which memory holds the bytes is a separate function (2026-11-21, after review) | 7.2 |
| `Layout.image` exists only for an admissible layout; function addresses are below `2^bits` (2026-11-21, after review) | 7.2 |
| Registers are per call and per component; a component never written has no value, and reading it is undefined behaviour (2026-11-22) | 7.1 |
| Memory never written keeps concrete bytes chosen at allocation, as the spec says (2026-11-22) | 7.1, 7.2 |
| The variables of a call are regions of local memory supplied with the call, under `Frame.fits`; no stack layout is computed (2026-11-22) | 7.1 |
| Every `.param` variable of a call is in local memory, not only one whose address is taken (2026-11-23) | 7.1 |
| `pc` and phase are per frame; a thread without a frame has exited (2026-11-23) | 7.1 |
| The carry flag has no value after a call begins or returns, because the condition code register is not preserved across calls (spec 9.7.2); before, it survived a call (2026-11-24) | 7.1 |
| A machine is one launch; all its threads exist from the start and are interleaved freely, which includes the order in which a device starts CTAs (2026-11-24) | 7.1 |
| The launch is an input with conditions, and so is the memory at the start; a launch that is not admissible has no machine (2026-11-24) | 7.1 |
| Warps are runs of 32 consecutive threads (spec 3.1), by linear index (assumed, confirmed on the RTX 5090) (2026-11-24) | 7.1 |
| `%warpid` and `%smid` are answered by the oracle, not computed from the position (2026-11-24) | 7.1 |
| The shared window is that of a cluster, cut into slices by rank; the address of a `.shared` variable depends on the CTA (2026-11-24) | 7.2 |
| Barrier state, operations in flight and the trace are added to the machine with the instructions that need them (2026-11-24) | 7.1 |
| Global and constant memory are supplied whole at a launch, with free contents; initializers belong to loading the module (2026-11-24, after review) | 7.1 |
| A CTA's shared memory is there for its peers only between its first step and its exit (2026-11-24, after review) | 7.1 |
| A register the environment sets has a scope: launch, cluster or CTA; `%envreg` may be set per CTA (2026-11-24, after review) | 7.1 |
| The place of a variable is a state space and an offset, because a `.param` variable of a call is in local memory (2026-11-24, after review) | 7.1 |
| A condition on launches must be a promise of the spec or a refusal that is certain; the target of the module does not decide about clusters, and device limits are left out (2026-11-24, after review) | 7.1 |
| That the shared slices of a cluster are equally far apart is an assumption from the device (2026-11-24, after review) | 7.2 |
| The environment's registers are listed in one table per scope and looked up only there, so agreement within a cluster or a launch holds by construction (2026-11-24, after a second review) | 7.1 |
| A value the environment sets has the form the spec promises where the launch and the kernel decide it; `%total_smem_size` is bounded below by the dynamic size only, because the device does not count unused variables (2026-11-24, after a second review) | 7.1 |
| A slice of the shared window is empty only if the window is, so the `.shared` space of a CTA lies in the shared memory of its cluster (2026-11-24, after a second review) | 7.2 |
| An instruction asks the kernel for special registers and addresses through effects; the context holds only plain constants (2026-11-24) | 8.2 |
| Execution is a function of the machine and an oracle; the relational reading is "for some oracle", with no second handler (2026-11-24) | 8.1, 8.4 |
| A step gives the next machine, `undefined` with a reason, or `unsupported`; an unwritten register and a variable without storage are undefined (2026-11-24) | 8.2, 8.4 |
| Operand access with the width rules is a pair of helper programs in the core (2026-11-24) | 8.2 |
| The pilot instructions live in `PTXLean.Instructions`, marked as pilots (2026-11-24) | 8.3 |
| ~~The `.shared` variables of a module fit the capacity of 5.1.7, counted over the module~~ Withdrawn the same day: the capacity is the device's, and the rule did not cover alignment (2026-11-24) | 6.3, 7.2 |
| A variable may have no storage, static or in a frame; naming it is undefined; theorems assume `placesNamed`, which goes into `Trust` (2026-11-24, after a fourth review) | 7.1, 7.2, 9.1 |
| If a launch lists total, aggregate and reserved shared size, they describe one allocation (2026-11-24, after a fourth review) | 7.1 |
| The storage assumption of a launch covers its kernel and what the kernel can reach, not the other kernels of the module (2026-11-24, after a fifth review) | 7.2 |
| A place means storage, also for a variable the module only declares; only `.extern .shared` arrays of open size are names without storage (2026-11-24, after a fifth review) | 7.2 |
| The total shared size is not required to be the exact rounding of the user's memory: the 255 bytes of slack keep the check independent of how a device counts (2026-11-24, after a fifth review) | 7.1 |
| Only the kernel can say that the oracle has no answer: `Failure` has two cases, and the interpreter's `Stop` adds `noAnswer` (2026-11-25, after a review) | 8.2, 8.4 |
| The handler checks every register and variable reference against what is declared where the instruction stands (`Decls`) (2026-11-25, after a review) | 8.4 |
| Programs are executed through one entry point that checks once that the thread is at an instruction (`Interp.exec`) (2026-11-25, after a review) | 8.4 |
| `Interp.Behaves` is the one predicate for what a program can do: admitted, with a result or a failure, never `noAnswer` (2026-11-25, after a review) | 8.4 |
| How a form selects its program by phase is left to the first instruction that waits (2026-11-25, after a review) | 8.3 |
| A double NaN constant for an `.f32` operand is converted as the device does it (sign and upper payload kept, quiet); an initializer still takes none (2026-11-26, after a review) | 6.1, 12 |
| `setp` does not define a constant third source on which the 64-bit reading of the spec and the 32-bit reading of the device differ (D4); a decoder tests everything that makes an instruction invalid before anything that makes it not defined, also for a family it does not define, such as half-precision `setp` (2026-11-26, after a review) | 8.3 |
| A floating-point instruction is a function of the bits of its operands and a thin program around it; a NaN result is the oracle's choice in both precisions; the harness answers the oracle as the device was seen to answer (2026-11-26, agreed before building) | 8.3 |
| `.ftz` flushes a result that is below the smallest normal number after rounding without a lower bound on the exponent, as the device does; `.sat` gives `+0` for a NaN, `-0` and negative results (2026-11-26; the rule for `.ftz` corrected the same day, after a review) | 8.3, 12 |
| `st.param` from a register wider than the type is not defined: the device converts a floating-point constant it knows instead of storing its low bits (D6, found by the random programs once nothing was set aside) (2026-11-26) | 8.3 |
| The random programs replace a double-precision NaN result at once, so that the oracle's choice never shows and no program is set aside; a form names its instruction as a feature where the spec gates the instruction (2026-11-26, after a review) | 8.3 |
| A return does not wait for the other threads of the warp: the device does not, and a return that may be taken at any time contains the executions in which it waits; what cannot be claimed is termination on a processor that suspends (2026-11-26, after a review) | 8.5 |
| An access to a `.param` variable by its name stays inside the variable, enforced by the kernel through `Access.var`; outside it is undefined behaviour, whatever lies next to the variable (2026-11-26, after a review) | 8.2, 8.4 |
| A register parameter of a device function has at least 32 bits (core check); a value of less than 32 bits is not passed (`Call.fits`) (2026-11-26, after a review) | 6.3, 8.5 |
| A call is one transition and a return is one; the kernel does the calling convention from the call site the instruction hands over; the frame of the caller remembers where the results go (2026-11-26, agreed before building) | 8.5 |
| The frame variables of a callee are asked of the oracle, each with offset and first contents; an answer that does not fit is no behaviour; stack exhaustion is an assumption, not modelled (2026-11-26, agreed before building) | 8.5, 9.1 |
| Whether a call matches its function is one predicate of the core, checked on the module by the instruction set and again by the kernel when the call is made (2026-11-26, agreed before building) | 8.5 |
| The rules of 7.1 on `st.param` and `ld.param` around a call are a check of the instruction set on the module, after the core's; they follow the spec where `ptxas` enforces less (2026-11-26, agreed before building) | 8.3 |
| The core's check of a module is followed by the instruction set's own rules (`Instructions.check`); the core's `check` and the decoder interface are unchanged (2026-11-26) | 8.3 |
| `bra` and `setp` are defined as instruction files with no change to the kernel; `.uni` is defined without a guard, where it promises nothing, and not under one (2026-11-26) | 8.3, 8.5 |
| `!p`, the complement of a predicate, is an atom of the syntax and is read by the operand helper; only `setp` takes it, as in the spec, although `ptxas` also takes it in `mov.pred` (2026-11-26) | 6.1, 8.2 |
| An address in a named state space other than global memory is cut to the address width of a state space, which is part of the windows (32 bits on the RTX 5090) (2026-11-26, after a review) | 7.2, 8.2 |
| A decoded form keeps what its spelling needs to be available and what it promises: `.shared::cta`, `.param::entry` (2026-11-26, after a review) | 8.3 |
| An offset in an address is a signed 32-bit number, as in the spec; `ptxas` takes more (2026-11-26, after a review) | 8.3 |
| Memory access is two effects, `load` and `store`, with an access descriptor; the kernel finds the memory; a fault is undefined behaviour with the fault as the reason (2026-11-25) | 8.2, 8.4 |
| Memory events are read off the record of a run; no trace is produced apart (2026-11-25) | 7.3 |
| `ld` and `st` are defined for plain accesses; other synchronizations, cache hints, vector forms, `.shared::cluster` and `st.param` are valid and not defined yet (2026-11-25) | 8.3 |
| `ld` does not define a component of a vector register as destination, nor a signed load of less than 64 bits into a `.b128` register: the toolchain does not do what the spec says (2026-11-25) | 8.3 |
| The pilots are done in the order of what an inference kernel is made of: memory, control flow, rounded float, float with allowed result sets, packed, warp-collective, then the rest (2026-11-25) | 11 |
| A decoder is a parser followed by `checked Form.typed`; `invalid` and `unsupported` are both claims and a decoder recognizes the form before it makes one; a form names its type as a feature (2026-11-25, after a review) | 8.3 |
| A special register is not read with a floating-point type, as in `ptxas` (2026-11-25, after a review) | 8.2 |
| The first instructions are `mov`, integer `add` and `ret`, in part and marked as pilots, compared with the GPU by `lake exe instrfuzz` (2026-11-25) | 8.3 |
| Every instruction or family has a file of its own with the same parts; `Instructions/Set.lean` combines them; a status is stated in the file, not in its name (2026-11-25) | 8.3 |
| Every case where the device or the assembler differs from the spec is recorded in `docs/deviations.md`, with a probe (2026-11-25) | 12 |
| A decoder checks operands with `Sem.canRead` and `Sem.canWrite`, and that it accepts only what its programs can execute is a theorem to ask of every instruction set (2026-11-25) | 8.3 |
| A guarded write to a component of a vector register, and `add.sat.s32` into one, are not defined: the device does not do what the spec says (2026-11-25) | 8.2 |
| `Step.Behaves` is the relation `Run` builds on: admitted, ending in a state or a failure, never `noAnswer` (2026-11-25, after a review) | 8.5 |
| A thread in a later phase takes no step until forms can say what they do there; a guard is read once, on entry (2026-11-25, after a review) | 8.5 |
| A decoder is told whether an instruction is guarded, because PTX forbids a guard on some instructions (2026-11-25, after a review) | 6.2 |
| `.uni` is a promise of the program; what breaks it is to be decided before a `.uni` form is supported (2026-11-25, after a review) | 8.5 |
| A guard is read by the kernel like an operand of type `.pred`; the end of a function body is `unsupported`; `ret` in the kernel function ends the thread (2026-11-25) | 8.5 |
| The oracle is a list of numbers consumed in order; one that is used up or does not fit ends the run as `noAnswer`, a third kind of failure that says nothing about the program (2026-11-25) | 8.4 |
| The handler is for one thread; a special register the environment sets and the launch does not list is `unsupported`; a varying one is one oracle answer per read (2026-11-25) | 8.4 |
| The instruction interface has no group field until the first collective instruction (2026-11-25) | 8.3 |
| `Prog.log` is `run` with a record of effects and answers, for a handler with state; the first version answered by a fixed rule and could not show what a run does (2026-11-25, after a review) | 8.1 |
| What the oracle must respect is a condition on the record of a run (`Eff.admits`), not a test in the handler (2026-11-25, after a review) | 8.2, 8.4 |
| `mov` reads a few special registers with the narrower types of early PTX versions; no other instruction does (2026-11-25, after a review) | 8.2 |
| A component selector needs a vector with that component, in linking and in the operand helpers; the component effects take a bounded index (2026-11-25, after a review) | 6.2, 8.2 |
| An integer constant of type `.b128` is zero-extended from its 64 bits in an instruction, as `ptxas` does; in an initializer it stays rejected (2026-11-25, after a review) | 6.1 |
| A cluster has fewer than `2^32` CTAs, so that every position register holds its value in full (2026-11-24, after a third review) | 7.1 |
| `%aggr_smem_size` includes the reserved size the launch lists; that user memory avoids the reserved region is left as a rule for `ld` and `st` (2026-11-24, after a third review) | 7.1 |
| Floating point is exact rational arithmetic followed by one rounding step; bulk agreement with the GPU is checked by evaluation, small examples in the kernel | 5.3 |
| The error of rounding is proved over the rationals, in `PTXLean.Reals` with Mathlib, and restated for the reals; the real view of a value is partial, without infinities (2026-11-27) | 9.3 |
| The bound for `fma` with `.ftz` is against the exact result of the flushed inputs, with the smallest normal number as absolute term; the bound with `.sat` is against the clamped exact result (2026-11-27) | 9.3 |
| That a rounded result has an encoding and is read back from it is proved for formats laid out like the IEEE 754 ones, not for every format: a format without a zero cannot hold every result (2026-11-27, after a review) | 9.3 |
| A law about an instruction is about its program, gives one behaviour with the state afterwards written out, and is lifted to a step once in the core; operands through `Reads`, `Writes` and `setDest`; no weakest-precondition calculus yet (2026-11-27) | 9.2 |
| A law about an instruction that asks the oracle has the answer as a hypothesis; the bit-exact law of `fma` takes the encoding of its value as a hypothesis, which `PTXLean.Reals` proves (2026-11-27) | 9.2 |
| Conditions that laws take as hypotheses are inductive predicates or run equations, not definitions by cases, so that using them on a concrete machine does not make Lean evaluate the machine; the laws of memory accesses take their facts before the step, like the others (2026-11-27) | 9.2 |
| An indirect call is resolved by the program of the instruction, not by the kernel; a call that does not match the function it reaches is undefined behaviour; a program can ask for the declared call tables (2026-11-27) | 8.2, 8.5 |
| One opcode can be several instructions of the spec, each with a file and a form of its own; the instruction set sends an instruction to one of them by its type modifiers (`add`: integer in `Add.lean`, floating point in `AddFloat.lean`, mixed precision in `AddMixed.lean`). A floating-point or mixed-precision `add` without a rounding modifier is not defined until fusion is (2026-11-29) | 8.3, 8.6 |
| A decoder tests everything that makes an instruction invalid before it says the instruction is not defined, so `unsupported` is said only of PTX; an operand that is not defined (an address `Addr.Parsed`, the qualifiers `Quals.other`) is carried through the tests and refused last. Checked against `ptxas` on the candidates of an audit, kept as probes. Three things a decoder does not see stay coarse: a call that is not defined against its function, whether a `.param` variable is a parameter, whether a variable is an array (2026-11-29) | 8.3 |
| An approximate instruction has a set of allowed results, chosen by the oracle like a NaN; the unit in the last place is the larger of the two the spec could mean; the model has no device function, and the fuzzer replays the device's results as the oracle's answers (2026-11-29) | 8.3, 9.2 |
| Multiply-add fusion: a register holds the exact product of a `mul` without a rounding modifier besides its bits, and the assembler's choice at an `add` without one is part of the launch; not a relation on modules, and not an `add` that may take any value that rounds to its operand (2026-11-29, after review) | 8.6 |
| An instruction of a packed type takes its operands apart, computes each element with the value function of the scalar instruction, and writes the results as one value; a NaN in an element is one question to the oracle for the whole value, which fixes the other elements (2026-12-01) | 9.2 |
| The assembler's choice at an `add` without a rounding modifier is made each time the instruction runs: the launch lists the choices the assembler may make, and the oracle says which where there are several; one choice listed, or none, asks nothing. It was one choice for an instruction until a loop showed that `ptxas` fuses some executions of an instruction and not others (2026-12-01, after a review) | 8.6 |
| A collective instruction is two programs for each thread, an offer and an accept; the kernel makes the threads its mask names meet and advances them in one step, named in a schedule by any member. A guard that fails skips the instruction for that thread alone, and the others wait. A thread that waits cannot be scheduled. `Run` says which threads a step advances (2026-12-01, with `shfl.sync`, after a review) | 8.3, 8.5, 8.6 |
| An aligned collective instruction (`mma.sync`) is executed by the 32 lanes of the warp at one place: a thread executes it when it is there and its guard holds; a thread whose guard fails goes on alone. Undefined: a thread at the place whose guard fails while another's holds, a thread that executes another aligned instruction, a thread that has exited. A warp of fewer threads has no meaning in the model. A floating-point `mma.sync` will have its result open, with what is known of it a named accuracy contract that laws take as a hypothesis, not a bound built into the instruction (2026-12-01, after two reviews) | 8.3, 8.5 |
| The condition of an aligned instruction is compared by visits: a thread records the aligned instructions it passes without executing (`Thread.passed`), a place includes how often it passed the instruction there, and only threads on the same visit are compared; a thread that has passed more often than one that executes is undefined. Before, any two threads at the place were compared, which called a loop undefined whose guard is false for all in one round and true for all in the next (2026-12-02, after a review) | 8.5 |
| A barrier of a CTA is the arrivals its threads keep (`Thread.arrivals`), written by the effect `arrive`; a thread that waits is parked at its instruction in a later phase; a barrier is complete when the warps that count have arrived, exited threads left out, looked at when a waiter is to step; the step named by any thread it completes for moves those threads on and clears their arrivals, and with a count those are the threads of the first warps that arrived, a warp counting only whole (a thread that waits in a warp of which one has exited is `unsupported`, so that an exit cannot change which warps a complete barrier is complete for; after a second review). For an aligned barrier the arrivals are at one instruction and no thread that was asked for has exited, else undefined, and a guard is not defined. Not a second step of each waiter, as sketched before (2026-12-02, with `bar.sync`) | 7.1, 8.2, 8.5 |
| That the threads which execute an aligned instruction together came to it alike (same round of a loop, same branches the instruction is under) is not checked by the step: a state does not show it, and comparing the ways threads took rejects valid kernels. It is a named obligation (`Uniform`), to become a predicate on the trace that a kernel theorem proves. Holds for `bar.sync` and `mma.sync` (2026-12-02, after a review) | 8.5, 9.1 |
| The trace of a run is read off beside it (`Trace.ofRun`) and is no part of the machine or the step; events: where a thread is at each step, memory operations from the record of the step's programs, barrier completions and groups from the step's own functions, exits. `Synchronized`, `RaceFree` and `Uniform` are checks on it. Happens-before is program order, barrier completion, and the initiation and observed completion of a copy; not thread exit (2026-12-02) | 7.3, 9.1 |
| `cp.async` performs its copy in the step that initiates it; the thread keeps only the numbers and groups of its copies; in the trace the operations of a copy are those of an agent of its own, so that an access the spec calls undefined in the window makes the trace not `Synchronized`. A theorem about a kernel with `cp.async` is meaningful only together with that. Not a schedule entry for the completion, and not a check in the memory handler (2026-12-02, after asking a review) | 8.5, 9.1 |
| `Uniform` asks of every thread of the CTA that it goes the way the threads of an aligned barrier completion took, not only of those the barrier completes for (2026-12-02, after a review) | 7.3, 9.1 |
| A barrier with a count that is complete stays complete for the same threads between two states in which the threads of the arrived warps are the same and later warps are later in the order (`Step.counted_stable`); the warps are listed from the warps of the CTA for it (2026-12-02, after a review) | 8.5 |
| An `mbarrier` object is a record of the CTA beside its shared memory, found by its address, and its bytes are no memory while it lives; the kernel owns its transitions; the state an arrival returns is asked of the oracle, held to what the device needs of it; no thread waits at one. Operations the system performs later will be delivered through the oracle before the next operation on the object, which is to be proved equal to delivery at any time (2026-12-02, with a review) | 7.3, 8.2, 10 |
| The instruction library has one feature table (`Instructions.table`), compared with `ptxas` on a grid of versions and targets. A form that was removed (`vote` and `shfl` without `.sync`) is decoded and gated by two clauses, the second with the new target rule `between`; it has no program. The floor of a launch is about the whole module, `LModule.inScope`: PTX 7.0 or later and all code for `sm_70` or higher, where before it was the target of the entry (2026-12-02, pilot 10, after two reviews) | 5.1 |
| `vote.sync` is a collective form, as `shfl.sync`; the key the threads agree on begins with a number for the instruction, so that threads at different collective instructions never meet (2026-12-02) | 8.5 |
| The carry flag has the kind of instruction that wrote it, an addition or a subtraction (`FlagKind`); the effects that read and write it name their kind, and a read of the other kind is `unsupported`, because the device keeps the flag of a subtraction the other way round (D15). `sub.cc` and `subc` are defined with it (2026-12-02) | 7.1, 8.2 |
| The carry flag is read and written by two effects; it has no value until it is written and after a call, and the model gives a read of it then no meaning, reported as undefined behaviour (a restriction of the model: the spec only says the flag is not preserved, and the device reads 0 before, and keeps it across a call). A step that writes it is said relative to the state with the new carry (`Step.carried`), as a store to global memory is said relative to the state with the new memory; a step that does not write it keeps it, through `Step.Own` (2026-12-01, with `add.cc` and `addc`) | 8.2, 9.2 |
| What a device is taken to do where the spec leaves a result open is a bound listed in the launch record under a name (`Launch.accuracy`), read by an effect; an instruction holds the oracle's answer to it, and to nothing more than the spec where none is listed. Not a hypothesis about the oracle's answers, which would need the record of a run to be stated (2026-12-01) | 8.2, 8.6 |
| `atom` is a `load` and a `store` in one program, marked as the two halves of one atomic operation with its `.sem` and `.scope` (`Access.atomic`); no effect of its own. It is atomic because an instruction is one step. Defined: `.add` on global memory with `.u32`, `.s32` and `.u64`, with the scopes `.gpu` and `.sys`, which include every thread of a launch; with `.cta` and `.cluster` the spec has two operations of threads outside each other's scope split into a read and a dependent write, which one step would deny, so they are not defined. That no addition is lost is a theorem about every schedule (2026-12-01) | 8.2, 8.5 |
| What a step leaves as it was includes, for a thread that still runs, its own local memory and carry flag (`Step.Own`, in `Step.Kept` and `Step.KeptAll`); a vector destination with a register twice is undefined behaviour in every instruction that has one (2026-12-01, after a review) | 8.6, 9.2 |
| The exact values of a register component are a list, one for each element of a packed type; their mark names the type of the instruction and not its width; a packed `add` has one choice of the assembler for all its elements (2026-12-01, from the pilot on packed types and a review) | 8.6 |
| The model is of a module assembled without the optimizer (`ptxas -O0`): with it on, the assembler rewrites instructions from what it knows of their operands, not always as the device computes them, and a decoder cannot see what it knows. The cases found are recorded as deviations and defined as the spec has them (2026-11-29) | 9.1 |
| A run is a schedule of thread steps, given with the run and not asked of the oracle; `Run.exec` is the run as executed and `Run.Behaves` what a launch can do: every step a behaviour of a running thread, a failing step the last. What a kernel computes is stated of launches that end, with that they end (2026-11-30, after a review) | 8.6 |
| A kernel with a theorem about it lives in `Kernels/`, defined once as a syntax tree that is linked for the proof and printed for the device; what is to be proved is a definition written before the proof and tried by evaluation and against the device; the first is the dot product by one thread with `fma.rn.f32`, compared with a fold that has no value where a sum is a NaN (2026-11-30) | 9.4 |
| What a proof carries from step to step is the frame of the thread (`Step.InCall`) and that the memories, the launch record, the oracle and the other threads are as they were (`Step.Kept`); each kind of step gives both again; no triples and no loop rule: a loop is an induction, and steps of one thread in a row are counted (`Run.Reaches`) (2026-11-30) | 8.6, 9.2 |
| A statement about a kernel is in terms of the memory and the arguments of the launch; `Logic/Launch.lean` turns it into what the laws of loads and stores ask for, with global memory outside the windows as the fact that is kept; the first kernel theorem, `Dot.correct`, was proved as stated beforehand (2026-11-30) | 9.2, 9.4 |
| The error bound of a kernel is proved of the function its bits were shown to be, over the reals and with no machine in it; the condition is on the inputs, the bound in terms of the sum of the magnitudes; first: the dot product within `((1 + u)^n - 1) (Σ \|x_i y_i\| + 2^-126)` (2026-11-30) | 9.4 |
| A vector load or store is one access to all its bytes, in one region; the access descriptor says how large an element is, and the model has no element order (2026-11-28) | 7.3, 8.2 |
| A function matches a prototype, and the functions of a list match each other, as signatures and not through the operands of a call; the call site of a call through a prototype names the prototype; an indirect `call.uni` is not defined (2026-11-27, after a review) | 8.5 |
| A proxy fence orders an operation of the generic proxy before a tracked copy when it is on the way from one to the other, as the spec says of the alias fence; the completion of a copy carries the operations of that copy only; a memory fence is an event that orders nothing (2026-12-03) | 7.3 |
| The five small additions of the coverage pass: a launch a program stops is a failure of a third kind; an access says its synchronization and its proxy; an arrival can bring a predicate, reduced when the barrier completes, and arrivals are events of the trace; bytes can be without a value, and a load of them asks the oracle; a call has a stack. Decisions 2 to 6 of the pass confirmed (2026-12-03) | 7.2, 7.3, 8.2, 8.5; `docs/coverage.md` |
| The minimal part of clusters: a generic or `.shared::cluster` access to an address in the slice of another CTA of the cluster is to that CTA's shared memory, if it is there (`Interp.home`); the barrier of a cluster is the arrival counts of its threads, with no record of its own, and a thread stands at `barrier.cluster.arrive` and `.wait` until its warp has come and, at a wait, the barrier has completed; an arrival with release semantics is before the waits for its completion in the trace (2026-12-03) | 7.3, 8.2, 8.5 |
| An arrival at a barrier stays in the record of its thread when the thread exits, and is taken only by the completion of the barrier: a warp that arrived with `bar.arrive` and returned counts, as on the device; a completion can change a thread that has exited, which stays exited (2026-12-03) | 7.1, 8.5 |
| `activemask` gives a mask the oracle says, held by the kernel to the bit of the thread itself and to the threads of the warp that have not exited; which threads are active together is not in the model (2026-12-03) | 8.2 |
| The trace has the Fence-SC order (the order of the run, between `fence.sc` operations that are morally strong), the release and acquire patterns of strong loads and stores and of fences (which bytes hold the write of a pattern, and which thread has read them), the scope `.cluster` exactly, a proxy fence for the shared memory of a cluster, and a vector access as one operation for each element. The promise of `.uni` is not built: which threads execute together is not in the model (2026-12-03) | 7.3 |
| Bytes without a value can be in global memory and in the shared memory of a CTA (the effect `forget`), not in local memory, whose regions come and go (2026-12-03) | 7.2, 8.2 |
| `cp.async.mbarrier.arrive` is a second kind of pending signal of an `mbarrier` object: an arrive-on the system performs when the oracle says, for the copies the thread has initiated so far, each of which is before what follows a successful wait with acquire semantics for the phase it landed in (2026-12-03) | 7.3, 8.2 |
| An address without a state space that is formed from a variable is the access to the variable's state space as long as the sum is an address of the memory the variable is in (`Windows.keeps`: inside the window of the space, in the shared window inside the slice of the CTA, and from global memory in no window); otherwise the form is not defined, because the generic address is then an address of another memory or of nothing, while an address in a named space is cut to the width of the space or looked for in the variable's memory (2026-12-03, after two reviews) | 8.2 |
| That a complete barrier has a thread that can step and whose step completes it, or reports the undefined behaviour of the barrier, is an invariant of the machine, proved for instruction sets that park a thread with every arrival they record (`Step.Orderly`, `Step.Sound`); no exit is excluded; that PTX is such an instruction set is proved from its programs, of which none but a barrier's performs an arrival at a barrier of a CTA or of the cluster, and a barrier's performs one at most, as its last effect (`Instructions.orderly`) (2026-12-03) | 8.5, 9.2 |
| An item comes before the lock only if doing it could change a definition under `PTXLean/Core`; what only adds comes after. Four steps are left: one on `Trace`, the module `Trust`, one review of the whole core, the lock. Unaligned barriers across instructions, environment steps, fairness and progress are outside this version (2026-12-04) | 11 |
| An arrival at a barrier by an aligned instruction is compared when it happens: every thread of the CTA goes the way the thread took to it, also where the barrier never completes (`Event.arrive` says whether the instruction is aligned) (2026-12-04) | 7.3, 9.1 |
| The operations of a bulk copy are before the phase in which the thread of the copy arrives with release semantics at the object that tracked it, once the completion of the copy has been delivered there (`Mark.landed`; 9.7.15.16.19); a copy still in flight at that arrival is not put there by that arrival, and `mbarrier.arrive_drop` does not do this (2026-12-04) | 7.3 |
| `Uniform` stays the strict form at the lock. The form that accepts threads that branch differently before an aligned instruction is a second predicate, added after the lock: a skeleton of places with a check on the code, and the places a form can go to given beside the instruction set (2026-12-04) | 9.1, 11 |
| `Trust` is built: the links to the device are text and not axioms; a theorem about a kernel has one form, `Trust.Meets`, with the halves `Runs` (no run fails, the postcondition at the end, every run can be finished) and `Traces` (synchronized and uniform); one assumption about memory, A1 (2026-12-04) | 9.1 |
| The review of the whole core (2026-12-04). Corrected: the check has the limit of the parameters of a kernel, the directives that exclude or need each other, the state space of a `.ptr`, an opaque variable in an initializer, an open size only in a last `.b8` parameter, and directives that agree between declaration and definition; a module above PTX 9.5 or with a `.unified` variable is not in scope; a return from a `.noreturn` function is undefined; a constant passed to a call must be the same number at the type; `%smid` is below `%nsmid`; the window of a variable begins at a multiple of its alignment; copies of one group are compared where their bytes lie | 6.3, 7.2, 8.4, 8.5 |
| The trace after the review (2026-12-04): a use of an `mbarrier` object is a load of its bytes, so that its initialization has to be visible; two operations of the asynchronous proxy are ordered only if they are of one CTA; a group step records the loads of what its members read and no store, and no meeting if a part fails; the read of an atomic reduction completes no acquire pattern (`Access.red`); a meeting can order memory (`Collective.orders`, for `bar.warp.sync`) | 7.3, 8.3 |
| The form of `Trust` has a third part, `Settles`: when every thread has exited no `mbarrier` object has a signal pending (2026-12-04, after a review: a pending arrival of the system is delivered by the device and never checked by the model) | 9.1 |
| Closed before the lock of what the review found missing: a barrier reduction can write one component of a register (`Brought.comp`), and a program can ask for the size of an element of a variable (`Ctx.elems`), for array elements as operands. The other nine findings of that kind are outside this version (2026-12-04, decided with the user) | 8.2, 11 |
| The core is locked (2026-12-04): `core.lock` lists the 5915 constants the core defines that are not theorems, each with a hash of its type and value; `lake exe corelock --check core.lock` fails on one that is gone or changed and allows what is added. A change to the core is made on purpose, with the lock written again and a row here | 11 |
| The unit of work on the instruction set is one instruction as the spec has it: one section of chapter 9.7 that describes an instruction, with one file (2026-12-05). Not a row of the coverage tables, which groups up to 25 instructions, and not a form, since the forms of an instruction share one definition. A unit may close in part and leave a row for the rest; the first unit of a group writes what the group shares. The work list is `docs/instructions.md`: 221 units, of which 163 are open or defined in part | 8.3 |
| A unit of work on the instruction set follows a fixed protocol, `docs/protocol.md` (2026-12-07): an implementer in a worktree of its own, a reviewer of another model family with a fixed prompt, and a merger who judges; a gate of six scripted checks for a unit and a seventh on the merged tree (`scripts/gate.py`); at most two rounds of review; no change to the core in a unit. The forms an instruction has are taken from the syntax blocks of the spec (`scripts/spec.py`) and compared with `ptxas` by a sweep that is not written for the instruction (`scripts/sweep.py`). The protocol changes only between units, with a version | 8.3 |
| The decoder of the instruction set is a table of lines (`Instructions.entries`), one for an instruction: which instructions it claims, its decoder, and the proof that what it accepts is well typed; the decoder takes the first line that claims, and the theorem about the whole decoder has no case for an instruction (2026-12-07). Before, it was one chain of cases with one proof by cases, which ran out of steps at about fifteen and which every unit had to extend. The type of decoded forms is unchanged, so the step laws, the kernels and the tests are as they were. Not chosen: each instruction as a bundle and the set as a sum of bundles, which would also remove the case a unit adds to each function of a form, but changes a type that proved material names | 8.3 |
| A unit is merged on the merge pass the merger runs on its tree, brought up to date with `main`: the gates of the unit and the full check once, on one build (2026-12-07; protocol version 4). CI runs on pushes to `main` only and no merge waits for it: it checks a part of what the gate checks, on another machine. The pull request stays, as the record of the unit. Before, each unit waited 40 minutes for CI and was built and checked a second time after the merge | 8.3 |
| A file that the first unit of a group writes for the group is named under `shares` in its manifest, and later units may change it, with the change listed by the gate for the merger and the reviewer (2026-12-07; protocol version 5). The sweep's operands include what `ptxas` was seen to take as a value against the spec: the complement of a predicate, the names of a device function and of the kernel, and a variable with an offset | 8.3 |
| From the unit of `not` (9.7.9.4) on, units are implemented by Claude Opus 5.5 and no longer by Fable 5.2 (2026-12-07, decided with the user, who expects to run out of Fable credits at the pace of the loop): its first unit passed the gate on the first run and the review found no wrong meaning, as with the Fable units; its report on the protocol was thinner. The reviewer and the merger are unchanged. To be looked at again with the first unit of a harder family | 8.3 |
| An instruction whose exact result is not rational (`ex2`, `tanh`, `lg2`, `sin`, `cos`) states the bound of the spec through a computed rational enclosure of the exact value in the instruction library (`PTXLean/Instructions/Enclosure.lean`), not through a hypothesis over the reals (2026-12-08, decided with the user). It allows slightly more than the spec. The proof that an enclosure contains the real value is owed in `PTXLean.Reals` | 8.3, 9.3 |
