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
`lake exe linkfuzz`, which compares `check` with `ptxas` on random modules (6.2). Mathlib is a dependency of the
package, so every checkout fetches it, but only `PTXLean.Reals` imports it; building the
other two libraries compiles no Mathlib. Toolchain: Lean v4.35.0 with Mathlib `v4.35.0`.

### 2.2 Import boundaries

A single package does not stop one library from importing another, so
`scripts/check-imports.py` enforces the direction, locally and in CI:

- files under `PTXLean/Core` may import only `PTXLean.Core.*` and Lean's own `Init`, `Std`, `Lean`;
- files under `PTXLean/Instructions` may additionally import `PTXLean.Instructions.*`;
- only files under `PTXLean/Reals` may import Mathlib.

Checking direct imports is enough: if every core file imports only core and Lean modules,
nothing else can enter transitively. The same CI run will later carry the lock check
(rejecting changes under `PTXLean/Core`) and the layer order of section 4.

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
| `InstrDef` | the dynamic half of the instruction interface | record of group and program, over the decoded form |
| `Interp` | what each effect does to a machine | one handler per reading |
| `Step` | one transition: thread, group or environment | function from machine and oracle to machine |
| `Run` | whole executions and the behaviours of a module | iteration of `Step` |
| `Trust` | the named assumptions | predicates on traces and modules |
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
  module can be checked but not executed.
- **A module can name more than one target** (11.1.2). `ptxas` takes further `.target`
  directives in two places: directly after the first one in the header, and as a statement
  in a function body. Between the items of a module the directive is a syntax error. The
  last directive before an instruction or declaration, in source order, is the one in
  force: it holds through the rest of its function and the functions after it, whatever
  block it stands in, and it can lower the target as well as raise it. Linking records the
  configuration in force with every instruction (6.2), and `Check` gates against it (6.3).
  The linked module lists every architecture named; it runs only on devices that support
  the highest.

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
- **Not proved here:** that `round` returns a neighbour of the exact value, and the error
  bounds that follow. These are statements over the reals and belong to `PTXLean.Reals`.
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
  constant expression, name plus offset, bit bucket) and five groupings (`{...}`, `[...]`,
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
`ptxas` in two ways. By hand: the 145 small modules of `scripts/probes/linking.sh`, each with
its example, except for seven where the core is deliberately stricter (below), and the 140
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
├─ (in-flight operations, trace of events: not built)
└─ CTAs (grouped into clusters by index)
   ├─ shared memory
   ├─ (barrier state: not built)
   └─ threads (grouped into warps and warpgroups by index)
      ├─ call frames: function, pc, phase, registers, where its variables are
      ├─ local memory: the frame variables of the calls in progress
      └─ carry flag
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
  it has no value after a call begins and after a call returns, and reading it then is
  undefined behaviour, as for a register that was never written. This rests on the spec
  sentence alone; it needs no probe, because it removes a promise.
- **Laws** (`Thread/Lemmas.lean`): a component or register that was written holds that
  value and no other changes; a register is its components; a call begins with a frame
  whose registers have no value, and leaves the callers' frames and what their local
  memory holds; a call that returns at once leaves the thread as it was, except that the
  carry flag has no value; the carry flag has no value after a call begins or returns; a
  return frees the variables of the frame and nothing else; local memory stays well formed.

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

Not built in `Machine`: barrier state, operations in flight and the trace. They come with
the first instructions that need them, because their shape depends on open questions of
layer 3 (section 10). Which further kinds of state the core carries before the lock (for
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

Status: decided that events keep their qualifiers; the event vocabulary is provisional.

Every memory access appends an event carrying thread, kind (read, write, read-modify-write),
space, address, size, bytes, and the qualifiers the instruction was written with: semantics
(weak, relaxed, acquire, release, acq_rel, volatile, mmio), scope and proxy. The sequential
semantics ignores the qualifiers; they are kept for the `Synchronized` predicate and for a
possible later formalization of the spec's memory model (chapter 8). There is one event per
scalar memory operation; the events of a vector or packed access are marked as mutually
unordered (8.2.4). Synchronization (barrier completion and the like) is recorded as events too.

## 8. Layer 3: kernel

### 8.1 `Prog`: effect programs

Status: decided as the mechanism. The definitions below were compiled, together with a toy
effect type, the three kinds of interpreter and two small proofs.

```lean
/-- A program over an effect type `E`: a result, or one effect and a continuation. -/
inductive Prog (E : Type → Type) (α : Type) : Type 1 where
  | pure (a : α) : Prog E α
  | step {ι : Type} (e : E ι) (k : ι → Prog E α) : Prog E α

/-- Executable reading: interpret every effect in a monad `M`. -/
def Prog.run {M : Type → Type} [Monad M] (h : {ι : Type} → E ι → M ι) : Prog E α → M α

/-- Relational reading: `h e s x s'` says effect `e` may answer `x`, moving state `s` to `s'`. -/
inductive Prog.Rel (h : {ι : Type} → E ι → σ → ι → σ → Prop) : Prog E α → σ → α → σ → Prop
```

The answer type depends on the effect, and `Prog E` is a monad, so instruction definitions
are written in `do` notation. Two things the experiment showed:

- **Programs are data, but not syntax.** A continuation is a Lean function, so a program
  cannot be analysed without running it. What works is an instrumented interpreter: run the
  program with chosen answers and record the effects it performs. Checks such as "writes only
  its destination register" are therefore tests over sampled inputs, or proofs, not a
  syntactic scan.
- **Proofs need their own tooling.** A direct proof about a four-effect program through the
  relational reading took one case split per effect. A proof calculus is needed (section 9.2).

### 8.2 `Effect`: the effect list

Status: decided that the list is closed and lists kinds of interaction with the machine, not
instructions. The list itself is provisional; a sketch with four instruction bodies was compiled.

Principle: an operation is a primitive effect only if it touches something the kernel owns
(machine state, the oracle, the outcome). Everything else is ordinary Lean code or a helper
program built from the primitives.

| Effect | Answer | Notes |
|---|---|---|
| `ctx` | the context record | read-only: config, `Impl`, launch data, own ids |
| `readReg r` | `BitVec w` | `r : Reg w`, with the width in the type |
| `writeReg r v` | nothing | predicates are width-1 registers |
| `load acc addr n` | `BitVec (8·n)` | `acc` is the access descriptor: space, semantics, scope, proxy |
| `store acc addr n v` | nothing | |
| `choose c ok` | a value of the coded type `c` | the oracle's answer must satisfy `ok` |
| `fail f` | empty type | undefined or unsupported; the program cannot continue |

Not yet placed: stack allocation, register access for the other participants of a group
step, barrier state, in-flight operations, synchronization events.

- **Control flow is the program's result, not an effect**: `next`, `jump`, `call`, `ret`,
  `exit`, `trap`, or "go to phase k". There is exactly one control decision per instruction.
- **Register widths are in the type**, so a width mismatch is a compile error. Decoding
  therefore needs the register declarations, which is one reason for `Linked`.
- **`choose` asks for a coded type** (boolean, `w` bits, a bounded number, float values), so
  the oracle is plain data and can be replayed from a hardware run.
- **No atomic-update primitive.** A load and a store in one instruction are already atomic
  (section 8.5); the access descriptor marks them as one read-modify-write for the trace.
- Not effects: bit and float computation, address resolution and special registers (pure
  functions of the context), the width rules, lane access.

### 8.3 `InstrDef`: the plug-in interface

Status: decided that the core holds only the interface, and that it is split in two; the
dynamic half is provisional.

- **Static half, layer 1:** `Decoder Form` (section 6.2), with `decode` and `features`.
- **Dynamic half, layer 3:** for the same `Form`, what a form does when executed and which
  threads execute it together:

```lean
structure Semantics (Form : Type u) where
  group : Form → Group                              -- single thread, warp, warpgroup or CTA
  exec  : Form → Prog Eff Control
```

The two halves cannot disagree on the decoded form, because both are stated over the one
type `Form`. The core contains no instructions. How the instruction set is organized
internally (one record per opcode, a table, a sum of per-instruction forms) is the business
of `PTXLean.Instructions`; the core sees one decoder and one semantics, passed as
parameters, as is the feature table. The core compiles, and can be locked, with no
instruction defined.

### 8.4 `Interp`: outcomes and nondeterminism

Status: the mapping below is decided; how it is expressed in the handlers is provisional.

```lean
inductive Outcome (α : Type)
  | ok          (a : α)
  | undefined   (why : UBReason)      -- the spec gives the execution no meaning
  | unsupported (what : String)       -- recognized, but not (yet) given semantics
```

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
- **Admissibility.** `Impl` carries `admissible : ApproxOp → List FVal → FVal → Prop`. The
  core treats it abstractly, because the spec states these bounds against real functions;
  `PTXLean.Reals` defines it from the spec's ulp, relative and absolute error bounds. `mma`
  accumulation uses the same hook: the allowed results are those of some accumulation order
  and rounding within the stated precision (9.7.16.5.14).
- In differential tests the oracle is replayed from the hardware run: oracle-supplied values
  are taken from the observed result and checked for admissibility where that is decidable.

### 8.5 `Step`: transitions

Status: atomicity and phases are decided; the rest is provisional.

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
- Reasons: in `Synchronized` executions another thread cannot observe a state inside an
  instruction, so finer steps add interleavings without adding behaviours we could trust;
  per-instruction lemmas are statements about one transition; every transition is total
  because effect programs are finite.
- Accepted consequences: weak accesses appear atomic, although the spec guarantees
  whole-value atomicity only for strong operations (8.10.3), which only a racy program could
  observe; waiting instructions are written as small state machines.
- The scheduler asks the oracle which enabled transition runs next.
- Each thread has its own pc and call stack, as on `sm_70` and later (3.2). The `.uni`
  hints do not affect the semantics.
- Guards (`@p`) are handled by the kernel: a false guard skips the instruction.

### 8.6 `Run`: executions and behaviours

Status: fusion as a static relation is decided; the rest is provisional.

`Run` iterates `Step` from a launch to completion and defines the behaviours of a module.

**Multiply-add fusion is static.** `add`/`sub`/`mul` without a rounding modifier may be fused
into a multiply-add by the assembler (9.7.3). Since that is the assembler's decision, it is
modelled as a relation on modules, `Fuses P P'` (some unrounded `mul`/`add` pairs replaced by
`fma`), and the behaviours of `P` are the union over all such `P'`. The predicate
`ExplicitRounding P` (every float instruction has a rounding modifier) makes `P' = P`.

## 9. Layer 4: reasoning

### 9.1 `Trust`: what is assumed

Status: decided as the approach; the exact predicates are provisional.

`Trust` is the one place that lists the gaps between the model and real hardware that Lean
cannot check. Each is a named predicate, and theorems carry them as hypotheses.

1. **`Synchronized trace`**: any two memory events from different threads that overlap, at
   least one a write, are ordered by *happens-before*: the transitive closure of program
   order and synchronization edges (barrier completion, a release observed by an acquire,
   thread start and end), computed from the trace.
   **Assumption A1**: for executions satisfying this, the spec's memory model (chapter 8)
   allows no outcome beyond the sequential ones, at any granularity of interleaving. The
   argument would go through the Coherence and Causality axioms (8.10.1, 8.10.6) and the
   reordering of race-free blocks; it is not proved. Race freedom in the spec's own sense is
   not enough, because conflicting strong operations are not a data race (8.7.1) yet may
   behave non-sequentially without `fence.sc`.
2. **`ExplicitRounding module`**: see section 8.6. Assumption: fusion is the only
   value-changing transformation `ptxas` performs.
3. **Admissible oracle**: the values the oracle supplies respect the spec's bounds.
4. **Target floor**: `Config.hasSemantics`.
5. **Storage for what the code names**: `Layout.placesNamed` for the static variables
   named by the kernel and the functions it can reach, `Frame.placesNamed` for the frame
   variables of every call, `Start.placesNamed` for both when a launch begins (7.2). Assumption: the assembler keeps every variable an
   instruction of the code names. A variable it drops has no storage on the device, and
   the core then asks nothing of it.

Most of these are properties proved about a specific kernel or checked by inspection. What is
taken on faith is the link behind each one.

### 9.2 `Logic`: what is derived

Status: provisional; its usability is something the pilot must demonstrate.

Theorems only, so Lean checks all of it and it adds nothing to what must be trusted:

- **Rules for effect programs**: one rule per effect plus sequencing (a weakest-precondition
  calculus), so a proof about an instruction never unfolds the interpreter.
- **Facts about single steps**: for example, one thread's step leaves other threads'
  registers unchanged, and a step is deterministic once the oracle is fixed.
- **Rules for whole runs**: a property preserved by every step holds in every reachable
  state; straight-line code in one thread can be reasoned about as a sequence.

## 10. Open questions

1. **The effect set.** The provisional list of section 8.2 has unplaced items, and the split
   between primitives and helpers is to be confirmed by the pilot.
2. **Readiness conditions.** Waiting is a readiness condition per phase (decided); its form,
   presumably a read-only program, is not fixed.
3. **Collective instructions.** One program run once for the whole group, with
   thread-indexed register effects, or one program per thread joined by a rendezvous rule.
4. **Completion of in-flight operations.** Whether the kernel defines what completing each
   kind of record does, or the instruction definition supplies a completion program.
5. **Interpreters and how they relate.** Which interpreters belong to the kernel, and the
   theorem tying them together: a run with a given oracle is one of the relational runs, and
   every relational run arises from some oracle. Also whether the trace is produced by the
   memory handler or by a separate interpreter.
6. **What the kernel guarantees.** The step-level theorems that instruction proofs rely on,
   and the proof calculus.
7. **Trusted base.** A precise statement of what has to be trusted: Lean, the core
   definitions, the instruction definitions and the syntax tree as input; the parser is only tested.
8. **`Synchronized` and atomics.** In its strict form the predicate excludes concurrent
   `atom`/`red` updates to one location, which the Atomicity axiom (8.10.3) allows. Relaxing
   it needs a further argument.

## 11. Conditions for locking the core

1. **Pilot instructions**, one per archetype (`docs/scoping.md`, section 4), including one
   added after 7.0, one deprecated form and `mma.sync`. They confirm or overturn the
   provisional parts of this note.
2. **Coverage pass.** For every instruction family in the spec, one line stating which
   effects and which state it needs, without implementing it. The scoping read only sampled
   the instruction chapter, so this pass is what shows whether the closed effect list and
   state inventory are sufficient, and which families start as `unsupported`.
3. **An end-to-end proof** on a small kernel with an error bound, through `PTXLean.Reals`.
4. **Differential tests** of the pilot against the GPU.

## 12. Assumptions to test

- *Confirmed on an RTX 5090* (`scripts/probes/`, 2026-11-17): the layout the core assumes.
  - Memory is little-endian for 16-, 32-, 64- and 128-bit accesses; the spec does not say.
  - Element `i` of a vector access is at the address plus `i` times the element size, and
    `.x` is element 0. A `.v2 .u64` access and a `.b128` access of the same bytes agree, so a
    vector register is the concatenation of its components with component 0 in the low bits.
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
| Fusion is nondeterministic, with a predicate under which the choice disappears | 8.6 |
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
| ~~The `.shared` variables of a module fit the capacity of 5.1.7, counted over the module~~ Withdrawn the same day: the capacity is the device's, and the rule did not cover alignment (2026-11-24) | 6.3, 7.2 |
| A variable may have no storage, static or in a frame; naming it is undefined; theorems assume `placesNamed`, which goes into `Trust` (2026-11-24, after a fourth review) | 7.1, 7.2, 9.1 |
| If a launch lists total, aggregate and reserved shared size, they describe one allocation (2026-11-24, after a fourth review) | 7.1 |
| The storage assumption of a launch covers its kernel and what the kernel can reach, not the other kernels of the module (2026-11-24, after a fifth review) | 7.2 |
| A place means storage, also for a variable the module only declares; only `.extern .shared` arrays of open size are names without storage (2026-11-24, after a fifth review) | 7.2 |
| The total shared size is not required to be the exact rounding of the user's memory: the 255 bytes of slack keep the check independent of how a device counts (2026-11-24, after a fifth review) | 7.1 |
| A cluster has fewer than `2^32` CTAs, so that every position register holds its value in full (2026-11-24, after a third review) | 7.1 |
| `%aggr_smem_size` includes the reserved size the launch lists; that user memory avoids the reserved region is left as a rule for `ld` and `st` (2026-11-24, after a third review) | 7.1 |
| Floating point is exact rational arithmetic followed by one rounding step; bulk agreement with the GPU is checked by evaluation, small examples in the kernel | 5.3 |
