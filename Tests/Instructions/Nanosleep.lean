module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `nanosleep` (9.7.21.2)

What the decoder of `PTXLean/Instructions/Nanosleep.lean` says, with one example for each
probe on `nanosleep` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); from which version and on which
targets the form is there; and kernels, stepped: with `nanosleep` the registers are what
they are without it, and a delay in a register that was never written is undefined.

What the device does is in `scripts/probes/nanosleep.py`: there is no value to record, so
the probe compares the device with the section itself, and has no file of vectors.
-/

namespace PTX.Tests.Instructions.Nanosleep

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The forms of the section

`nanosleep.u32 t;`, "t may be a register or an immediate value". -/

-- nanosleep-register: the example of the section, `nanosleep.u32 r;`
example : verdict (ins "nanosleep" ["u32"] [r "%r"]) = .accepted := by decide +kernel
-- nanosleep-constant: the example of the section, `nanosleep.u32 42;`
example : verdict (ins "nanosleep" ["u32"] [n 42]) = .accepted := by decide +kernel
-- nanosleep-guard: the example of the section, `@p nanosleep.u32 r;`
example : verdict (ins "nanosleep" ["u32"] [r "%r"] (gd "%p")) = .accepted := by decide +kernel
-- nanosleep-guard-negated
example : verdict (ins "nanosleep" ["u32"] [n 42] (gd "%p" true)) = .accepted := by
  decide +kernel

/-! ### The modifiers

One, the type, which is `.u32`. -/

-- nanosleep-no-type
example : verdict (ins "nanosleep" [] [r "%r"]) = .invalid := by decide +kernel
-- nanosleep-s32
example : verdict (ins "nanosleep" ["s32"] [r "%s"]) = .invalid := by decide +kernel
-- nanosleep-b32
example : verdict (ins "nanosleep" ["b32"] [r "%br"]) = .invalid := by decide +kernel
-- nanosleep-u64
example : verdict (ins "nanosleep" ["u64"] [r "%d"]) = .invalid := by decide +kernel
-- nanosleep-u16
example : verdict (ins "nanosleep" ["u16"] [r "%h"]) = .invalid := by decide +kernel
-- nanosleep-type-twice
example : verdict (ins "nanosleep" ["u32", "u32"] [r "%r"]) = .invalid := by decide +kernel
-- nanosleep-sync
example : verdict (ins "nanosleep" ["sync", "u32"] [r "%r"]) = .invalid := by decide +kernel
-- nanosleep-sync-last
example : verdict (ins "nanosleep" ["u32", "sync"] [r "%r"]) = .invalid := by decide +kernel

/-! ### The operand

A register of a type compatible with `.u32` (5.2.1), a component of a vector register of
such a type, or a constant with a value of `.u32`, of which an integer gives its low 32 bits
(4.5.1). -/

-- nanosleep-signed-register
example : verdict (ins "nanosleep" ["u32"] [r "%s"]) = .accepted := by decide +kernel
-- nanosleep-bits-register
example : verdict (ins "nanosleep" ["u32"] [r "%br"]) = .accepted := by decide +kernel
-- nanosleep-wide-register
example : verdict (ins "nanosleep" ["u32"] [r "%d"]) = .invalid := by decide +kernel
-- nanosleep-wide-bits-register
example : verdict (ins "nanosleep" ["u32"] [r "%bd"]) = .invalid := by decide +kernel
-- nanosleep-narrow-register
example : verdict (ins "nanosleep" ["u32"] [r "%h"]) = .invalid := by decide +kernel
-- nanosleep-narrow-bits-register
example : verdict (ins "nanosleep" ["u32"] [r "%bh"]) = .invalid := by decide +kernel
-- nanosleep-float-register
example : verdict (ins "nanosleep" ["u32"] [r "%f"]) = .invalid := by decide +kernel
-- nanosleep-half-register
example : verdict (ins "nanosleep" ["u32"] [r "%fh"]) = .invalid := by decide +kernel
-- nanosleep-half-pair-register
example : verdict (ins "nanosleep" ["u32"] [r "%hx"]) = .invalid := by decide +kernel
-- nanosleep-b128-register
example : verdict (ins "nanosleep" ["u32"] [r "%q"]) = .invalid := by decide +kernel
-- nanosleep-predicate
example : verdict (ins "nanosleep" ["u32"] [r "%p"]) = .invalid := by decide +kernel
-- nanosleep-not-predicate
example : verdict (ins "nanosleep" ["u32"] [.atom (.not "%p")]) = .invalid := by decide +kernel
-- nanosleep-component
example : verdict (ins "nanosleep" ["u32"] [sel "%v" 1]) = .accepted := by decide +kernel
-- nanosleep-bits-component
example : verdict (ins "nanosleep" ["u32"] [sel "%vb" 0]) = .accepted := by decide +kernel
-- nanosleep-float-component
example : verdict (ins "nanosleep" ["u32"] [sel "%vf" 0]) = .invalid := by decide +kernel
-- nanosleep-wide-component
example : verdict (ins "nanosleep" ["u32"] [sel "%vd" 0]) = .invalid := by decide +kernel
-- nanosleep-narrow-component
example : verdict (ins "nanosleep" ["u32"] [sel "%vh" 0]) = .invalid := by decide +kernel
-- nanosleep-vector-register
example : verdict (ins "nanosleep" ["u32"] [r "%w"]) = .invalid := by decide +kernel
-- nanosleep-zero
example : verdict (ins "nanosleep" ["u32"] [n 0]) = .accepted := by decide +kernel
-- nanosleep-millisecond: the longest sleep, "1 millisecond"
example : verdict (ins "nanosleep" ["u32"] [n 1000000]) = .accepted := by decide +kernel
-- nanosleep-above-millisecond: the section says only that the sleep is at most that
example : verdict (ins "nanosleep" ["u32"] [n 1000001]) = .accepted := by decide +kernel
-- nanosleep-largest
example : verdict (ins "nanosleep" ["u32"] [n 4294967295]) = .accepted := by decide +kernel
-- nanosleep-constant-too-big: its low 32 bits, 0
example : verdict (ins "nanosleep" ["u32"] [n 4294967296]) = .accepted := by decide +kernel
-- nanosleep-negative-constant: its low 32 bits
example : verdict (ins "nanosleep" ["u32"] [neg 1]) = .accepted := by decide +kernel
-- nanosleep-largest-constant
example : verdict (ins "nanosleep" ["u32"] [n 0xffffffffffffffff]) = .accepted := by
  decide +kernel
-- nanosleep-warp-size
example : verdict (ins "nanosleep" ["u32"] [.const .warpSize]) = .accepted := by decide +kernel
-- nanosleep-constant-expression
example : verdict (ins "nanosleep" ["u32"] [.const (.bin .add (.int 1) (.int 2))])
    = .accepted := by decide +kernel
-- nanosleep-single-constant
example : verdict (ins "nanosleep" ["u32"] [.const (.f32Bits 0x3F800000)]) = .invalid := by
  decide +kernel
-- nanosleep-double-constant
example : verdict (ins "nanosleep" ["u32"] [.const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- nanosleep-decimal-constant
example : verdict (ins "nanosleep" ["u32"] [dec 1.5]) = .invalid := by decide +kernel
-- nanosleep-bucket
example : verdict (ins "nanosleep" ["u32"] [.atom .bucket]) = .invalid := by decide +kernel
-- nanosleep-special-register: `ptxas` refuses it, and so does chapter 10
example : verdict (ins "nanosleep" ["u32"] [r "%laneid"]) = .invalid := by decide +kernel
-- nanosleep-special-register-tid
example : verdict (ins "nanosleep" ["u32"] [sel "%tid" 0]) = .invalid := by decide +kernel
-- nanosleep-no-operand
example : verdict (ins "nanosleep" ["u32"] []) = .invalid := by decide +kernel
-- nanosleep-two-operands
example : verdict (ins "nanosleep" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- nanosleep-address-operand
example : verdict (ins "nanosleep" ["u32"] [.brackets [.atom (.ident "%d")]]) = .invalid := by
  decide +kernel
-- nanosleep-vector-operand
example : verdict (ins "nanosleep" ["u32"] [.braces [.ident "%r"]]) = .invalid := by
  decide +kernel
-- nanosleep-variable
example : verdict (ins "nanosleep" ["u32"] [r "g"]) = .invalid := by decide +kernel
-- nanosleep-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "nanosleep" ["u32"] [.atom (.sum "g" (.int 4))]) = .invalid := by
  decide +kernel
-- nanosleep-function
example : verdict (ins "nanosleep" ["u32"] [r "inc"]) = .invalid := by decide +kernel
-- nanosleep-kernel
example : verdict (ins "nanosleep" ["u32"] [r "k"]) = .invalid := by decide +kernel

/-! ### Guards

There is no destination, so a guard is the core's in every form: a component of a vector
register as the operand under a guard is defined. -/

-- nanosleep-guard-component
example : verdict (ins "nanosleep" ["u32"] [sel "%v" 1] (gd "%p")) = .accepted := by
  decide +kernel
-- nanosleep-guard-not-ptx: the operand is checked under a guard too
example : verdict (ins "nanosleep" ["u32"] [r "%d"] (gd "%p")) = .invalid := by decide +kernel

/-! ### Availability

"`nanosleep` introduced in PTX ISA 6.3", "requires `sm_70` or higher": the form names the
feature `nanosleep`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : Nanosleep.features ⟨.bucket⟩ = [⟨".u32"⟩, ⟨"nanosleep"⟩] := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- Before PTX 6.3 and below `sm_70` from the text of the spec only: the range of the project
-- starts at PTX 7.0, and the `ptxas` at hand takes the form under PTX 6.2. Below `sm_70`
-- `ptxas` refuses it (`scripts/probes/nanosleep.py`).
example : ([(⟨6, 2⟩, ⟨70, .base⟩), (⟨6, 3⟩, ⟨62, .base⟩), (⟨6, 3⟩, ⟨70, .base⟩),
      (⟨7, 0⟩, ⟨61, .base⟩), (⟨7, 0⟩, ⟨62, .base⟩), (⟨7, 0⟩, ⟨70, .base⟩),
      (⟨7, 0⟩, ⟨75, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 2⟩, ⟨120, .base⟩),
      (⟨9, 5⟩, ⟨121, .a⟩)].map (there PTX.Instructions.Nanosleep.feature))
    = [false, false, true, false, false, true, true, true, true, true] := by decide +kernel

/-- A kernel with one `nanosleep` is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%x", ins "mov" ["u32"] [r "%x", n 5],
        ins "nanosleep" ["u32"] [r "%x"], ins "nanosleep" ["u32"] [n 42], ret]]
        version with target := { arch } }).toOption.isSome

example : [validOn ⟨7, 0⟩ ⟨70, .base⟩, validOn ⟨7, 0⟩ ⟨75, .base⟩, validOn ⟨8, 0⟩ ⟨90, .a⟩,
      validOn ⟨9, 2⟩ ⟨120, .base⟩, validOn ⟨9, 2⟩ ⟨120, .f⟩, validOn ⟨9, 5⟩ ⟨121, .a⟩,
      validOn ⟨7, 0⟩ ⟨62, .base⟩, validOn ⟨6, 2⟩ ⟨70, .base⟩]
    = [true, true, true, true, true, true, false, false] := by decide +kernel

/-! ### Kernels, stepped

The decoded forms, executed by `Step.thread` for one thread. With `nanosleep` between
them, the other instructions leave the registers as they leave them without it:

```
0  mov.u32 %a, 7
1  mov.u32 %t, 1000000
2  nanosleep.u32 %t                // a register: the longest sleep
3  add.u32 %b, %a, %t              // 1000007
4  nanosleep.u32 42                // a constant
5  mov.b32 %v.y, %a
6  nanosleep.u32 %v.y              // a component of a vector register
7  setp.eq.u32 %q, %a, 0           // false
8  @%q nanosleep.u32 %t            // not executed
9  @!%q nanosleep.u32 %b           // executed
10 nanosleep.u32 0xffffffff        // above a millisecond
11 add.u32 %c, %b, %v.y            // 1000014
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg u32 "%t", reg u32 "%b", reg u32 "%c", vreg 2 "%v", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 7], ins "mov" ["u32"] [r "%t", n 1000000],
   ins "nanosleep" ["u32"] [r "%t"],
   ins "add" ["u32"] [r "%b", r "%a", r "%t"],
   ins "nanosleep" ["u32"] [n 42],
   ins "mov" ["b32"] [sel "%v" 1, r "%a"],
   ins "nanosleep" ["u32"] [sel "%v" 1],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 0],
   ins "nanosleep" ["u32"] [r "%t"] (gd "%q"),
   ins "nanosleep" ["u32"] [r "%b"] (gd "%q" true),
   ins "nanosleep" ["u32"] [n 0xffffffff],
   ins "add" ["u32"] [r "%c", r "%b", sel "%v" 1]]

/-- The same body without its `nanosleep` lines. -/
def plain : List Stmt := body.filter fun
  | .instr i => i.opcode != "nanosleep"
  | _ => true

/-- The body run by one thread from the start, with the registers `regs` declared: the
state after it, or where it stopped; nothing if the module is not valid. -/
def run (rs body : List Stmt) : Option (Except Stop Exec) :=
  (PTX.Instructions.checkModule (modOf [kernel (rs ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map fun M =>
      Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩) ⟨M, []⟩

/-- The registers `%a`, `%t`, `%b`, `%c`, the two components of `%v` and `%q` after the
body; nothing if it stopped. -/
def results (body : List Stmt) : Option (List (Option Nat)) :=
  (run regs body).bind fun e => e.toOption.map fun s =>
    let th := s.machine.thread? ⟨0, 0⟩
    ((List.range 4).map fun k => th.bind fun th => (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat) ++
    [th.bind fun th => (th.readComp ⟨4, ⟨u32, 2⟩⟩ 0).map BitVec.toNat,
     th.bind fun th => (th.readComp ⟨4, ⟨u32, 2⟩⟩ 1).map BitVec.toNat,
     th.bind fun th => (th.readReg ⟨5, ⟨pred, 1⟩⟩).map BitVec.toNat]

-- Six of the twelve lines are `nanosleep`, and the plain body has the six others.
example : (body.length, plain.length) = (12, 6) := by decide +kernel

-- With them and without them the registers are the same, and as computed; `%v.x` was never
-- written.
example : results body = some [some 7, some 1000000, some 1000007, some 1000014, none, some 7,
    some 0] := by decide +kernel
example : results body = results plain := by decide +kernel

/-- Where a body stops: nothing if it does not, or the module is not valid. -/
def stop (rs body : List Stmt) : Option Stop :=
  (run rs body).bind fun
    | .error e => some e
    | .ok _ => none

-- A delay in a register that was never written: the read of it is undefined, as anywhere.
example : stop [reg u32 "%u"] [ins "nanosleep" ["u32"] [r "%u"]]
    = some (.failed (.undefined (.unwritten ⟨0, ⟨u32, 1⟩⟩))) := by decide +kernel
-- Under a guard that holds, the same; under one that does not, it is not read.
example : stop [reg u32 "%u", reg pred "%q"]
      [ins "setp" ["eq", "u32"] [r "%q", n 1, n 1], ins "nanosleep" ["u32"] [r "%u"] (gd "%q")]
    = some (.failed (.undefined (.unwritten ⟨0, ⟨u32, 1⟩⟩))) := by decide +kernel
example : stop [reg u32 "%u", reg pred "%q"]
      [ins "setp" ["eq", "u32"] [r "%q", n 1, n 0], ins "nanosleep" ["u32"] [r "%u"] (gd "%q")]
    = none := by decide +kernel
-- A component that was never written, likewise.
example : stop [vreg 2 "%v"] [ins "nanosleep" ["u32"] [sel "%v" 1]]
    = some (.failed (.undefined (.unwritten ⟨0, ⟨u32, 2⟩⟩))) := by decide +kernel

end PTX.Tests.Instructions.Nanosleep
