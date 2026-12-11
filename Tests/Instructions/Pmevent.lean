module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `pmevent` (9.7.21.3)

What the decoder of `PTXLean/Instructions/Pmevent.lean` says, with one example for each
probe on `pmevent` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); the cases of other versions and
targets with the feature table (`seenAt`), as `ptxas` was given them; which form a constant
decodes to; and a kernel, stepped, that ends as the same kernel without `pmevent`.

What the device does is in `scripts/probes/pmevent.py`: the registers and the memory are as
without the instruction.
-/

namespace PTX.Tests.Instructions.Pmevent

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### `pmevent a`: an event in the range 0..15

"triggers a single performance monitor event indexed by immediate operand a, in the range
0..15". -/

-- pmevent: the example of the section
example : verdict (ins "pmevent" [] [n 1]) = .accepted := by decide +kernel
-- pmevent-zero
example : verdict (ins "pmevent" [] [n 0]) = .accepted := by decide +kernel
-- pmevent-fifteen
example : verdict (ins "pmevent" [] [n 15]) = .accepted := by decide +kernel
-- pmevent-hex
example : verdict (ins "pmevent" [] [n 0x0f]) = .accepted := by decide +kernel
-- pmevent-sixteen: `ptxas`: "value '16' out of range, expected to be in range [0..15]"
example : verdict (ins "pmevent" [] [n 16]) = .invalid := by decide +kernel
-- pmevent-negative
example : verdict (ins "pmevent" [] [neg 1]) = .invalid := by decide +kernel
-- pmevent-negative-zero
example : verdict (ins "pmevent" [] [neg 0]) = .accepted := by decide +kernel
-- pmevent-unsigned
example : verdict (ins "pmevent" [] [.const (.int 1 true)]) = .accepted := by decide +kernel
-- pmevent-expression: folded to 15
example : verdict (ins "pmevent" [] [.const (.bin .sub (.int 16) (.int 1))])
    = .accepted := by decide +kernel
-- pmevent-wide
example : verdict (ins "pmevent" [] [n 0xffff]) = .invalid := by decide +kernel
-- pmevent-large
example : verdict (ins "pmevent" [] [n 0x7fffffff]) = .invalid := by decide +kernel
-- pmevent-warp-size: 32, out of the range
example : verdict (ins "pmevent" [] [.const .warpSize]) = .invalid := by decide +kernel
-- pmevent-single-constant
example : verdict (ins "pmevent" [] [.const (.f32Bits 0x3F800000)]) = .invalid := by
  decide +kernel
-- pmevent-double-constant
example : verdict (ins "pmevent" [] [.const (.f64Bits 0x3FF0000000000000)]) = .invalid := by
  decide +kernel
-- pmevent-decimal-constant
example : verdict (ins "pmevent" [] [dec 1.5]) = .invalid := by decide +kernel

/-! ### The operand is immediate -/

-- pmevent-register
example : verdict (ins "pmevent" [] [r "%r"]) = .invalid := by decide +kernel
-- pmevent-u16-register
example : verdict (ins "pmevent" [] [r "%h"]) = .invalid := by decide +kernel
-- pmevent-u64-register
example : verdict (ins "pmevent" [] [r "%d"]) = .invalid := by decide +kernel
-- pmevent-predicate
example : verdict (ins "pmevent" [] [r "%p"]) = .invalid := by decide +kernel
-- pmevent-not-predicate
example : verdict (ins "pmevent" [] [.atom (.not "%p")]) = .invalid := by decide +kernel
-- pmevent-component
example : verdict (ins "pmevent" [] [sel "%v" 0]) = .invalid := by decide +kernel
-- pmevent-special-register
example : verdict (ins "pmevent" [] [r "%laneid"]) = .invalid := by decide +kernel
-- pmevent-variable
example : verdict (ins "pmevent" [] [r "g"]) = .invalid := by decide +kernel
-- pmevent-variable-offset
example : verdict (ins "pmevent" [] [.atom (.sum "g" (.int 4))]) = .invalid := by
  decide +kernel
-- pmevent-function
example : verdict (ins "pmevent" [] [r "nop"]) = .invalid := by decide +kernel
-- pmevent-kernel
example : verdict (ins "pmevent" [] [r "k"]) = .invalid := by decide +kernel
-- pmevent-address
example : verdict (ins "pmevent" [] [mem "g"]) = .invalid := by decide +kernel
-- pmevent-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'pmevent'"
example : verdict (ins "pmevent" [] [.atom .bucket]) = .invalid := by decide +kernel
-- pmevent-no-operand
example : verdict (ins "pmevent" [] []) = .invalid := by decide +kernel
-- pmevent-two-operands
example : verdict (ins "pmevent" [] [n 1, n 2]) = .invalid := by decide +kernel

/-! ### Modifiers and guards -/

-- pmevent-guard: the example of the section, `@p pmevent 7;`
example : verdict (ins "pmevent" [] [n 7] (gd "%p")) = .accepted := by decide +kernel
-- pmevent-guard-negated
example : verdict (ins "pmevent" [] [n 7] (gd "%p" true)) = .accepted := by decide +kernel
-- pmevent-guard-not-ptx: the operand is checked under a guard as well
example : verdict (ins "pmevent" [] [n 16] (gd "%p")) = .invalid := by decide +kernel
-- pmevent-type
example : verdict (ins "pmevent" ["u32"] [n 1]) = .invalid := by decide +kernel
-- pmevent-b16
example : verdict (ins "pmevent" ["b16"] [n 1]) = .invalid := by decide +kernel
-- pmevent-uni
example : verdict (ins "pmevent" ["uni"] [n 1]) = .invalid := by decide +kernel
-- pmevent-sync
example : verdict (ins "pmevent" ["sync"] [n 1]) = .invalid := by decide +kernel

/-! ### `pmevent.mask a`: a mask of 16 bits

"Each bit in the 16-bit immediate operand a controls an event." -/

-- pmevent-mask
example : verdict (ins "pmevent" ["mask"] [n 0xff]) = .accepted := by decide +kernel
-- pmevent-mask-zero: no event is selected; the section says nothing of it, `ptxas` takes it
example : verdict (ins "pmevent" ["mask"] [n 0]) = .accepted := by decide +kernel
-- pmevent-mask-one
example : verdict (ins "pmevent" ["mask"] [n 1]) = .accepted := by decide +kernel
-- pmevent-mask-high
example : verdict (ins "pmevent" ["mask"] [n 0x8000]) = .accepted := by decide +kernel
-- pmevent-mask-all
example : verdict (ins "pmevent" ["mask"] [n 0xffff]) = .accepted := by decide +kernel
-- pmevent-mask-wide: `ptxas`: "value '65535' out of range"
example : verdict (ins "pmevent" ["mask"] [n 0x10000]) = .invalid := by decide +kernel
-- pmevent-mask-wider
example : verdict (ins "pmevent" ["mask"] [n 0x1ffff]) = .invalid := by decide +kernel
-- pmevent-mask-negative
example : verdict (ins "pmevent" ["mask"] [neg 1]) = .invalid := by decide +kernel
-- pmevent-mask-negative-zero
example : verdict (ins "pmevent" ["mask"] [neg 0]) = .accepted := by decide +kernel
-- pmevent-mask-32
example : verdict (ins "pmevent" ["mask"] [n 0xffffffff]) = .invalid := by decide +kernel
-- pmevent-mask-64
example : verdict (ins "pmevent" ["mask"] [n 0x100000000]) = .invalid := by decide +kernel
-- pmevent-mask-unsigned
example : verdict (ins "pmevent" ["mask"] [.const (.int 1 true)]) = .accepted := by
  decide +kernel
-- pmevent-mask-warp-size: 32, the mask `0x20`
example : verdict (ins "pmevent" ["mask"] [.const .warpSize]) = .accepted := by decide +kernel
-- pmevent-mask-expression: folded to `0xffff`
example : verdict (ins "pmevent" ["mask"] [.const (.bin .sub (.int 0x10000) (.int 1))])
    = .accepted := by decide +kernel
-- pmevent-mask-single-constant
example : verdict (ins "pmevent" ["mask"] [.const (.f32Bits 0x3F800000)]) = .invalid := by
  decide +kernel
-- pmevent-mask-decimal-constant
example : verdict (ins "pmevent" ["mask"] [dec 15]) = .invalid := by decide +kernel
-- pmevent-mask-register
example : verdict (ins "pmevent" ["mask"] [r "%r"]) = .invalid := by decide +kernel
-- pmevent-mask-u16-register
example : verdict (ins "pmevent" ["mask"] [r "%h"]) = .invalid := by decide +kernel
-- pmevent-mask-not-predicate
example : verdict (ins "pmevent" ["mask"] [.atom (.not "%p")]) = .invalid := by decide +kernel
-- pmevent-mask-variable-offset
example : verdict (ins "pmevent" ["mask"] [.atom (.sum "g" (.int 4))]) = .invalid := by
  decide +kernel
-- pmevent-mask-function
example : verdict (ins "pmevent" ["mask"] [r "nop"]) = .invalid := by decide +kernel
-- pmevent-mask-address
example : verdict (ins "pmevent" ["mask"] [mem "g"]) = .invalid := by decide +kernel
-- pmevent-mask-bucket
example : verdict (ins "pmevent" ["mask"] [.atom .bucket]) = .invalid := by decide +kernel
-- pmevent-mask-no-operand
example : verdict (ins "pmevent" ["mask"] []) = .invalid := by decide +kernel
-- pmevent-mask-two-operands
example : verdict (ins "pmevent" ["mask"] [n 1, n 2]) = .invalid := by decide +kernel
-- pmevent-mask-guard: the example of the section, `@q pmevent.mask 0xff;`
example : verdict (ins "pmevent" ["mask"] [n 0xff] (gd "%p")) = .accepted := by decide +kernel
-- pmevent-mask-guard-negated
example : verdict (ins "pmevent" ["mask"] [n 0] (gd "%p" true)) = .accepted := by
  decide +kernel
-- pmevent-mask-twice
example : verdict (ins "pmevent" ["mask", "mask"] [n 1]) = .invalid := by decide +kernel
-- pmevent-mask-type
example : verdict (ins "pmevent" ["mask", "b16"] [n 1]) = .invalid := by decide +kernel
-- pmevent-mask-b32
example : verdict (ins "pmevent" ["mask", "b32"] [n 1]) = .invalid := by decide +kernel
-- pmevent-mask-uni
example : verdict (ins "pmevent" ["mask", "uni"] [n 1]) = .invalid := by decide +kernel
-- pmevent-uni-mask
example : verdict (ins "pmevent" ["uni", "mask"] [n 1]) = .invalid := by decide +kernel

/-! ### Versions and targets

"`pmevent` introduced in PTX ISA version 1.4", "supported on all target architectures";
"`pmevent.mask` introduced in PTX ISA version 3.0", "requires `sm_20` or higher". A module
of the version and the target, as `ptxas` was given it (`probev`). -/

/-- What the check of a module says, with the feature table of the instruction set. -/
inductive Seen where
  | accepted
  /-- The instruction decodes, and a feature it uses is not there under the version and
  the target. -/
  | unavailable
  | invalid
  | other
deriving DecidableEq, Repr

/-- A module of the version and the target `sm_N`, without `.address_size` before PTX 2.3,
whose kernel has the register `%p` (`.pred`) and the instruction. -/
def moduleAt (version : Version) (sm : Nat) (i : Stmt) : Module :=
  { version, target := { arch := ⟨sm, .base⟩ },
    addressSize := if decide (⟨2, 3⟩ ≤ version) then some .a64 else none,
    items := [kernel [reg pred "%p", i, ret]] }

def seenAt (version : Version) (sm : Nat) (i : Stmt) : Seen :=
  match PTX.Instructions.checkModule (moduleAt version sm i) with
  | .ok _ => .accepted
  | .error (.core (.unavailable _ _ _)) => .unavailable
  | .error (.core (.link (.decode _ _ (.invalid _)))) => .invalid
  | .error _ => .other

-- pmevent-version-1.4
example : seenAt ⟨1, 4⟩ 10 (ins "pmevent" [] [n 1]) = .accepted := by decide +kernel
-- pmevent-version-1.3
example : seenAt ⟨1, 3⟩ 10 (ins "pmevent" [] [n 1]) = .unavailable := by decide +kernel
-- pmevent-sm10
example : seenAt ⟨3, 0⟩ 10 (ins "pmevent" [] [n 1]) = .accepted := by decide +kernel
-- pmevent-sm75
example : seenAt ⟨7, 0⟩ 75 (ins "pmevent" [] [n 1]) = .accepted := by decide +kernel
-- pmevent-mask-version-3.0
example : seenAt ⟨3, 0⟩ 20 (ins "pmevent" ["mask"] [n 0xff]) = .accepted := by decide +kernel
-- pmevent-mask-version-2.3
example : seenAt ⟨2, 3⟩ 20 (ins "pmevent" ["mask"] [n 0xff]) = .unavailable := by
  decide +kernel
-- pmevent-mask-version-1.4
example : seenAt ⟨1, 4⟩ 10 (ins "pmevent" ["mask"] [n 0xff]) = .unavailable := by
  decide +kernel
-- pmevent-mask-sm13
example : seenAt ⟨3, 0⟩ 13 (ins "pmevent" ["mask"] [n 0xff]) = .unavailable := by
  decide +kernel
-- pmevent-mask-sm75
example : seenAt ⟨7, 0⟩ 75 (ins "pmevent" ["mask"] [n 0xff]) = .accepted := by decide +kernel

open PTX.Instructions in
example : (Pmevent.features (.event 3), Pmevent.features (.mask 0))
    = ([⟨"pmevent"⟩], [⟨"pmevent.mask"⟩]) := by decide +kernel
open PTX.Instructions in
example : ((PTX.Instructions.table Pmevent.feature).isSome,
    (PTX.Instructions.table Pmevent.maskFeature).isSome)
    = (true, true) := by decide +kernel

/-! ### The form a constant decodes to -/

/-- The decoded form of one `pmevent` in a kernel. -/
def formOf (mods : List String) (ops : List Operand) : Option PTX.Instructions.Form :=
  ((link PTX.Instructions.decoder (modOf [kernel [ins "pmevent" mods ops, ret]])).toOption.bind
    fun m => (m.funcs[0]?.bind (·.body)).bind (·[0]?)).map (·.form)

open PTX.Instructions in
example : [formOf [] [n 0], formOf [] [n 15], formOf [] [.const (.bin .sub (.int 16) (.int 1))],
      formOf [] [neg 0]]
    = [some (.pmevent (.event 0)), some (.pmevent (.event 15)), some (.pmevent (.event 15)),
       some (.pmevent (.event 0))] := by decide +kernel
open PTX.Instructions in
example : [formOf ["mask"] [n 0], formOf ["mask"] [n 0xffff], formOf ["mask"] [.const .warpSize],
      formOf ["mask"] [.const (.int 0x8000 true)]]
    = [some (.pmevent (.mask 0)), some (.pmevent (.mask 0xffff)), some (.pmevent (.mask 0x20)),
       some (.pmevent (.mask 0x8000))] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread, and the same kernel with every
`pmevent` taken out: the registers end the same.

```
0  mov.u32 %a, 5
1  pmevent 0
2  add.u32 %a, %a, 1            // 6
3  pmevent.mask 0xffff
4  setp.eq.u32 %q, %a, 6        // true
5  @%q pmevent 15
6  @!%q pmevent.mask 0
7  mul.lo.u32 %c, %a, 7         // 42
8  pmevent.mask 0
```
-/

def regs : List Stmt := [reg u32 "%a", reg u32 "%c", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 5],
   ins "pmevent" [] [n 0],
   ins "add" ["u32"] [r "%a", r "%a", n 1],
   ins "pmevent" ["mask"] [n 0xffff],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 6],
   ins "pmevent" [] [n 15] (gd "%q"),
   ins "pmevent" ["mask"] [n 0] (gd "%q" true),
   ins "mul" ["lo", "u32"] [r "%c", r "%a", n 7],
   ins "pmevent" ["mask"] [n 0]]

/-- The body without `pmevent`. -/
def bodyWithout : List Stmt :=
  body.filter fun
    | .instr i => i.opcode != "pmevent"
    | _ => true

/-- The registers `%a` and `%c` after the statements, run by one thread; nothing if the
module is not valid or a step stops. -/
def results (stmts : List Stmt) : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule (modOf [kernel (regs ++ stmts ++ [ret])])).toOption.bind
    fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate stmts.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 2).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat

example : bodyWithout.length = 4 := by decide +kernel
example : results body = some [some 6, some 42] := by decide +kernel
example : results bodyWithout = some [some 6, some 42] := by decide +kernel

end PTX.Tests.Instructions.Pmevent
