module

public import PTXLean.Core
public import PTXLean.Instructions.Common
public import PTXLean.Instructions.Mov
public import PTXLean.Instructions.Add
public import PTXLean.Instructions.Ret
public import PTXLean.Instructions.Address
public import PTXLean.Instructions.Ld
public import PTXLean.Instructions.St
public import PTXLean.Instructions.Bra
public import PTXLean.Instructions.Setp
public import PTXLean.Instructions.Call
public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.Fma
public import PTXLean.Instructions.Set
public import PTXLean.Instructions.Calls

/-!
# PTXLean.Instructions

Instruction definitions, written against the interface in `PTXLean.Core`. See
`docs/design.md`, 8.3.

* One file for each instruction or family of instructions: `Instructions/Mov.lean`,
  `Add.lean`, `Ld.lean`, `St.lean`, `Ret.lean`, `Bra.lean`, `Setp.lean`, `Call.lean`, `Fma.lean`. The header of each says which part of the
  instruction it defines and how it was checked.
* `Instructions/Common.lean`: what the files share, and the parts each of them has.
* `Instructions/Address.lean`: what the memory instructions share: the address operand
  and the qualifiers of an access.
* `Instructions/Floats.lean`: what the floating-point instructions share: `.ftz`,
  `.sat`, and a NaN result as a choice of the oracle.
* `Instructions/Set.lean`: the files put together into one instruction set.
* `Instructions/Calls.lean`: the rules of 7.1 around calls, which are about more than one
  instruction, and `Instructions.check`, the check of a module for this instruction set.

The nine instructions so far are pilots, each defined in part. The feature availability
table is not written yet.

Files under `PTXLean/Instructions` may import only `PTXLean.Core.*`,
`PTXLean.Instructions.*` and Lean's own libraries; they must not import Mathlib.
-/
