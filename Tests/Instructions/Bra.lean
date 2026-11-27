module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `bra`

What the decoder of `PTXLean/Instructions/Bra.lean` says, with one example for each probe
on `bra` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and a kernel with a loop,
stepped with the instruction set.
-/

namespace PTX.Tests.Instructions.Bra

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

-- bra
example : verdictOf [ins "bra" [] [r "L"], L "L"] = .accepted := by decide +kernel
-- bra-uni: without a guard `.uni` promises nothing
example : verdictOf [ins "bra" ["uni"] [r "L"], L "L"] = .accepted := by decide +kernel
-- bra-guarded
example : verdictOf [ins "bra" [] [r "L"] (gd "%p"), L "L"] = .accepted := by decide +kernel
-- bra-guarded-not
example : verdictOf [ins "bra" [] [r "L"] (gd "%p" true), L "L"] = .accepted := by decide +kernel
-- bra-guarded-uni: PART: the promise is about the other threads of the warp
example : verdictOf [ins "bra" ["uni"] [r "L"] (gd "%p"), L "L"] = .undefined := by decide +kernel
-- bra-back
example : verdictOf [L "L", ins "bra" [] [r "L"]] = .accepted := by decide +kernel
-- bra-end-label: a label with no instruction after it
example : verdictOf [ins "bra" [] [r "L"], ins "mov" ["u32"] [r "%r", n 1], ret, L "L"]
    = .accepted := by decide +kernel
-- bra-uni-twice: STRICTER
example : verdictOf [ins "bra" ["uni", "uni"] [r "L"], L "L"] = .invalid := by decide +kernel
-- bra-reg
example : verdictOf [ins "bra" [] [r "%r"]] = .invalid := by decide +kernel
-- bra-func
example : verdictOf [ins "bra" [] [r "k"]] = .invalid := by decide +kernel
-- bra-variable
example : verdictOf [ins "bra" [] [r "g"]] = .invalid := by decide +kernel
-- bra-const
example : verdictOf [ins "bra" [] [n 4]] = .invalid := by decide +kernel
-- bra-brackets
example : verdictOf [ins "bra" [] [mem "L"], L "L"] = .invalid := by decide +kernel
-- bra-two
example : verdictOf [ins "bra" [] [r "L", r "L"], L "L"] = .invalid := by decide +kernel
-- bra-none
example : verdictOf [ins "bra" [] []] = .invalid := by decide +kernel
-- bra-type
example : verdictOf [ins "bra" ["u32"] [r "L"], L "L"] = .invalid := by decide +kernel
-- bra-unknown-label: rejected in linking
example : verdictOf [ins "bra" [] [r "Lx"]] = .unlinked := by decide +kernel

/-! ### A loop, stepped with the instruction set

```
0  mov.u32 %i, 3
1  mov.u32 %acc, 0
L:
2  add.u32 %acc, %acc, %i
3  add.u32 %i, %i, -1
4  setp.ne.u32 %p, %i, 0
5  @%p bra L
6  bra.uni E
7  mov.u32 %acc, 99
E:
8  ret
```

The loop runs three times and leaves 3 + 2 + 1 in `%acc`; the `mov` at 7 is jumped over. -/

def loop : List Stmt :=
  [reg u32 "%i", reg u32 "%acc", reg pred "%p",
   ins "mov" ["u32"] [r "%i", n 3], ins "mov" ["u32"] [r "%acc", n 0],
   L "L",
   ins "add" ["u32"] [r "%acc", r "%acc", r "%i"], ins "add" ["u32"] [r "%i", r "%i", neg 1],
   ins "setp" ["ne", "u32"] [r "%p", r "%i", n 0], ins "bra" [] [r "L"] (gd "%p"),
   ins "bra" ["uni"] [r "E"], ins "mov" ["u32"] [r "%acc", n 99],
   L "E", ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def world (body : List Stmt) : Option (LModule PTX.Instructions.Form × Machine) :=
  (link PTX.Instructions.decoder (modOf [kernel body])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After `k` steps: the position of the thread and its register `%acc`; or why a step
stopped. -/
def after (body : List Stmt) (k : Nat) : Option (Stop ⊕ (Option Nat × Option Nat)) :=
  (world body).map fun (m, M) =>
    match steps m k ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s =>
      match s.machine.thread? ⟨0, 0⟩ with
      | some t => .inr (t.top?.map (·.pc), (t.readReg ⟨1, ⟨u32, 1⟩⟩).map BitVec.toNat)
      | none   => .inr (none, none)

-- The first time round: the guard holds, and the thread is back at 2.
example : after loop 6 = some (.inr (some 2, some 3)) := by decide +kernel
example : after loop 10 = some (.inr (some 2, some 5)) := by decide +kernel
-- The third time the guard is false, and the thread goes on to 6.
example : after loop 14 = some (.inr (some 6, some 6)) := by decide +kernel
-- `bra.uni E` jumps over the `mov`.
example : after loop 15 = some (.inr (some 8, some 6)) := by decide +kernel
-- `ret` ends the thread.
example : after loop 16 = some (.inr (none, none)) := by decide +kernel

/-! A branch to a label with no instruction after it takes the thread past the end of the
body. The spec does not say what happens there, so the step stops as not defined
(`PTXLean/Core/Step/Basic.lean`). -/

def pastEnd : List Stmt := [ins "bra" [] [r "E"], ret, L "E"]

example : after pastEnd 1 =
    some (.inl (.failed (.unsupported "a jump to a position the function does not have"))) := by
  decide +kernel

end PTX.Tests.Instructions.Bra
