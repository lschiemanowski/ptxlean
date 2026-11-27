module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for the instruction set

`PTXLean/Instructions/Set.lean`: opcodes that no file defines, the type of an instruction
as a feature, and a kernel stepped with the instruction set.
-/

namespace PTX.Tests.Instructions.Set

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions


/-! ### More forms, valid and malformed

A decoder says `invalid` only of what is not PTX, and `undefined` only of what is. -/

-- opcode-not-defined: PART: an opcode of PTX that no file defines yet
example : verdict (ins "sub" ["u32"] [r "%r", r "%r", r "%r2"]) = .undefined := by decide +kernel
-- opcode-unknown: not an opcode of PTX
example : verdict (ins "frobnicate" ["u32"] [r "%r", r "%r"]) = .unknown := by decide +kernel

/-! ### The type of an instruction is a feature

A form names the type of its instruction as a feature, so a module is checked against the
target for the instructions it has, not only for the registers it declares. In the table
here `.f64` needs `sm_80`; the kernel declares only a `.b64` register and moves it with
`mov.f64`. (The real rule is that `.f64` needs `map_f64_to_f32` on `sm_10` to `sm_12`;
the feature table of the instruction library is not written yet.) -/

def tableF64 : FeatureTable := fun f =>
  if f.name == ".f64" then some [{ since := ⟨7, 0⟩, rule := .atLeast 80 }] else table f

def f64Move (sm : Nat) : Option CheckError :=
  match check tableF64 PTX.Instructions.decoder
      (modOf [kernel [reg b64 "%d", ins "mov" ["f64"] [r "%d", r "%d"], ret]] ⟨9, 2⟩ sm) with
  | .ok _    => none
  | .error e => some e

example : f64Move 75 = some (.unavailable "k" 0 ⟨".f64"⟩) := by decide +kernel
example : f64Move 80 = none := by decide +kernel

/-! ### A kernel, stepped with the instruction set

`mov`, `add` and `ret` as decoded from a kernel, executed by `Step.thread`: three threads,
each computing `r2 = 40 + %laneid`, and `ret` ending the thread. -/

def prog : List Stmt :=
  [reg u32 "%r0", reg u32 "%r1", reg u32 "%r2",
   ins "mov" ["u32"] [r "%r0", n 40], ins "mov" ["u32"] [r "%r1", r "%laneid"],
   ins "add" ["u32"] [r "%r2", r "%r0", r "%r1"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨3, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def world : Option (LModule PTX.Instructions.Form × Machine) :=
  (link PTX.Instructions.decoder (modOf [kernel prog])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [List.replicate 3 []] }).map (m, ·)

def steps (m : LModule PTX.Instructions.Form) (id : ThreadId) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m id s).bind (steps m id k)

/-- After `k` steps of a thread: whether it has ended, and its register `r2`; nothing if a
step stopped. -/
def after (k : Nat) (id : ThreadId) : Option (Option (Bool × Option Nat)) :=
  world.map fun (m, M) =>
    match steps m id k ⟨M, []⟩ with
    | .ok s    => (s.machine.thread? id).map fun (t : Thread) =>
        (t.done, (t.readReg ⟨2, ⟨u32, 1⟩⟩).map BitVec.toNat)
    | .error _ => none

example : world.isSome = true := by decide +kernel
-- Three instructions: `r2` is 40 plus the lane of the thread.
example : after 3 ⟨0, 2⟩ = some (some (false, some 42)) := by decide +kernel
example : after 3 ⟨0, 0⟩ = some (some (false, some 40)) := by decide +kernel
-- `ret` in the kernel function ends the thread, and its registers are gone with its call.
example : after 4 ⟨0, 2⟩ = some (some (true, none)) := by decide +kernel
-- A thread that has ended takes no step.
example : after 5 ⟨0, 2⟩ = some none := by decide +kernel

end PTX.Tests.Instructions.Set
