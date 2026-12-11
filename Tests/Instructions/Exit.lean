module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `exit`

What the decoder of `PTXLean/Instructions/Exit.lean` says, with an example for each probe
of `scripts/probes/instructions.sh` under the same name; and kernels with what an RTX
5090 did (`scripts/probes/trap.py`, under the same names).

These examples were in `Tests/Instructions/Trap.lean`, with those of `trap`, and were
moved here unchanged by the unit of `trap` (9.7.21.4).
-/

namespace PTX.Tests.Instructions.Exit

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- exit
example : verdict (ins "exit" [] [])
    = .accepted := by decide +kernel
-- exit-guard
example : verdict (ins "exit" [] [] (gd "%p"))
    = .accepted := by decide +kernel
-- exit-operand
example : verdict (ins "exit" [] [.atom (.ident "%r")])
    = .invalid := by decide +kernel
-- exit-modifier
example : verdict (ins "exit" ["uni"] [])
    = .invalid := by decide +kernel

/-! ### Kernels

The module has a `.global` array `w` of two words. Every kernel begins with

```
0  mov.u32 %t, %tid.x
1  setp.eq.u32 %p, %t, 1          // this is thread 1
2  setp.ne.u32 %q, %t, 0          // this is not thread 0
```

and ends with `ret`. A schedule names the threads by their number. -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt := [reg u32 "%t", reg u32 "%v", reg pred "%p", reg pred "%q"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "setp" ["eq", "u32"] [r "%p", r "%t", n 1],
   ins "setp" ["ne", "u32"] [r "%q", r "%t", n 0]]

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 8⟩], funcVars := [[]], funcs := [0x80000000] }

def world (body : List Stmt) (threads : Nat) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var (var .global u32 "w" [some 2]),
     kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {}, shared := [[]],
        frames := [List.replicate threads []] }).map (m, ·)

/-- Store `v` as word `k` of `w`. -/
def put (k v : Nat) (g : Option Guard := none) : List Stmt :=
  [ins "mov" ["u32"] [r "%v", n v],
   ins "st" ["global", "u32"] [.brackets [.atom (if k == 0 then .ident "w" else .sum "w" (.int (4 * k)))],
     r "%v"] g]

/-- The run of a kernel under a schedule: why it stopped; or whether every thread has
returned, and the two words of `w`. -/
def run (body : List Stmt) (threads : Nat) (schedule : List Nat) :
    Option (Stop ⊕ (Bool × List (Option Nat))) :=
  (world body threads).map fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (schedule.map fun t => ⟨0, t⟩) ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    =>
      .inr (s.machine.done, (List.range 2).map fun i =>
        ((s.machine.global.load (0x100000 + 4 * i) 4).toOption).map BitVec.toNat)

/-- Each thread of a list takes `k` steps, one thread after the other. -/
def each (k : Nat) (ts : List Nat) : List Nat := ts.flatMap (List.replicate k)

/-! #### `exit`

The thread is done, and the others go on. -/

-- `exit`: every thread but thread 0 exits before the store.
example : run ([ins "exit" [] [] (gd "%q")] ++ put 0 7 ++ put 1 9) 2 (each 4 [1] ++ each 9 [0])
    = some (.inr (true, [some 7, some 9])) := by decide +kernel
-- The thread that exited takes no further step.
example : run ([ins "exit" [] [] (gd "%q")] ++ put 0 7) 2 (each 5 [1])
    = some (.inl (.failed (.unsupported "a thread that is not at an instruction"))) := by
  decide +kernel
-- `exit and a barrier`: thread 1 exits, and the barrier thread 0 comes to completes
-- for it alone: "barriers exclusively waiting on arrivals from exited threads are always
-- released". The barrier is one of `barrier.sync`, which a thread may leave out; with
-- `bar.sync`, which every thread of the CTA is to execute, the exit of thread 1 has no
-- meaning.
example : run ([ins "exit" [] [] (gd "%q"), ins "barrier" ["sync"] [n 0]] ++ put 0 7) 2
      (each 4 [1] ++ each 9 [0])
    = some (.inr (true, [some 7, some 0])) := by decide +kernel
example : run ([ins "exit" [] [] (gd "%q"), ins "bar" ["sync"] [n 0]] ++ put 0 7) 2
      (each 4 [1] ++ each 6 [0])
    = some (.inl (.failed (.undefined (.violated
        "an aligned barrier that a thread exited without coming to")))) := by decide +kernel
-- While thread 1 has not exited, thread 0 waits.
example : run ([ins "exit" [] [] (gd "%q"), ins "barrier" ["sync"] [n 0]] ++ put 0 7) 2
      (each 6 [0])
    = some (.inl (.failed (.unsupported "a thread that waits at a barrier that is not complete"))) := by
  decide +kernel

end PTX.Tests.Instructions.Exit
