module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `trap`

What the decoder of `PTXLean/Instructions/Trap.lean` says, with an example for each probe
of `scripts/probes/instructions.sh` under the same name; and kernels with what an RTX
5090 did (`scripts/probes/trap.py`, under the same names). The examples of `exit`, which
were here with those of `trap`, are in `Tests/Instructions/Exit.lean`.
-/

namespace PTX.Tests.Instructions.Trap

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- trap
example : verdict (ins "trap" [] [])
    = .accepted := by decide +kernel
-- trap-guard
example : verdict (ins "trap" [] [] (gd "%p"))
    = .accepted := by decide +kernel
-- trap-guard-negated
example : verdict (ins "trap" [] [] (gd "%p" true))
    = .accepted := by decide +kernel
-- trap-operand
example : verdict (ins "trap" [] [.atom (.ident "%r")])
    = .invalid := by decide +kernel
-- trap-constant
example : verdict (ins "trap" [] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- trap-modifier
example : verdict (ins "trap" ["uni"] [])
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

def regs : List Stmt :=
  [reg u32 "%t", reg u32 "%v", reg pred "%p", reg pred "%q", reg pred "%n"]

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

/-! #### `trap`

The launch stops with the step that executes it, as a failure of its own kind: not
undefined, and not something the model has no semantics for. -/

-- `trap`: one thread.
example : run [ins "trap" [] []] 1 (each 4 [0]) = some (.inl (.failed .aborted)) := by
  decide +kernel
-- `trap, for one thread`: thread 1 of two executes it. Thread 0 can run to its end
-- first, having stored; the launch stops all the same when thread 1 gets there.
example : run ([ins "trap" [] [] (gd "%p")] ++ put 0 7) 2 (each 7 [0] ++ each 4 [1])
    = some (.inl (.failed .aborted)) := by decide +kernel
example : run ([ins "trap" [] [] (gd "%p")] ++ put 0 7) 2 (each 4 [1])
    = some (.inl (.failed .aborted)) := by decide +kernel
-- Before thread 1 gets there the run is like any other.
example : run ([ins "trap" [] [] (gd "%p")] ++ put 0 7) 2 (each 7 [0] ++ each 3 [1])
    = some (.inr (false, [some 7, some 0])) := by decide +kernel
-- `trap, for no thread`: the guard fails for every thread, and the launch ends.
example : run ([ins "trap" [] [] (gd "%p")] ++ put 0 7) 1 (each 7 [0])
    = some (.inr (true, [some 7, some 0])) := by decide +kernel
-- `trap, for no thread of 32`: the guard holds for no thread of several (two here, 32 in
-- the probe), and the launch ends as without the `trap`.
example : run ([ins "setp" ["gt", "u32"] [r "%n", r "%t", n 31], ins "trap" [] [] (gd "%n")]
      ++ put 0 7) 2 (each 8 [0] ++ each 8 [1])
    = some (.inr (true, [some 7, some 0])) := by decide +kernel
-- `trap after a store`: the store was made, and the launch is stopped; no state is
-- left to ask about.
example : run (put 0 7 ++ [ins "trap" [] []]) 1 (each 6 [0])
    = some (.inl (.failed .aborted)) := by decide +kernel

end PTX.Tests.Instructions.Trap
