module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `exit`

What the decoder of `PTXLean/Instructions/Exit.lean` says, with an example for each probe
of `scripts/probes/instructions.sh` under the same name; and kernels, each under the name
of a kernel of `scripts/probes/exit.py` that computes the same on an RTX 5090, with two
threads where the probe has 32. The probe's kernel `exit and bar.sync`, which the model
does not give a result for, has its example here too.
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

The module has a `.global` array `w` of four words, a device function `quit` whose body is
`exit; ret;` and a device function `back` whose body is `ret;`. Every kernel begins with

```
0  mov.u32 %t, %tid.x
1  setp.eq.u32 %p, %t, 1          // this is thread 1
2  setp.ne.u32 %q, %t, 0          // this is not thread 0
3  mov.u32 %v, 1
```

and ends with `ret`. Thread `t` stores its word "after" as word `t` of `w` and its word
"before" as word `2 + t`, as the probe stores them as words `t` and `64 + t` of its
buffer. A schedule names the threads by their number. -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u32 "%t", reg u32 "%v", reg pred "%p", reg pred "%q", reg pred "%n", reg u64 "%a",
   reg u64 "%b"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "setp" ["eq", "u32"] [r "%p", r "%t", n 1],
   ins "setp" ["ne", "u32"] [r "%q", r "%t", n 0], ins "mov" ["u32"] [r "%v", n 1]]

/-- The thread stores 1 as word `k + t` of `w`, where `t` is its number: four steps. -/
def store (k : Nat) : List Stmt :=
  [ins "mul" ["wide", "u32"] [r "%a", r "%t", n 4], ins "mov" ["u64"] [r "%b", r "w"],
   ins "add" ["u64"] [r "%a", r "%b", r "%a"],
   ins "st" ["global", "u32"]
     [.brackets [.atom (if k == 0 then .ident "%a" else .sum "%a" (.int (4 * k)))], r "%v"]]

def after : List Stmt := store 0
def before : List Stmt := store 2

def quit : Item := func "quit" (body := some [ins "exit" [] [], ret])
def back : Item := func "back" (body := some [ret])

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 16⟩], funcVars := [[], [], []],
    funcs := [0x80000000, 0x80000100, 0x80000200] }

def world (body : List Stmt) (threads : Nat) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var (var .global u32 "w" [some 4]), quit, back,
     kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 2, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {}, shared := [[]],
        frames := [List.replicate threads []] }).map (m, ·)

/-- The run of a kernel under a schedule: why it stopped; or whether every thread has
ended, and the four words of `w`. -/
def run (body : List Stmt) (threads : Nat) (schedule : List Nat) :
    Option (Stop ⊕ (Bool × List (Option Nat))) :=
  (world body threads).map fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (schedule.map fun t => ⟨0, t⟩) ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    =>
      .inr (s.machine.done, (List.range 4).map fun i =>
        ((s.machine.global.load (0x100000 + 4 * i) 4).toOption).map BitVec.toNat)

/-- Each thread of a list takes `k` steps, one thread after the other. -/
def each (k : Nat) (ts : List Nat) : List Nat := ts.flatMap (List.replicate k)

def exitI (g : Option Guard := none) : Stmt := ins "exit" [] [] g

/-! #### One thread

"Ends execution of a thread": the thread is done, and the launch ends. -/

-- `exit`: the thread exits before its store; it is done after five steps.
example : run ([exitI] ++ after) 1 (each 5 [0])
    = some (.inr (true, [some 0, some 0, some 0, some 0])) := by decide +kernel
-- The thread that exited takes no further step.
example : run ([exitI] ++ after) 1 (each 6 [0])
    = some (.inl (.failed (.unsupported "a thread that is not at an instruction"))) := by
  decide +kernel
-- `exit between two stores`: what the thread stored before stays; the store after is not
-- made.
example : run (before ++ [exitI] ++ after) 1 (each 9 [0])
    = some (.inr (true, [some 0, some 0, some 1, some 0])) := by decide +kernel

/-! #### Several threads

The thread that executes `exit` is done, and the others go on. Under a guard that does
not hold it does nothing (the core skips it). -/

-- `exit, for one thread of 32`: thread 1 exits; thread 0 goes on and stores.
example : run ([exitI (gd "%p")] ++ after) 2 (each 5 [1] ++ each 10 [0])
    = some (.inr (true, [some 1, some 0, some 0, some 0])) := by decide +kernel
-- The same with thread 0 first: the order does not matter.
example : run ([exitI (gd "%p")] ++ after) 2 (each 10 [0] ++ each 5 [1])
    = some (.inr (true, [some 1, some 0, some 0, some 0])) := by decide +kernel
-- `exit, for every thread of 32`: nothing is stored, and the launch ends.
example : run ([exitI] ++ after) 2 (each 5 [0, 1])
    = some (.inr (true, [some 0, some 0, some 0, some 0])) := by decide +kernel
-- `exit, for some threads`: both store before; thread 0 exits, thread 1 goes on.
example : run (before ++ [ins "setp" ["lt", "u32"] [r "%n", r "%t", n 1], exitI (gd "%n")] ++
      after) 2 (each 10 [0] ++ each 15 [1])
    = some (.inr (true, [some 0, some 1, some 1, some 1])) := by decide +kernel
-- `exit, for no thread`: the guard holds for no thread, and both store.
example : run ([ins "setp" ["gt", "u32"] [r "%n", r "%t", n 31], exitI (gd "%n")] ++ after) 2
      (each 11 [0, 1])
    = some (.inr (true, [some 1, some 1, some 0, some 0])) := by decide +kernel

/-! #### In a called function

`exit` ends the thread, not the call: the thread does not come back to the kernel. With
`ret` in its place the call returns. -/

-- `exit in a called function`: thread 1 calls `quit` and exits there.
example : run ([ins "call" [] [r "quit"] (gd "%p")] ++ after) 2 (each 6 [1] ++ each 10 [0])
    = some (.inr (true, [some 1, some 0, some 0, some 0])) := by decide +kernel
-- `ret in a called function`: thread 1 calls `back`, comes back and stores.
example : run ([ins "call" [] [r "back"] (gd "%p")] ++ after) 2 (each 11 [1] ++ each 10 [0])
    = some (.inr (true, [some 1, some 1, some 0, some 0])) := by decide +kernel

/-! #### A barrier

"Barriers exclusively waiting on arrivals from exited threads are always released" is the
kernel's rule for a barrier (`Step.participants`, `Step.barrierOpen`): a barrier without a
count is complete when every thread of the CTA that has not exited has arrived. -/

-- `exit and barrier.sync`: thread 1 exits, and the barrier thread 0 comes to completes for
-- it alone. `barrier.sync` is not aligned, so a thread may leave it out.
example : run ([exitI (gd "%q"), ins "barrier" ["sync"] [n 0]] ++ after) 2
      (each 5 [1] ++ each 12 [0])
    = some (.inr (true, [some 1, some 0, some 0, some 0])) := by decide +kernel
-- While thread 1 has not exited, thread 0 waits.
example : run ([exitI (gd "%q"), ins "barrier" ["sync"] [n 0]] ++ after) 2 (each 7 [0])
    = some (.inl (.failed (.unsupported "a thread that waits at a barrier that is not complete"))) := by
  decide +kernel
-- `exit and bar.sync`: `bar.sync` is aligned, and every thread of the CTA is to execute
-- it; the model of `bar` (9.7.15.1, `part`) makes one that a thread exited without coming
-- to undefined behaviour. The probe shows that on the device the others get past it,
-- which undefined behaviour allows.
example : run ([exitI (gd "%p"), ins "bar" ["sync"] [n 0]] ++ after) 2
      (each 5 [1] ++ each 7 [0])
    = some (.inl (.failed (.undefined (.violated
        "an aligned barrier that a thread exited without coming to")))) := by decide +kernel

end PTX.Tests.Instructions.Exit
