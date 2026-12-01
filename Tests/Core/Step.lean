module

public import PTXLean.Core
public import Tests.Core.Machine
public import Tests.Core.Effect

/-!
# Checked examples for `PTXLean.Core.Step`

A kernel with guards and a branch, stepped for one thread of the launch of
`Tests/Core/Machine.lean` (4 by 2 CTAs of 3 by 2 threads). The instruction set is a toy
for the decoder of the linking examples, which decodes an instruction to itself: `mov`,
`add.u32`, `bra` and `ret`. It is an example, not an instruction definition. Two more
opcodes of that decoder stand in for kinds of instruction that are not built: here `setp`
clears a predicate and waits, and `mul` asks the oracle.
-/

@[expose] public section

namespace PTX.Tests.Step

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables
open PTX.Tests.Effect (move add mustBe)
open PTX.Tests.Machine (me)

/-! ### A kernel -/

def gd (name : String) (negated : Bool := false) : Option Guard := some { pred := name, negated }

/-- The kernel, with `last` as its instruction 7 and `tail` after it (a `ret` unless said
otherwise):

```
0      mov.pred p, 1
1  @p  mov.u32  r0, 7
2  @!p mov.u32  r0, 9
3      mov.u32  r1, 0
4  L:  add.u32  r1, r1, 1
5  @p  bra M
6      mov.u32  r0, 1000
7  M:  (last)
8      ret
```
-/
def items (last : Stmt) (tail : List Stmt := [ret]) : List Item :=
  [.var (var .global u32 "g" (init := [val (.int 7)])),
   .var (var .shared u32 "s" [some 4]),
   .var { var .shared b8 "dyn" [none] with linkage := .extern },
   .func { kind := .entry, name := "k", params := [par u64 "pbuf", par u32 "n"],
           body := some ([.decl (var .local u32 "t"), .decl (par u32 "arg"),
                         reg u32 "r0", reg u32 "r1", reg pred "p", reg pred "q",
                         ins "mov" ["pred"] [r "p", n 1],
                         ins "mov" ["u32"] [r "r0", n 7] (gd "p"),
                         ins "mov" ["u32"] [r "r0", n 9] (gd "p" true),
                         ins "mov" ["u32"] [r "r1", n 0],
                         L "L",
                         ins "add" ["u32"] [r "r1", r "r1", n 1],
                         ins "bra" [] [r "M"] (gd "p"),
                         ins "mov" ["u32"] [r "r0", n 1000],
                         L "M",
                         last] ++ tail) },
   func "f" (body := some [ret])]

/-- The toy instruction set. -/
def sem : Semantics LInstr where
  exec i :=
    match i.opcode, i.mods, i.operands with
    | "mov", [t], [.atom dst, .atom src] =>
      match DataType.ofName? t with
      | some t => move t dst src
      | none   => Sem.unsupported "not in the toy instruction set"
    | "add", ["u32"], [.atom dst, .atom a, .atom b] => add u32 dst a b
    | "bra", [], [.atom (.label pc)] => pure (.jump pc)
    | "ret", [], [] => pure .ret
    -- Stand-in for an instruction that waits: clear the predicate, go to phase 1.
    | "setp", [], [.atom p] => do Sem.write .pred p 0; pure (.phase 1)
    -- Stand-in for an instruction that asks the oracle for `true`: go on if it gets
    -- `true`, end the thread if not.
    | "mul", [], [] => do
      let b ← Sem.choose .bool (mustBe true)
      pure (if Code.bool.toNat b == 1 then .next else .exit)
    | _, _, _ => Sem.unsupported "not in the toy instruction set"

def r0 : RegRef := ⟨0, ⟨u32, 1⟩⟩
def r1 : RegRef := ⟨1, ⟨u32, 1⟩⟩

/-- The module with the given instruction 7, and the machine at the start. -/
def world (last : Stmt) (tail : List Stmt := [ret]) : Option (LModule LInstr × Machine) :=
  ((check table toy (modOf (items last tail))).toOption).bind fun m =>
    (Machine.init m (Machine.launch m) (Machine.start m (Machine.launch m))).map (m, ·)

/-- How a sequence of steps ended. -/
inductive Res (β : Type) where
  | ok (b : β)
  | stopped (why : Stop)
deriving DecidableEq, Repr

/-- Take `k` steps of a thread. -/
def steps (m : LModule LInstr) (id : ThreadId) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread sem m id s).bind (steps m id k)

/-- The state after `k` steps of a thread from the start, seen through `g`. -/
def after {β : Type} (k : Nat) (g : Exec → β) (last : Stmt := ins "mov" ["u32"] [r "r1", n 5])
    (id : ThreadId := me) (tail : List Stmt := [ret]) (oracle : List Nat := []) :
    Option (Res β) :=
  (world last tail).map fun (m, M) =>
    match steps m id k ⟨M, oracle⟩ with
    | .ok s      => .ok (g s)
    | .error why => .stopped why

def regOf (r : RegRef) (id : ThreadId := me) (s : Exec) : Option Nat :=
  ((s.machine.thread? id).bind (·.readReg r)).map (·.toNat)

/-- Where a thread is: the position of its instruction, or nothing if it has exited. -/
def pcOf (id : ThreadId := me) (s : Exec) : Option Nat :=
  ((s.machine.thread? id).bind (·.top?)).map (·.pc)

/-- The position and the two registers of the thread. -/
def see (s : Exec) : Option Nat × Option Nat × Option Nat := (pcOf me s, regOf r0 me s, regOf r1 me s)

example : (world ret).isSome = true := by decide +kernel

/-! ### Steps -/

-- At the start the thread is at instruction 0 and no register has a value.
example : after 0 see = some (.ok (some 0, none, none)) := by decide +kernel
-- A guard that holds: the instruction is executed. One that does not: it is skipped, and
-- the thread goes on.
example : after 2 see = some (.ok (some 2, some 7, none)) := by decide +kernel
example : after 3 see = some (.ok (some 3, some 7, none)) := by decide +kernel
-- An addition, then a branch that is taken: instruction 6 is not executed.
example : after 5 see = some (.ok (some 5, some 7, some 1)) := by decide +kernel
example : after 6 see = some (.ok (some 7, some 7, some 1)) := by decide +kernel
example : after 7 see = some (.ok (some 8, some 7, some 5)) := by decide +kernel
-- `ret` in the kernel ends the thread: it has no call left and no local memory.
example : after 8 (fun s => (pcOf me s, (s.machine.thread? me).map fun t => (t.done, t.local.regions.length)))
    = some (.ok (none, some (true, 0))) := by decide +kernel
-- A thread that has exited takes no step.
example : after 9 see
    = some (.stopped (.failed (.unsupported "a thread that is not at an instruction"))) := by
  decide +kernel

-- A guard that was never written: undefined behaviour, with the register as the reason.
example : after 7 see (last := ins "mov" ["u32"] [r "r1", n 5] (gd "q"))
    = some (.stopped (.failed (.undefined (.unwritten ⟨3, ⟨pred, 1⟩⟩)))) := by decide +kernel
-- A step of one thread moves that thread and no other.
example : after 1 (fun s => (pcOf ⟨0, 0⟩ s, pcOf me s)) (id := ⟨0, 0⟩)
    = some (.ok (some 1, some 0)) := by decide +kernel
-- A branch back: the loop body runs again.
example : after 8 (fun s => (pcOf me s, regOf r1 me s)) (last := ins "bra" [] [r "L"])
    = some (.ok (some 5, some 2)) := by decide +kernel

-- The end of a function body: without the final `ret` the thread is past the last
-- instruction after seven steps, and the next step has no semantics in the model.
example : after 7 (pcOf me) (tail := []) = some (.ok (some 8)) := by decide +kernel
example : after 8 (pcOf me) (tail := [])
    = some (.stopped (.failed (.unsupported "a thread that is not at an instruction"))) := by
  decide +kernel

/-! ### Phases

A guard decides whether an instruction is entered. The stand-in at instruction 7 is
guarded by `p`, clears `p` and goes to phase 1. How a form says what it does in a later
phase is not settled, so the thread takes no further step; it does not read the guard
again and skip what it has begun. -/

/-- The position and phase of the thread. -/
def phaseOf (s : Exec) : Option (Nat × Nat) :=
  ((s.machine.thread? me).bind (·.top?)).map fun f => (f.pc, f.phase)

example : after 7 phaseOf (last := ins "setp" [] [r "p"] (gd "p")) = some (.ok (some (7, 1))) := by
  decide +kernel
example : after 8 phaseOf (last := ins "setp" [] [r "p"] (gd "p"))
    = some (.stopped (.failed (.unsupported "an instruction in a phase after the first"))) := by
  decide +kernel

/-! ### The oracle

`Step.thread` is the step as executed: it takes what the oracle says. The stand-in at
instruction 7 asks for `true`. With the answer 1 the thread goes on. With the answer 0
the step is taken all the same, and the thread ends: this step is a run, but not a
behaviour of the program (`Step.Behaves`, `Step.behaves_ok_iff`), because the oracle did
not respect what was asked. With no answer there is no run. -/

example : after 7 (fun s => (pcOf me s, s.oracle)) (last := ins "mul" [] []) (oracle := [1, 9])
    = some (.ok (some 8, [9])) := by decide +kernel
example : after 7 (fun s => (pcOf me s, s.oracle)) (last := ins "mul" [] []) (oracle := [0, 9])
    = some (.ok (none, [9])) := by decide +kernel
example : after 7 (pcOf me) (last := ins "mul" [] []) = some (.stopped .noAnswer) := by
  decide +kernel
-- An instruction that is skipped asks nothing: under a guard that does not hold, the
-- oracle is not used (`Step.admitted_guarded`).
example : after 7 (fun s => (pcOf me s, s.oracle)) (last := ins "mul" [] [] (gd "p" true))
    (oracle := [0, 9]) = some (.ok (some 8, [0, 9])) := by decide +kernel

/-! ### What a step leaves alone -/

-- The other threads, the launch and the memory are as before; the CTA of the thread has
-- started, the others have not (`Step.thread_thread_of_ne`, `thread_launch`,
-- `thread_started`).
example : after 7 (fun s => (s.machine.thread? ⟨5, 3⟩, s.machine.launch, s.machine.global))
    = (world (ins "mov" ["u32"] [r "r1", n 5])).map (fun (_, M) =>
        .ok (M.thread? ⟨5, 3⟩, M.launch, M.global)) := by decide +kernel
example : after 1 (fun s => (s.machine.ctaStarted 5, s.machine.ctaStarted 4, s.machine.ctaLive 5))
    = some (.ok (true, false, true)) := by decide +kernel
example : after 0 (fun s => s.machine.ctaStarted 5) = some (.ok false) := by decide +kernel
-- Two threads step independently: each has its own position and registers.
example : (world ret).map (fun (m, M) =>
      match (steps m me 2 ⟨M, []⟩).bind (steps m ⟨5, 3⟩ 1) with
      | .ok s => (pcOf me s, pcOf ⟨5, 3⟩ s, regOf r0 me s, regOf r0 ⟨5, 3⟩ s)
      | .error _ => (none, none, none, none))
    = some (some 2, some 1, some 7, none) := by decide +kernel

/-! ### Control -/

/-- A thread in a call of the kernel, at instruction 3. -/
def th : Option (LModule LInstr × Thread) :=
  (world ret).bind fun (m, M) => (M.thread? me).map fun t => (m, t.modifyTop (·.jump 3))

def ctl (c : Control) : Option (Res (Option (Nat × Nat))) :=
  th.map fun (m, t) =>
    match Step.control m windows t c [] with
    | .ok (t', _) => .ok (t'.top?.map fun f => (f.pc, f.phase))
    | .error why => .stopped why

example : ctl .next = some (.ok (some (4, 0))) := by decide +kernel
example : ctl (.jump 8) = some (.ok (some (8, 0))) := by decide +kernel
-- A position the function does not have.
example : ctl (.jump 9)
    = some (.stopped (.failed (.unsupported "a jump to a position the function does not have"))) := by
  decide +kernel
-- A phase keeps the position; going on resets it.
example : ctl (.phase 1) = some (.ok (some (3, 1))) := by decide +kernel
example : th.map (fun (m, t) => ((Step.control m windows t (.phase 1) []).bind fun (t', _) =>
      Step.control m windows t' .next []).toOption.bind fun (t', _) =>
        t'.top?.map fun f => (f.pc, f.phase))
    = some (some (4, 0)) := by decide +kernel
example : ctl .exit = some (.ok none) := by decide +kernel
example : ctl .ret = some (.ok none) := by decide +kernel
-- Only a call asks the oracle: the other control results leave its answers as they are.
example : th.map (fun (m, t) => (Step.control m windows t .next [5, 6]).toOption.map (·.2))
    = some (some [5, 6]) := by decide +kernel
-- A call of a function the module does not have. (Calls that are made are in
-- `Tests/Instructions/Call.lean`, with the instruction set that has `call`.)
example : ctl (.call { func := 9 })
    = some (.stopped (.failed (.unsupported "a call of a function the module does not have"))) := by
  decide +kernel

end PTX.Tests.Step
