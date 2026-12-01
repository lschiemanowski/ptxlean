module

import PTXLean.Core
import Tests.Core.Step

/-!
# Checked examples for `PTXLean.Core.Run`

Schedules for the kernel and the toy instruction set of `Tests/Core/Step.lean`, in the
launch of `Tests/Core/Machine.lean` (4 by 2 CTAs of 3 by 2 threads). A thread of that
kernel exits with its eighth step.

The examples evaluate `Run.exec`, the run as executed, and `Machine.running`. That a run
is a behaviour (`Run.Behaves`) is a statement that is proved, not evaluated; one is in
`Tests/Instructions/Run.lean`, for the instructions that have laws.
-/

namespace PTX.Tests.Run

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables
open PTX.Tests.Machine (me)
open PTX.Tests.Step (world sem Res pcOf regOf r0 r1)

/-- Instruction 7 of the kernel, unless said otherwise. -/
def seven : Stmt := ins "mov" ["u32"] [r "r1", n 5]

/-- The state after a schedule from the start, seen through `g`. -/
def under {β : Type} (ids : Run.Schedule) (g : Exec → β) (last : Stmt := seven)
    (oracle : List Nat := []) : Option (Res β) :=
  (world last).map fun (m, M) =>
    match Run.exec sem m ids ⟨M, oracle⟩ with
    | .ok s      => .ok (g s)
    | .error why => .stopped why

/-- `k` steps of one thread. -/
def turns (id : ThreadId) (k : Nat) : Run.Schedule := List.replicate k id

def other : ThreadId := ⟨0, 0⟩

/-- Every thread of the launch. -/
def everyone : List ThreadId :=
  (List.range 8).flatMap fun c => (List.range 6).map fun t => ⟨c, t⟩

/-! ### Schedules -/

-- The empty schedule: nothing happens.
example : under [] (pcOf me) = some (.ok (some 0)) := by decide +kernel
-- Eight steps of one thread: it has exited and is not running. Before that it was.
example : under (turns me 7) (fun s => (pcOf me s, s.machine.running me))
    = some (.ok (some 8, true)) := by decide +kernel
example : under (turns me 8) (fun s => (pcOf me s, s.machine.running me))
    = some (.ok (none, false)) := by decide +kernel
-- A thread the launch does not have is not running.
example : under [] (fun s => (s.machine.running ⟨8, 0⟩, s.machine.running ⟨0, 6⟩))
    = some (.ok (false, false)) := by decide +kernel
-- A ninth step: as executed, the run stops, because the step of a thread that has exited
-- is not defined. It is not a behaviour of the launch, which the schedule of a behaviour
-- shows: every thread in it is running when its turn comes (`Run.behaves_cons`).
example : under (turns me 9) (pcOf me)
    = some (.stopped (.failed (.unsupported "a thread that is not at an instruction"))) := by
  decide +kernel

/-! ### Several threads -/

-- Two threads, in turns: each has its own position and registers.
example : under [me, other, me, me, other] (fun s => (pcOf me s, pcOf other s, regOf r0 me s, regOf r0 other s))
    = some (.ok (some 3, some 2, some 7, some 7)) := by decide +kernel
-- Threads that share nothing: the order of their steps does not matter. The whole state is
-- the same after one thread and then the other, and after the two in turns.
example : under (turns me 8 ++ turns other 8) id
    = under ((List.range 8).flatMap fun _ => [other, me]) id := by decide +kernel
-- A thread that takes no step is as it was (`Run.exec_thread_of_not_mem`), and the launch
-- record does not change (`Run.exec_launch`).
example : under (turns me 8) (fun s => (s.machine.thread? other, s.machine.launch))
    = under [] (fun s => (s.machine.thread? other, s.machine.launch)) := by decide +kernel
-- One schedule after another is the run of the first and then the run of the second
-- (`Run.exec_append`).
example : (world seven).map (fun (m, M) =>
      (Run.exec sem m (turns me 3 ++ [other, me]) ⟨M, []⟩).toOption)
    = (world seven).map (fun (m, M) =>
      ((Run.exec sem m (turns me 3) ⟨M, []⟩).bind (Run.exec sem m [other, me])).toOption) := by
  decide +kernel

/-! ### The end of a launch -/

-- No thread has exited after the steps of one thread; when every thread has taken its
-- eight steps the launch has ended, and no thread is running.
example : under (turns me 8) (fun s => s.machine.done) = some (.ok false) := by decide +kernel
example : under (everyone.flatMap fun id => turns id 8)
      (fun s => (s.machine.done, everyone.any s.machine.running))
    = some (.ok (true, false)) := by decide +kernel

/-! ### The oracle

The answers that are left go from one step to the next, whichever thread takes it. With
an instruction 7 that asks the oracle, the thread that comes to it first gets the first
answer. -/

example : under (turns me 8 ++ turns other 8) (fun s => s.oracle) (last := ins "mul" [] [])
    (oracle := [1, 1, 9]) = some (.ok [9]) := by decide +kernel
-- A thread asks with its seventh step. With the answer 0 the thread that asked ends where
-- it is (`Tests/Core/Step.lean`): that is the thread whose seventh step comes first.
example : under (turns me 6 ++ turns other 7 ++ [me]) (fun s => (pcOf other s, pcOf me s, s.oracle))
    (last := ins "mul" [] []) (oracle := [0, 1, 9]) = some (.ok (none, some 8, [9])) := by
  decide +kernel
example : under (turns other 6 ++ turns me 7 ++ [other]) (fun s => (pcOf other s, pcOf me s, s.oracle))
    (last := ins "mul" [] []) (oracle := [0, 1, 9]) = some (.ok (some 8, none, [9])) := by
  decide +kernel
-- No answer: there is no run.
example : under (turns me 7) (pcOf me) (last := ins "mul" [] []) = some (.stopped .noAnswer) := by
  decide +kernel

end PTX.Tests.Run
