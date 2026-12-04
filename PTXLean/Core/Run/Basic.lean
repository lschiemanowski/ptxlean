module

public import PTXLean.Core.Step

/-!
# Runs: definitions

A run is a sequence of steps from a state. Which thread takes the next step is not the
program's choice. It is given with the run, as the oracle's answers are: a **schedule** is
the list of the threads that step, in order.

```
Run.exec     the run as executed: one `Step.step` for each thread of the schedule
Run.Behaves  what a launch can do: a run in which every step is a behaviour of a thread
             that is running and can step
Run.Completes, Run.Ends, Run.Fails
             a behaviour after which every thread has exited; that there is one; that
             there is a behaviour that fails
Run.Reaches  a behaviour of `k` steps of one thread, from one state to another
```

**Executed and allowed.** `Run.exec` takes whatever the schedule and the oracle say, as
`Step.step` takes whatever the oracle says. `Run.Behaves` is the statement about the
program: each thread of the schedule was running and could step when its turn came, and
each step is a behaviour (`Step.Takes`), so the oracle respected what the instructions
asked of it. A schedule that names a thread that has exited, one the launch does not
have, or one that waits for another thread, is no behaviour, although `Run.exec` gives it
an outcome (a step of such a thread stops as not defined). There is one implementation of
a step, and `Run.Behaves` is `Run.exec` together with these conditions, as `Step.Takes`
is `Step.step` together with its condition.

**A thread of the schedule names a step, and a step can advance several threads.** At a
collective instruction the threads its mask names step together (`Step.step`), and the
schedule names that step by any one of them: the step is the same. So a thread that is
not in a schedule may have been advanced, by a step of its group that another member
named. `Step.movers` are the threads a step can change: those it advances, and for a
barrier that completes also the threads whose arrival it takes without moving them, one
that has gone on and one that has exited among them. A thread no step of a run changes is
as it was (`Run.Unmoved`, `Run.exec_thread_of_unmoved`). In a module without
a collective instruction and without an instruction a thread can wait at (a barrier)
every step advances the thread that names it and no other (`Step.Plain`).

**Waiting.** A thread at a collective instruction cannot step until the threads it names
have arrived (`Step.ready`). A schedule that names it before that is no behaviour: it
cannot make a launch fail while the thread it waits for could still step. If that thread
never arrives, no schedule goes on from there with the waiting thread, and the launch
does not end.

**A schedule is the steps taken.** A run that fails ends there: the schedule of a
behaviour that fails has the failing step as its last. So the schedule of a behaviour says
how many steps were taken and by whom, and nothing else.

**Prefixes and whole launches.** `Run.Behaves` is about a prefix of an execution: the
empty schedule is a behaviour of every state, and a schedule can stop in the middle of a
loop. A statement about what a kernel computes is about `Run.Completes`: a behaviour that
does not fail and after which every thread has exited. After that no thread is running,
so a completed run cannot be continued.

**The oracle** is part of the state, so the answers that are left go from one step to the
next. A statement about every behaviour of a launch quantifies over the schedule and over
the oracle of the first state.

**One thread.** In a launch of one thread the schedule is determined by its length, a
launch that ends does so in one state, and every behaviour is a prefix of that run
(`Run/Lemmas.lean`). No fairness is needed for that.

A thread that waits at a barrier is resumed by a step in a later phase of its instruction,
and the step that completes a barrier moves every thread that waited there (`Step.resume`).
Not here, and outside this version (`docs/design.md`, 11): steps of the environment, and
fairness. Nothing says that every thread that can step is given a turn, so no statement
says that a launch of several threads ends; `Trust.Runs` says that it can.
-/

@[expose] public section

namespace PTX

universe u

namespace Run

variable {Form : Type u}

/-- The threads that step, in order. -/
abbrev Schedule := List ThreadId

/-- The run as executed: the threads of the schedule each take a step, alone or with their
group, in order. It stops with the first step that stops. -/
def exec (sem : Semantics Form) (m : LModule Form) : Schedule → Exec → Except Stop Exec
  | [], s        => .ok s
  | id :: ids, s => (Step.step sem m id s).bind (exec sem m ids)

/-- The schedule and the oracle are ones the launch can have: each thread is running and
can step when its turn comes, the oracle respected what the step asked, and a step that
stops is the last. -/
def Admitted (sem : Semantics Form) (m : LModule Form) : Schedule → Exec → Prop
  | [], _        => True
  | id :: ids, s =>
    s.machine.running id = true ∧ Step.ready sem m id s = true ∧ Step.Allowed sem m id s ∧
      (∀ s1, Step.step sem m id s = .ok s1 → Admitted sem m ids s1) ∧
      (∀ e, Step.step sem m id s = .error e → ids = [])

/-- What a launch can do from a state: under this schedule it came to this state, or
failed with this failure at its last step. That the oracle has no answer is not among the
outcomes. -/
def Behaves (sem : Semantics Form) (m : LModule Form) (ids : Schedule) (s : Exec)
    (out : Except Failure Exec) : Prop :=
  Admitted sem m ids s ∧ exec sem m ids s = out.mapError .failed

/-- The launch ran to its end under this schedule: it did not fail, and every thread has
exited. -/
def Completes (sem : Semantics Form) (m : LModule Form) (ids : Schedule) (s s' : Exec) : Prop :=
  Behaves sem m ids s (.ok s') ∧ s'.machine.done = true

/-- The launch can end in the state `s'`. -/
def Ends (sem : Semantics Form) (m : LModule Form) (s s' : Exec) : Prop :=
  ∃ ids, Completes sem m ids s s'

/-- The launch can fail with `f`. -/
def Fails (sem : Semantics Form) (m : LModule Form) (s : Exec) (f : Failure) : Prop :=
  ∃ ids, Behaves sem m ids s (.error f)

/-- **Thread `id` gets from `s` to `s'` by `k` steps of its own**: the schedule of `k`
steps of that thread has that behaviour. Steps one after the other add up
(`Reaches.trans`), which is how a proof goes through a program. -/
def Reaches (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (k : Nat) (s s' : Exec) :
    Prop :=
  Behaves sem m (List.replicate k id) s (.ok s')

/-- No step of the run changes thread `id'`: it is not among the threads any step of the
schedule can change (`Step.movers`). -/
def Unmoved (sem : Semantics Form) (m : LModule Form) (id' : ThreadId) : Schedule → Exec → Prop
  | [], _        => True
  | id :: ids, s =>
    id' ∉ Step.movers sem m id s ∧ ∀ s1, Step.step sem m id s = .ok s1 → Unmoved sem m id' ids s1

/-- No thread but `id` is running. -/
def Sole (M : Machine) (id : ThreadId) : Prop :=
  ∀ id', id' ≠ id → M.running id' = false

end Run

end PTX
