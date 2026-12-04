module

public import PTXLean.Core.InstrDef
public import PTXLean.Core.Interp
public import PTXLean.Core.Step.Call

/-!
# Steps: definitions

One step of one thread: it executes the instruction it is at, as one transition.

```
Step.thread
├─ find the instruction the thread is at
├─ record that its CTA has started
├─ run the program of the instruction     (the instruction set says what it is)
│    └─ under its guard                   (the kernel handles guards)
└─ apply the control result to the thread (next, jump, phase, call, ret, exit)
```

**Atomic.** A step gives the state after the whole instruction, or stops. If the program
stops anywhere, nothing of it is kept.

**Guards.** A guard is a predicate register or a special register that is a predicate,
possibly negated (`@p`, `@!p`). The kernel reads it, as any instruction reads an operand
of type `.pred`; if it is false the instruction is skipped and the thread goes to the next
one. A guard that was never written is undefined behaviour. A guard decides whether an
instruction is entered: it is read when the thread comes to the instruction, not again
while the instruction is in progress.

**Phases.** An instruction that waits stays where it is, in a later phase (`phase k`).
A form does not say what it does in a later phase (`InstrDef.lean`): what moves such a
thread on is the kernel's, for the forms that wait (`Semantics.waits`): the barriers of a
CTA and the barrier of a cluster (`resume`, below). A thread in a later phase of any
other form takes no step: it stops as `unsupported`. Running the program of the
instruction again would be wrong twice over: it is the program of the first phase, and
it would read the guard again.

**Behaviours.** `Step.thread` is the step as executed: it takes whatever the oracle says.
`Step.Behaves` is what a step can do: the oracle respected what the instruction asked of
it, and the step ended in this state or with this failure (of the instruction, or of
applying its control result). A step for which the oracle has no answer is no behaviour.
An instruction that is skipped asks nothing of the oracle.

**Control.** The program of an instruction ends with one control result
(`Effect/Basic.lean`), and the kernel applies it to the thread:

* `next`: to the next instruction;
* `jump pc`: to the instruction at `pc` of the current function, which must exist;
* `phase k`: stay at the instruction, in phase `k` (see below);
* `call c`: the kernel makes the call (`Step.call`, in `Step/Call.lean`): the callee
  gets a frame and its arguments, and the thread is at its first instruction. Where the
  frame variables of the callee are is asked of the oracle, so applying a control result
  can use up answers;
* `ret`: in the kernel function the thread ends (9.7.14.6: "a return instruction executed
  in a top-level entry routine will terminate thread execution"); from a call, the return
  values go to the caller, which goes on after its `call` (`Step.ret`);
* `exit`: the thread ends.

A thread that ends gives up its calls and its local memory.

**The end of a function body.** A thread that has gone past the last instruction of a body
is not at an instruction, and a step stops as `unsupported`. The spec does not say what
happens there. `ptxas` accepts a kernel without a final `ret`, and on an RTX 5090 it ends
like one with it; the core makes no rule of that.

**A step of a group** (`step`, `group`). A collective form (`Semantics.collective`) is
executed by the threads its mask names, together and in one step: every one of them reads
what it brings, and then every one does its part with what the others brought. So a
thread never sees a register another thread has already written in the same step. The
step is named by any one of its members. Until all of them have arrived it cannot be
taken (`ready`). `movers` are the threads a step advances.

Not here yet: steps of the environment, and groups other than the lanes of a warp.
-/

@[expose] public section

namespace PTX

universe u

/-- The operand a guard reads. -/
def PredRef.atom : PredRef → LAtom
  | .reg r  => .reg r
  | .sreg r => .sreg r

namespace Step

variable {Form : Type u}

/-- A program under a guard: it runs if there is no guard or the guard holds; otherwise
the instruction is skipped. The pair is the predicate and whether it is negated. -/
def guarded (g : Option (PredRef × Bool)) (p : Prog Eff Control) : Prog Eff Control :=
  match g with
  | none => p
  | some (ref, negated) =>
    (Sem.read .pred ref.atom).bind fun v => if (v != 0) != negated then p else .pure .next

/-- What a thread does at an instruction: the program the instruction set gives its form,
under its guard. -/
def program (sem : Semantics Form) (st : LStmt Form) : Prog Eff Control :=
  guarded st.guard (sem.exec st.form)

/-- The number of instructions of the function the thread is in. -/
def bodyLength (m : LModule Form) (t : Thread) : Nat :=
  ((t.top?.bind fun f => m.funcs[f.func]?.bind (·.body)).map (·.length)).getD 0

/-- Apply the control result of an instruction to the thread that executed it, with the
answers the oracle has left: the thread afterwards, and the answers still left. Only a
call asks the oracle; `w` are the windows of the launch, which say where a frame can
be. -/
def control (m : LModule Form) (w : Windows) (t : Thread) (c : Control) (o : List Nat) :
    Except Stop (Thread × List Nat) :=
  match c with
  | .next    => .ok (t.modifyTop (·.advance), o)
  | .jump pc =>
    if pc < bodyLength m t then .ok (t.modifyTop (·.jump pc), o)
    else Interp.unsupported "a jump to a position the function does not have"
  | .phase k => .ok (t.modifyTop fun f => { f with phase := k }, o)
  | .call c  => call m w t c o
  | .ret     => (ret m t).map (·, o)
  | .exit    => .ok (t.halt, o)

/-- The instruction thread `id` is at. -/
def stmt? (m : LModule Form) (M : Machine) (id : ThreadId) : Option (LStmt Form) :=
  (M.thread? id).bind (·.stmt? m)

/-- The phase thread `id` is in at its instruction; 0 when it has just come to it. -/
def phase (M : Machine) (id : ThreadId) : Nat :=
  (((M.thread? id).bind (·.top?)).map (·.phase)).getD 0

/-- The state a step of thread `id` begins from: its CTA has started. -/
def enter (id : ThreadId) (s : Exec) : Exec :=
  { s with machine := s.machine.markStarted id.cta }

/-- One step of thread `id`: it executes the instruction it is at. -/
def thread (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    Except Stop Exec :=
  match stmt? m s.machine id with
  | none    => Interp.unsupported "a thread that is not at an instruction"
  | some st =>
    if phase s.machine id = 0 then
      (Interp.exec m id (program sem st) (enter id s)).bind fun (c, s') =>
        (Interp.thread id s').bind fun t =>
          (control m s'.machine.launch.layout.windows t c s'.oracle).map fun (t', o) =>
            { Interp.setThread id t' s' with oracle := o }
    else Interp.unsupported "an instruction in a phase after the first"

/-! ## A step of a group

A collective form is executed by the threads its mask names, in one step. Any of them can
be the one a schedule names: the step is the same. -/

/-- The instruction set that executes the program `p` whatever the form: how a thread
that takes part in a group step is made to run its accept. -/
def acting (p : Prog Eff Control) : Semantics Form := { exec := fun _ => p }

/-- The collective instruction thread `id` is at, if it is at one. -/
def collective? (sem : Semantics Form) (m : LModule Form) (M : Machine) (id : ThreadId) :
    Option (LStmt Form × Collective) :=
  (stmt? m M id).bind fun st =>
    if phase M id = 0 then (sem.collective st.form).map (st, ·) else none

/-- What a program of thread `j` says, without executing it: nothing changes, and the
oracle is not asked. This is how the kernel reads a guard, the terms and the offer of a
thread at a collective instruction, of which it does not yet know whether it takes part.
A program that asks the oracle here has no meaning: there would be an answer that nothing
uses up and nothing holds to what was asked. -/
def peek {α : Type} (m : LModule Form) (j : ThreadId) (p : Prog Eff α) (s : Exec) :
    Except Stop α :=
  match Interp.exec m j p { s with oracle := [] } with
  | .ok (a, _)        => .ok a
  | .error .noAnswer  =>
    Interp.unsupported "a collective instruction that asks the oracle before its threads have met"
  | .error (.failed f) => .error (.failed f)

/-- Whether the guard of the instruction holds for thread `id`. -/
def guardHolds (m : LModule Form) (id : ThreadId) (st : LStmt Form) (s : Exec) :
    Except Stop Bool :=
  match st.guard with
  | none => .ok true
  | some (ref, negated) =>
    (peek m id (Sem.read .pred ref.atom) s).map fun v => (v != 0) != negated

/-- The threads of the warp of `id` at the lanes the mask names that are running, in the
order of their lanes. A lane with no thread, or with one that has exited, is left out:
"all non-exited threads corresponding to `membermask`". -/
def named (M : Machine) (id : ThreadId) (mask : Nat) : List ThreadId :=
  ((List.range warpSize).filter (mask.testBit ·)).filterMap fun i =>
    let j : ThreadId := ⟨id.cta, Launch.warp id.thread * warpSize + i⟩
    if M.running j then some j else none

/-- Thread `j` has arrived for a meeting on the terms `own`: it is at a collective
instruction that is not aligned, its guard holds, and its terms are those. The form it is
at is the answer.

A thread whose guard or terms cannot be read has not arrived: that is a failure of its
own instruction, for its own step to report, and not of a thread that happens to name
it. -/
def arrived (sem : Semantics Form) (m : LModule Form) (own : Meet) (s : Exec)
    (j : ThreadId) : Option Collective :=
  match collective? sem m s.machine j with
  | none => none
  | some (st, c) =>
    if c.aligned then none
    else
      match guardHolds m j st s with
      | .ok true =>
        match peek m j c.meets s with
        | .ok mt => if mt == own then some c else none
        | .error _ => none
      | _ => none

/-- What the threads that have arrived bring, in the order given. If an offer cannot be
read, that is a failure. -/
def offers (m : LModule Form) (s : Exec) :
    List (ThreadId × Collective) → Except Stop (List (ThreadId × Collective × List Nat))
  | []           => .ok []
  | (j, c) :: cs => (peek m j c.offer s).bind fun d => (offers m s cs).map ((j, c, d) :: ·)

/-- The threads that meet with thread `id` at its collective instruction `c`, in the order
of their lanes, with what each brings; nothing if one of them has not arrived. It is
undefined if the thread does not name itself: "the behavior of `shfl.sync` is undefined if
the executing thread is not in the `membermask`".

There are two passes. First it is settled that every thread the mask names has arrived,
from the guards and the terms alone. Only then are the offers read. So a thread that
still waits for one of them does not fail on the data of another, which is the order of
the spec too: "wait for all threads in membermask to arrive", and then the sources. -/
def meeting (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (c : Collective)
    (s : Exec) : Except Stop (Option (List (ThreadId × Collective × List Nat))) :=
  (peek m id c.meets s).bind fun own =>
    if own.mask.testBit (Launch.lane id.thread) then
      match (named s.machine id own.mask).mapM fun j => (arrived sem m own s j).map (j, ·) with
      | none    => .ok none
      | some cs => (offers m s cs).map some
    else
      .error (.failed (.undefined (.violated
        "a thread that is not among the lanes its collective instruction names")))

/-- What each lane brought. -/
def brought (ms : List (ThreadId × Collective × List Nat)) (lane : Nat) : Option (List Nat) :=
  (ms.find? fun x => Launch.lane x.1.thread == lane).map (·.2.2)

/-- The members of a meeting each do their part, in the order of their lanes. Every
offer was read before, so what one member writes is not what another one gets. -/
def accepts (m : LModule Form) (table : Nat → Option (List Nat)) :
    List (ThreadId × Collective × List Nat) → Exec → Except Stop Exec
  | [], s                => .ok s
  | (j, c, d) :: rest, s => (thread (acting (c.accept (Launch.lane j.thread) d table)) m j s).bind (accepts m table rest)

/-! ### An aligned instruction

"The mandatory `.aligned` qualifier indicates that all threads in the warp must execute
the same `mma` instruction. In conditionally executed code, a `mma` instruction should
only be used if it is known that all threads in the warp evaluate the condition
identically, otherwise behavior is undefined." And: undefined "if all threads in the same
warp do not use the same qualifiers, or if any thread in the warp has exited" (PTX ISA
9.7.16.5.14).

This is read at the time the instruction is executed: a thread executes it when it is at
it and its guard holds, and then every thread of the warp has to execute it too, at the
same place. A thread whose guard fails does not execute it and goes on alone, as at any
instruction.

**Which evaluations of the condition are compared.** The threads of a warp come to the
instruction one by one here, and in a loop a thread can be a round ahead of another. So
"identically" is read by visits: the guard a thread finds the `n`-th time it comes to the
instruction is compared with what the others find their `n`-th time. A meeting moves all
32 at once, so the threads have executed the instruction equally often; what tells the
visits apart is how often a thread has passed it without executing it, and each thread
keeps that (`Thread.passed`, `passes`). A place is therefore a function, a position, a
phase, and that number (`position?`).

What is undefined is found where it shows:

* a thread at the instruction, on the same visit, whose guard fails while the guard of
  another holds: the condition is not evaluated identically;
* a thread that has passed the instruction more often than one that now executes it: it
  did not execute it on that visit;
* a thread that executes another aligned instruction, or the same on another visit: they
  do not execute the same one;
* a thread that has exited.

A thread that is somewhere else, or at the instruction on an earlier visit with a guard
that fails, and none of these, is waited for. -/

/-- How often thread `j` has passed the aligned instruction at `site`, a function and a
position, without executing it. -/
def passes (M : Machine) (j : ThreadId) (site : Nat × Nat) : Nat :=
  ((M.thread? j).map (·.passed.count site)).getD 0

/-- Where thread `j` is: the function, the position and the phase of the call it is
executing, and how often it has passed the instruction there without executing it. -/
def position? (M : Machine) (j : ThreadId) : Option (Nat × Nat × Nat × Nat) :=
  (M.thread? j).bind fun t =>
    t.top?.map fun fr => (fr.func, fr.pc, fr.phase, t.passed.count (fr.func, fr.pc))

/-- The state in which thread `id` has passed the aligned instruction at `site` once
more. -/
def pass (id : ThreadId) (site : Nat × Nat) (s : Exec) : Exec :=
  match s.machine.thread? id with
  | some t => Interp.setThread id { t with passed := site :: t.passed } s
  | none   => s

/-- The 32 lanes of the warp of `id`, as threads, in order. -/
def warpOf (id : ThreadId) : List ThreadId :=
  (List.range warpSize).map fun i => ⟨id.cta, Launch.warp id.thread * warpSize + i⟩

/-- Whether the guard of the statement holds, for each thread. -/
def guards (m : LModule Form) (st : LStmt Form) (s : Exec) : List ThreadId → Except Stop (List Bool)
  | []      => .ok []
  | j :: js => (guardHolds m j st s).bind fun g => (guards m st s js).map (g :: ·)

/-- The terms of each thread. -/
def terms (m : LModule Form) (c : Collective) (s : Exec) : List ThreadId → Except Stop (List Meet)
  | []      => .ok []
  | j :: js => (peek m j c.meets s).bind fun t => (terms m c s js).map (t :: ·)

/-- Thread `j` executes an aligned instruction: it is at one, and its guard holds. -/
def executesAligned (sem : Semantics Form) (m : LModule Form) (s : Exec) (j : ThreadId) : Bool :=
  match collective? sem m s.machine j with
  | some (st, c) =>
    c.aligned &&
      match guardHolds m j st s with
      | .ok true => true
      | _        => false
  | none => false

/-- Thread `j` has passed the instruction of the place `pos` more often than the thread
that is at `pos`: on the visit of that thread, `j` did not execute it. -/
def ahead (M : Machine) (j : ThreadId) : Option (Nat × Nat × Nat × Nat) → Bool
  | some (f, pc, _, n) => n < passes M j (f, pc)
  | none               => false

/-- The meeting of the threads `lanes` at the aligned instruction `st` at the place `pos`,
for one of them whose guard holds.

* A lane the launch gave no thread: the model has no meaning for it. The spec speaks of
  "all threads in the warp" and does not say what a warp of fewer than 32 threads does.
* A thread that has exited: undefined, as the spec says.
* A thread that has passed this instruction more often: undefined. On this visit its
  guard failed.
* A thread that executes an aligned instruction at another place, or at this one on
  another visit: undefined. Neither could ever go on.
* A thread that is somewhere else, or here on an earlier visit: nothing yet; the others
  wait for it.
* All at the place, on the same visit: they meet if the guard holds for all. If it fails
  for one, the behaviour is undefined, and so it is if their terms differ.

A guard or terms that cannot be read is a failure of this step: all are at the
instruction, so it is the instruction of each of them that fails. -/
def alignedAt (sem : Semantics Form) (m : LModule Form) (lanes : List ThreadId)
    (pos : Option (Nat × Nat × Nat × Nat)) (st : LStmt Form) (c : Collective) (s : Exec) :
    Except Stop (Option (List (ThreadId × Collective × List Nat))) :=
  if lanes.any fun j => (s.machine.thread? j).isNone then
    .error (.failed (.unsupported
      "an aligned collective instruction in a warp of fewer than 32 threads"))
  else if lanes.any fun j => !s.machine.running j then
    .error (.failed (.undefined (.violated
      "an aligned collective instruction in a warp of which a thread has exited")))
  else if lanes.any fun j => ahead s.machine j pos then
    .error (.failed (.undefined (.violated
      "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically")))
  else if lanes.any fun j => position? s.machine j != pos && executesAligned sem m s j then
    .error (.failed (.undefined (.violated
      "threads of a warp that execute different aligned collective instructions")))
  else if lanes.all fun j => position? s.machine j == pos then
    (guards m st s lanes).bind fun gs =>
      if gs.all (·) then
        (terms m c s lanes).bind fun ts =>
          if ts.all (· == ts.headD ⟨[], 0⟩) then (offers m s (lanes.map (·, c))).map some
          else .error (.failed (.undefined (.violated
            "threads at an aligned collective instruction that do not agree on its terms")))
      else .error (.failed (.undefined (.violated
        "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically")))
  else .ok none

/-- The meeting of thread `id` at its aligned instruction: that of its warp, at the place
where it is. -/
def alignedMeeting (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (st : LStmt Form)
    (c : Collective) (s : Exec) : Except Stop (Option (List (ThreadId × Collective × List Nat))) :=
  alignedAt sem m (warpOf id) (position? s.machine id) st c s

/-- A thread of the warp of `id` is at the place of `id`, at the statement `st` on the
same visit, and its guard holds: it executes the instruction that `id`, whose guard
fails, is about to pass. -/
def alignedMixed (m : LModule Form) (id : ThreadId) (st : LStmt Form) (s : Exec) : Bool :=
  (warpOf id).any fun j =>
    position? s.machine j == position? s.machine id &&
      match guardHolds m j st s with
      | .ok true => true
      | _        => false

/-- The meeting of thread `id`, if it is at a collective instruction whose guard holds; a
failure on the way is a failure of the step. A thread at an aligned instruction whose
guard fails has no meeting, but its step is undefined if another thread of its warp
executes the instruction. -/
def meeting? (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    Option (Except Stop (Option (List (ThreadId × Collective × List Nat)))) :=
  match collective? sem m s.machine id with
  | none => none
  | some (st, c) =>
    match guardHolds m id st (enter id s) with
    | .ok true =>
      some (if c.aligned then alignedMeeting sem m id st c (enter id s)
        else meeting sem m id c (enter id s))
    | .ok false =>
      if c.aligned && alignedMixed m id st (enter id s) then
        some (.error (.failed (.undefined (.violated
          "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically"))))
      else none
    | .error _ => none

/-! ## Barriers

"Each CTA instance has sixteen barriers numbered 0..15." A thread that executes a barrier
instruction signals its arrival, and with `.sync` it waits: "for all non-exited threads
from its warp", which "marks warps' arrival at barrier", and "for non-exited threads of all
other warps participating in the barrier to arrive". "When a barrier completes, the
waiting threads are restarted without delay, and the barrier is reinitialized so that it
can be immediately reused" (PTX ISA 9.7.15.1).

**Where the state is.** A barrier has no record of its own: what is known of it is which
threads of the CTA have arrived since it last completed, and each thread keeps its
arrivals (`Thread.arrivals`, written by the effect `arrive`). A thread that waits stays at
its instruction in a later phase (`Control.phase`): it is parked.

**When it is complete, and for whom** (`participants`). Without a thread count, the
barrier is complete when every thread of the CTA that has not exited has arrived, and for
all of them. This is looked at when a waiting thread is to step, not when a thread
arrives: such a barrier also becomes complete when the last thread that was not there
exits. With a count `b`, it is complete when `b / 32` warps have arrived, and for the
threads of the first so many that arrived (an arrival has its place in the order,
`Arrival.stamp`): a thread whose warp has not arrived, or arrived when the count was
reached already, goes on waiting. A warp counts when all its threads have arrived. An
arrival stays with its thread until the barrier completes, also when the thread has
exited meanwhile (`Thread.halt`): a thread that went on from `bar.arrive` and returned
has signalled its arrival all the same, and the barrier completes for it too, which takes
the arrival away. So once enough warps have arrived, nothing but the step that completes
the barrier changes which they are: a later arrival is later in the order, and an exit
neither makes a warp count nor stops it counting. A thread that waits at a barrier with a
count while a thread of its warp has exited without arriving has no meaning here
(`broken`): on a device the rest of the warp counts as the warp, but from when is not
recorded. On an RTX 5090 (`scripts/probes/bar.py`) threads that
exited, before or while others wait, are not waited for; one warp is a count of 32; and a
count of 64 with one of two warps exited is never reached.

**The step that completes it** (`release`). A parked thread cannot step while its barrier
is not complete for it. When it is, the step named by any of the threads it is complete
for moves those that wait on in one step, and takes the arrival from each of them, so
that the barrier is, for them, as before their arrival.

**A thread that does not wait for the other warps** (`bar.arrive`; `meets?`, `passes?`).
Every barrier instruction "causes executing thread to wait for all non-exited threads from
its warp and marks warps' arrival at barrier"; `bar.arrive` only "does not cause executing
thread to wait for threads of other participating warps". So such a thread is parked too,
until every thread of its warp has arrived at the barrier. Its step then moves it on
alone, and its arrival stays with it until the barrier completes. If the barrier is
complete then, for whichever threads, that step completes it: a complete barrier completes
with the step of any thread that is parked at it. So a barrier at which every warp only
signals its arrival is completed too, and it is "reinitialized so that it can be
immediately reused"; and with a thread count, a thread of a later warp completes the
barrier for the warps that arrived first and goes on. A barrier that completes moves on
the threads that are still parked at it, whichever way they arrived (`released`), and
takes the arrival from every thread it completes for, also from one that has gone on and
exited since. A warp of which a thread has exited without arriving does not arrive at a
barrier with a count, here as elsewhere (`broken`). On an RTX 5090 the lanes of a warp
at `barrier.arrive` wait for a lane that comes late, and a warp can come to
`barrier.arrive 0, 32` twice in a row (`scripts/probes/bar.py`).

**Aligned** (`resume`, `Interp.arrived`). An aligned instruction is one all threads execute
alike. Arrivals at one barrier, one of them aligned, are at one instruction. And when a
barrier with an aligned arrival completes, no thread that was asked for may have exited:
for the unaligned `barrier.sync` such a thread is not waited for, for an aligned one it
is a thread that did not execute the instruction, and the behaviour is undefined.

What this does not find: threads that are at the same aligned instruction and came to it
by different ways (one in the first round of a loop, one in the second, each branching
around it in the other). A state says where a thread is, not how it came there. That is
left to a theorem about the kernel (`Uniform`, `docs/design.md` 9.1). -/

/-- The threads of CTA `c` that have arrived at barrier `a` since it last completed, with
their arrivals, in the order of their numbers. A thread that arrived without waiting and
has exited since is among them: its arrival stays (`Thread.halt`). -/
def arrivals (M : Machine) (c a : Nat) : List (Nat × Arrival) :=
  (List.range M.launch.block.count).filterMap fun t =>
    (M.thread? ⟨c, t⟩).bind fun th => (th.arrivals.find? (·.barrier == a)).map (t, ·)

/-- Warp `w` of the CTA has arrived at a barrier with a thread count: every thread of it
has. A thread that exits after its arrival leaves the arrival, so an exit does not change
which warps have arrived, and so not which warps a barrier that is complete is complete
for. A warp of which a thread has exited without arriving does not count: when such a
warp would become one that has arrived depends on when the thread exited, which no state
records (`broken` is what becomes of its threads). -/
def warpArrived (M : Machine) (c a w : Nat) : Bool :=
  (M.launch.warpThreads w).all fun t =>
    (M.thread? ⟨c, t⟩).any fun th => th.arrivals.any (·.barrier == a)

/-- A warp with the place of its last arrival, put into a list that is in the order of
those places. (By structural recursion, so that an example can be evaluated by the
kernel of Lean.) -/
def insertWarp (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | []      => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertWarp x ys

/-- The warps of a CTA that have a thread: warp 0 to the warp of the last thread. -/
def warps (l : Launch) : List Nat := List.range ((l.block.count + warpSize - 1) / warpSize)

/-- The place of warp `w` in the order of arrivals at the barrier: that of the last
arrival of its threads. -/
def warpStamp (M : Machine) (c a w : Nat) : Nat :=
  (M.launch.warpThreads w).foldl (fun n t =>
    max n ((((M.thread? ⟨c, t⟩).bind fun th =>
      th.arrivals.find? (·.barrier == a)).map (·.stamp)).getD 0)) 0

/-- The warps that have arrived at the barrier, in the order in which they arrived: by
the last arrival of each. -/
def arrivedWarps (M : Machine) (c a : Nat) : List Nat :=
  ((((warps M.launch).filter (warpArrived M c a)).map fun w =>
      (warpStamp M c a w, w)).foldr insertWarp []).map (·.2)

/-- **The threads a barrier with the thread count `b` completes for**, if it is complete:
the threads of the first `b / 32` warps that arrived, when so many have. A thread of a
warp that has not arrived, or that arrived after the count was reached, is not among
them: it goes on waiting, for the next time the barrier completes. Once the barrier is
complete it is complete for the same threads until its step is taken
(`Step.counted_stable`). -/
def counted (M : Machine) (c a b : Nat) : Option (List (Nat × Arrival)) :=
  let ws := arrivedWarps M c a
  if b ≤ warpSize * ws.length then
    some ((arrivals M c a).filter fun z =>
      (ws.take (b / warpSize)).contains (Launch.warp z.1))
  else none

/-- **The threads a barrier completes for**, if it is complete: without a count, all that
have arrived, when every thread of the CTA that has not exited has; with a count, as
`counted` says. -/
def participants (M : Machine) (c a : Nat) : Option (List (Nat × Arrival)) :=
  match arrivals M c a with
  | []      => none
  | y :: ys =>
    match y.2.count with
    | none   =>
      if (List.range M.launch.block.count).all fun k =>
          !M.running ⟨c, k⟩ || (y :: ys).any (·.1 == k) then some (y :: ys)
      else none
    | some b => counted M c a b

/-- **Barrier `a` of CTA `c` is complete.** -/
def barrierOpen (M : Machine) (c a : Nat) : Bool := (participants M c a).isSome

/-- A thread a completing barrier asked for is missing: one of the CTA, without a count,
or one of a warp that takes part, has exited without arriving. For an aligned instruction
that is a thread that did not execute the instruction the others execute. A thread that
arrived and has exited since is one of those the barrier completes for, and is not
missing. -/
def missing (M : Machine) (c : Nat) (ps : List (Nat × Arrival)) : Bool :=
  (List.range M.launch.block.count).any fun k =>
    !M.running ⟨c, k⟩ && !ps.any (·.1 == k) &&
      ps.any fun y => y.2.count.isNone || Launch.warp y.1 == Launch.warp k

/-- The barrier thread `id` waits at, if it waits at one. -/
def waitsAt? (M : Machine) (id : ThreadId) : Option Nat :=
  (M.thread? id).bind fun th => (th.arrivals.find? (·.waits)).map (·.barrier)

/-- The thread is still at the instruction by which it made its latest arrival, and that
arrival is at barrier `a`: it is in a later phase of the instruction at the place the
arrival records. -/
def parkedAt (a : Nat) (th : Thread) : Bool :=
  th.arrivals.head?.any fun x =>
    x.barrier == a && th.top?.any fun fr => fr.phase != 0 && (fr.func, fr.pc) == x.site

/-- A thread after a barrier it had arrived at has completed: without that arrival, and
at the next instruction if it waited there, for the other warps (`bar.sync`, `bar.red`)
or still for its own (`bar.arrive`, `parkedAt`). A thread that arrived without waiting
and has gone on is where it is. -/
def released (a : Nat) (th : Thread) : Thread :=
  let th' := { th with arrivals := th.arrivals.filter (·.barrier != a) }
  if (th.arrivals.find? (·.barrier == a)).any (·.waits) then th'.modifyTop (·.advance)
  else if parkedAt a th then th'.modifyTop (·.advance)
  else th'

/-- One thread that had arrived is released. -/
def releaseOne (c a : Nat) (M : Machine) (y : Nat × Arrival) : Machine :=
  match M.thread? ⟨c, y.1⟩ with
  | some th => M.setThread ⟨c, y.1⟩ (released a th)
  | none    => M

/-- **The machine after barrier `a` of CTA `c` has completed** for the threads `ps`. -/
def release (M : Machine) (c a : Nat) (ps : List (Nat × Arrival)) : Machine :=
  ps.foldl (releaseOne c a) M

/-- The arrivals are not all of one kind: some bring a predicate to be reduced and some
do not, or they bring for different reductions. "`barrier{.cta}.red` should not be
intermixed with `barrier{.cta}.sync` or `barrier{.cta}.arrive` using the same active
barrier. Execution in this case is unpredictable"; on an RTX 5090 the launch fails with
"an illegal instruction was encountered", also for `.red.and` beside `.red.or`
(`scripts/probes/bar.py`). -/
def mixed (ps : List (Nat × Arrival)) : Bool :=
  match ps with
  | []     => false
  | y :: r => r.any fun z => z.2.brings.map (·.op) != y.2.brings.map (·.op)

/-- The predicates the arrivals bring, in the order of the threads. -/
def broughtValues (ps : List (Nat × Arrival)) : List Bool :=
  ps.filterMap fun y => y.2.brings.map (·.value)

/-- One thread that brought a predicate gets the result of its reduction over `vs`. -/
def reduceOne (c : Nat) (vs : List Bool) (M : Machine) (y : Nat × Arrival) : Machine :=
  match y.2.brings, M.thread? ⟨c, y.1⟩ with
  | some b, some th =>
    M.setThread ⟨c, y.1⟩ (th.modifyTop fun f =>
      match b.comp with
      | none   => f.writeReg b.dst (BitVec.ofNat _ (b.op.result vs))
      | some i => f.writeComp b.dst i (BitVec.ofNat _ (b.op.result vs)))
  | _, _            => M

/-- **The machine with the reduction of a completing barrier performed**: "the `c`
predicate (or its complement) from all threads in the CTA are combined using the
specified reduction operator. Once the barrier count is reached, the final value is
written to the destination register in all threads waiting at the barrier." The threads
are those the barrier completes for. Where no arrival brings anything nothing changes
(`reduce_of_none`). -/
def reduce (M : Machine) (c : Nat) (ps : List (Nat × Arrival)) : Machine :=
  ps.foldl (reduceOne c (broughtValues ps)) M

/-- The threads the step of the parked thread `id` completes its barrier for, with the
barrier: it waits at one that is complete, and is one of them. -/
def completes? (M : Machine) (id : ThreadId) : Option (Nat × List (Nat × Arrival)) :=
  (waitsAt? M id).bind fun a =>
    (participants M id.cta a).bind fun ps =>
      if ps.any (·.1 == id.thread) then some (a, ps) else none

/-- **The barrier a parked thread has arrived at without waiting for the other warps,
when its own warp has arrived** (`bar.arrive`). "`barrier{.cta}` instruction causes
executing thread to wait for all non-exited threads from its warp and marks warps'
arrival at barrier"; only "threads of other participating warps" are not waited for by
`barrier{.cta}.arrive`. The thread waits nowhere for other warps and is still at the
instruction of its latest arrival (`parkedAt`); every thread of its warp has an arrival
at that barrier (one of them may have gone on and exited since: its arrival stays). A warp of which a thread has exited without arriving is not one that has arrived,
as for a barrier with a thread count everywhere here (`warpArrived`, `broken`). -/
def meets? (M : Machine) (id : ThreadId) : Option Nat :=
  (M.thread? id).bind fun th =>
    if th.arrivals.any (·.waits) then none
    else th.arrivals.head?.bind fun x =>
      if parkedAt x.barrier th &&
          (M.launch.warpThreads (Launch.warp id.thread)).all fun t =>
            (M.thread? ⟨id.cta, t⟩).any fun th' => th'.arrivals.any (·.barrier == x.barrier)
      then some x.barrier else none

/-- **What the step of such a thread does**: the barrier, and the threads the barrier
completes for with that step, if it is complete. A barrier that is complete completes
with the step of a thread that is parked at it: of one that waits there for the other
warps and is one of the threads the barrier is complete for (`completes?`; a thread of a
later warp that waits there does not complete it), or of one that does not wait for the
other warps, whichever comes first. So a barrier at
which every warp only signals its arrival is completed too, and can be reused: "when a
barrier completes [...] the barrier is reinitialized so that it can be immediately
reused". The thread itself need not be one of the threads the barrier is complete for:
with a thread count it is complete for the warps that arrived first, and a thread of a
later warp completes it for them (`passed`); the threads it completes for may wait
there, and get what a completion gives them. Where the barrier is not complete the thread
goes on alone, and its arrival stays until it is.

A thread goes on from a barrier, with its arrival kept, only when the barrier is not
complete after its step. So a barrier that is complete has a thread parked at it whose
step completes it, whether or not threads exit: this is proved, for an instruction set
that parks a thread with every arrival it records (`Step.Sound.ready`,
`Logic/Complete.lean`). -/
def passes? (M : Machine) (id : ThreadId) : Option (Nat × Option (List (Nat × Arrival))) :=
  (meets? M id).map fun a => (a, participants M id.cta a)

/-- The machine with thread `id` at its next instruction. -/
def advanced (M : Machine) (id : ThreadId) : Machine :=
  match M.thread? id with
  | some th => M.setThread id (th.modifyTop (·.advance))
  | none    => M

/-- The machine after a thread that did not wait for the other warps has completed its
barrier for the threads `ps`: the barrier completed. If the thread is one of them it is at
its next instruction by that. If it is not, it goes on, unless the barrier is complete
again, for the warps that arrived next: then it stays where it is, and its next step
completes the barrier for those. So a thread never goes on from a barrier that is
complete, and none is left complete with every thread it is complete for gone on (found
in a review, with one thread of a second warp as the example). -/
def passed (M : Machine) (id : ThreadId) (a : Nat) (ps : List (Nat × Arrival)) : Machine :=
  if ps.any (·.1 == id.thread) ||
      (participants (release (reduce M id.cta ps) id.cta a ps) id.cta a).isSome then
    release (reduce M id.cta ps) id.cta a ps
  else advanced (release (reduce M id.cta ps) id.cta a ps) id

/-! ## The barrier of a cluster

`barrier.cluster` (9.7.15.3): one barrier for each cluster, which all threads of the
cluster that have not exited take part in. A thread arrives (`barrier.cluster.arrive`)
and later waits (`barrier.cluster.wait`) "for all non-exited threads of the cluster to
perform `barrier.cluster.arrive`". "When all non-exited threads in the cluster have
executed `barrier.cluster.arrive`, the barrier completes and is automatically
reinitialized."

**No record of the barrier.** Each thread counts its arrivals (`Thread.cluster`). The
barrier has completed `k` times once every thread of the cluster that has not exited has
arrived `k` times (`Machine.clusterDone`), and a wait is for the completion that goes with
the latest arrival of its thread. A thread only arrives or exits, so a completion is not
undone, and no step has to perform it.

**Standing at the instruction** (`clusterStop?`, `clusterGoes`). "In addition,
`barrier.cluster` instructions cause the executing thread to wait for all non-exited
threads from its warp." So a thread that comes to either instruction stays there, in a
later phase, until every thread of its warp that has not exited has come to it: has
arrived as often, or has come to a wait for an arrival as late. At a wait it also stays
until the barrier has completed for its arrival. Its step then moves it on, and no other
thread.

**Aligned** (`clusterMissing`, `Interp.clustered`). ".aligned [...] indicates that all
threads in the warp must execute the same `barrier.cluster` instruction". Threads of a
warp that come to different such instructions for the same meeting, one of them aligned,
are undefined when the second comes to its instruction. A thread that stands at an
aligned one while a thread of its warp has exited without coming to it is undefined too:
its step says so, whether or not it could go on otherwise (so that a thread that waits
for another warp for ever does not hide it). A thread that came to the instruction, went
on and exited is not one of these.

What this does not find is as for the barriers of a CTA: a thread that is alive and never
comes to the instruction, for which the others wait; and threads at the same aligned
instruction that came to it by different ways, which is left to `Uniform` (the trace has
the events for it, `Trace.Event.clusterCome`, `clusterGo`). -/

/-- The `barrier.cluster` instruction thread `id` stands at, if it stands at one. A thread
that waits at a barrier of its CTA stands at that instruction, and at no other. -/
def clusterStop? (M : Machine) (id : ThreadId) : Option ClusterStop :=
  (M.thread? id).bind fun th => if th.arrivals.any (·.waits) then none else th.cluster.stop

/-- **Thread `id`, which stands at a `barrier.cluster` instruction, can go on**: every
thread of its warp that has not exited has come to the instruction, and at a wait the
barrier has completed for the arrival the wait is for. -/
def clusterGoes (M : Machine) (id : ThreadId) (p : ClusterStop) : Bool :=
  (M.thread? id).any fun th =>
    ((M.launch.warpThreads (Launch.warp id.thread)).all fun k =>
      (M.thread? ⟨id.cta, k⟩).all fun o =>
        o.done ||
          (if p.wait then decide (th.cluster.waited ≤ o.cluster.waited)
           else decide (th.cluster.arrived ≤ o.cluster.arrived))) &&
    (!p.wait || M.clusterDone id.cta th.cluster.waited)

/-- The instruction thread `id` stands at is an aligned one, and a thread of its warp has
exited without coming to it: with fewer arrivals, or without a wait for an arrival as
late. Once true it stays true. -/
def clusterMissing (M : Machine) (id : ThreadId) (p : ClusterStop) : Bool :=
  p.aligned && (M.thread? id).any fun th =>
    (M.launch.warpThreads (Launch.warp id.thread)).any fun k =>
      (M.thread? ⟨id.cta, k⟩).any fun o =>
        o.done &&
          (if p.wait then decide (o.cluster.waited < th.cluster.waited)
           else decide (o.cluster.arrived < th.cluster.arrived))

/-- The machine with thread `id` gone on from the `barrier.cluster` instruction it stood
at. -/
def clusterPassed (M : Machine) (id : ThreadId) : Machine :=
  match M.thread? id with
  | some th =>
    M.setThread id
      { th.modifyTop (·.advance) with cluster := { th.cluster with stop := none } }
  | none    => M

/-- Thread `id` is parked: at an instruction of a form that waits, in a phase after the
first. -/
def parked (sem : Semantics Form) (m : LModule Form) (M : Machine) (id : ThreadId) : Bool :=
  phase M id != 0 && (stmt? m M id).any fun st => sem.waits st.form

/-- Thread `id` waits at a barrier with a thread count, for the other warps or for its
own (`bar.arrive`, where the arrival is its latest), and a thread of its warp has exited
without arriving at that barrier. That has no meaning here (`warpArrived`): the step of
the thread says so. -/
def broken (M : Machine) (id : ThreadId) : Bool :=
  (M.thread? id).any fun th =>
    ((th.arrivals.find? (·.waits)).or th.arrivals.head?).any fun x =>
      x.count.isSome &&
        (M.launch.warpThreads (Launch.warp id.thread)).any fun t =>
          !M.running ⟨id.cta, t⟩ &&
            !((M.thread? ⟨id.cta, t⟩).any fun o => o.arrivals.any (·.barrier == x.barrier))

/-- The step of a parked thread: the barrier it waits at completes, if it is complete for
it; or it goes on from the `barrier.cluster` instruction it stands at, if it can
(`clusterGoes`). Where one of the arrivals is by an aligned instruction and a thread that was asked
for has exited, the behaviour is undefined: "all threads in CTA will execute the same
`barrier{.cta}` instruction", and "in conditionally executed code, an aligned
`barrier{.cta}` instruction should only be used if it is known that all threads in CTA
evaluate the condition identically, otherwise behavior is undefined". -/
def resume (id : ThreadId) (s : Exec) : Except Stop Exec :=
  match completes? s.machine id with
  | some (a, ps) =>
    if ps.any (·.2.aligned) && missing s.machine id.cta ps then
      .error (.failed (.undefined (.violated
        "an aligned barrier that a thread exited without coming to")))
    else if mixed ps then
      .error (.failed (.undefined (.violated
        "barrier instructions of different kinds at one barrier, one of them a reduction")))
    else .ok { s with machine := release (reduce s.machine id.cta ps) id.cta a ps }
  | none         =>
    match passes? s.machine id with
    -- A thread that arrived without waiting for the other warps, and its warp has
    -- arrived: the barrier completes with this step if it is complete, for the threads
    -- it is complete for, which may wait there; or the thread goes on.
    | some (a, some ps) =>
      if ps.any (·.2.aligned) && missing s.machine id.cta ps then
        .error (.failed (.undefined (.violated
          "an aligned barrier that a thread exited without coming to")))
      else if mixed ps then
        .error (.failed (.undefined (.violated
          "barrier instructions of different kinds at one barrier, one of them a reduction")))
      else .ok { s with machine := passed s.machine id a ps }
    | some (_, none)    => .ok { s with machine := advanced s.machine id }
    | none              =>
      match clusterStop? s.machine id with
      -- A thread that stands at a `barrier.cluster` instruction goes on, alone.
      | some p =>
        if clusterMissing s.machine id p then
          .error (.failed (.undefined (.violated
            "an aligned barrier.cluster instruction that a thread of the warp exited without coming to")))
        else if !clusterGoes s.machine id p then
          Interp.unsupported "a thread that waits at the barrier of its cluster"
        else .ok { s with machine := clusterPassed s.machine id }
      | none   =>
        if broken s.machine id then
          Interp.unsupported "a barrier with a thread count, in a warp of which a thread has exited"
        else Interp.unsupported "a thread that waits at a barrier that is not complete"

/-- The aligned instruction thread `id` is at, as a function and a position, if it is at
one. -/
def alignedSite? (sem : Semantics Form) (m : LModule Form) (M : Machine) (id : ThreadId) :
    Option (Nat × Nat) :=
  (collective? sem m M id).bind fun (_, c) =>
    if c.aligned then (position? M id).map fun p => (p.1, p.2.1) else none

/-- The step thread `id` takes alone: the step of the thread, and at an aligned
collective instruction, which it passes because its guard fails, it is recorded that it
passed it (`pass`). -/
def alone (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    Except Stop Exec :=
  match alignedSite? sem m s.machine id with
  | none      => thread sem m id s
  | some site => (thread sem m id s).map (pass id site)

/-- **One step that thread `id` takes, alone or with its group.** At an ordinary
instruction, and at a collective one whose guard fails, it is the step of the thread
(`alone`). At a collective instruction whose guard holds it is the step of the group: if
all have arrived, each does its part (`accepts`); if one has not, there is no step, and
the thread waits (`ready`). A thread that is parked at a barrier takes the step that
completes the barrier (`resume`). -/
def step (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    Except Stop Exec :=
  if parked sem m s.machine id then resume id s
  else match meeting? sem m id s with
  | none   => alone sem m id s
  | some r => r.bind fun
    | some ms => accepts m (brought ms) ms (enter id s)
    | none    =>
      Interp.unsupported "a thread that waits for the others its instruction names"

/-- **Thread `id` can take a step now.** It cannot while it waits at a collective
instruction for a thread it names. A step that fails is a step. -/
def ready (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) : Bool :=
  if parked sem m s.machine id then
    (completes? s.machine id).isSome || (passes? s.machine id).isSome ||
      match clusterStop? s.machine id with
      | some p => clusterMissing s.machine id p || clusterGoes s.machine id p
      | none   => broken s.machine id
  else match meeting? sem m id s with
  | some (.ok none) => false
  | _               => true

/-- **The threads a step of thread `id` can change**: itself, or the members of its
meeting; for a barrier that completes, the threads it completes for, of which those that
were parked at it go on and the others only lose their arrival. A thread that goes on
from a `barrier.cluster` instruction advances itself. -/
def movers (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    List ThreadId :=
  if parked sem m s.machine id then
    match completes? s.machine id with
    | some (_, ps) => ps.map fun y => ⟨id.cta, y.1⟩
    | none         =>
      match passes? s.machine id with
      | some (_, some ps) =>
        (if ps.any (·.1 == id.thread) then [] else [id]) ++ ps.map fun y => ⟨id.cta, y.1⟩
      | _                 => [id]
  else match meeting? sem m id s with
  | some (.ok (some ms)) => ms.map (·.1)
  | _                    => [id]

/-- The oracle respected what the instruction of this step asked of it. -/
def Admitted (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) : Prop :=
  ∀ st d, stmt? m s.machine id = some st → phase s.machine id = 0 →
    Interp.decls? m (enter id s).machine id = some d →
    Interp.Admitted d id (program sem st) (enter id s)

/-- What a step of thread `id` can do: the oracle respected what was asked of it, and the
step ended in this state, or with this failure. The failures are those of the instruction
and of applying its control result; that the oracle has no answer is not among them. -/
def Behaves (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec)
    (out : Except Failure Exec) : Prop :=
  Admitted sem m id s ∧ thread sem m id s = out.mapError .failed

/-- The oracle respected what the members of a meeting asked of it, each in its turn. -/
def AcceptsAdmitted (m : LModule Form) (table : Nat → Option (List Nat)) :
    List (ThreadId × Collective × List Nat) → Exec → Prop
  | [], _                => True
  | (j, c, d) :: rest, s =>
    Admitted (acting (c.accept (Launch.lane j.thread) d table)) m j s ∧
      ∀ s1, thread (acting (c.accept (Launch.lane j.thread) d table)) m j s = .ok s1 →
        AcceptsAdmitted m table rest s1

/-- The oracle respected what this step asked of it: the instruction of the thread, or
those of the members of its meeting. Only an accept can ask: the terms and the offers are
read without the oracle (`peek`). -/
def Allowed (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) : Prop :=
  if parked sem m s.machine id then True
  else match meeting? sem m id s with
  | some (.ok (some ms)) => AcceptsAdmitted m (brought ms) ms (enter id s)
  | some _               => True
  | none                 => Admitted sem m id s

/-- What a step that thread `id` takes, alone or with its group, can do: the thread can
step, the oracle respected what was asked of it, and the step ended in this state, or with
this failure. A thread that waits takes no step: it has no outcome here, and in
particular it does not fail. -/
def Takes (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec)
    (out : Except Failure Exec) : Prop :=
  ready sem m id s = true ∧ Allowed sem m id s ∧ step sem m id s = out.mapError .failed

end Step

end PTX
