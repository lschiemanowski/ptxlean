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
How a form says what it does in a later phase is not settled (`InstrDef.lean`), so a
thread that is in a later phase takes no step: it stops as `unsupported`. Running the
program of the instruction again would be wrong twice over: it is the program of the
first phase, and it would read the guard again.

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

Not here yet: steps of the environment, waiting in a later phase, and groups other than
the lanes of a warp.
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

/-- **A step of the group thread `id` is in**, at its collective instruction `c`: if all
have arrived, each does its part. If one has not, there is no step: the thread waits
(`ready`). -/
def group (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (c : Collective)
    (s : Exec) : Except Stop Exec :=
  (meeting sem m id c (enter id s)).bind fun
    | some ms => accepts m (brought ms) ms (enter id s)
    | none    => Interp.unsupported "a thread that waits for the others its instruction names"

/-! ### An aligned instruction

"The mandatory `.aligned` qualifier indicates that all threads in the warp must execute
the same `mma` instruction. In conditionally executed code, a `mma` instruction should
only be used if it is known that all threads in the warp evaluate the condition
identically, otherwise behavior is undefined." And: undefined "if any thread in the warp
has exited" (PTX ISA 9.7.16.5.14).

So the group of an aligned form is the warp, and the place is part of the meeting: two
threads at two instructions of the same text do not meet. The guard is part of it too,
for a thread whose guard fails must not go on alone and come to the instruction again
while the others still wait there. -/

/-- Where thread `j` is: the function, the position and the phase of the call it is
executing. -/
def position? (M : Machine) (j : ThreadId) : Option (Nat × Nat × Nat) :=
  ((M.thread? j).bind (·.top?)).map fun fr => (fr.func, fr.pc, fr.phase)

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

/-- The meeting of the threads `lanes` at the aligned instruction `st` at the place `pos`.

* A lane the launch gave no thread: the model has no meaning for it. The spec speaks of
  "all threads in the warp" and does not say what a warp of fewer than 32 threads does.
* A thread that has exited: undefined, as the spec says.
* A thread that is somewhere else: nothing yet; the others wait for it.
* All at the place: if the guard holds for all, they meet, and it is undefined if their
  terms differ. If it holds for none, they meet to skip the instruction: each brings
  nothing, and its accept does not run, because its guard fails. If it holds for some and
  not for others, the behaviour is undefined.

A guard or terms that cannot be read is a failure of this step: all are at the
instruction, so it is the instruction of each of them that fails. -/
def alignedAt (m : LModule Form) (lanes : List ThreadId) (pos : Option (Nat × Nat × Nat))
    (st : LStmt Form) (c : Collective) (s : Exec) :
    Except Stop (Option (List (ThreadId × Collective × List Nat))) :=
  if lanes.any fun j => (s.machine.thread? j).isNone then
    .error (.failed (.unsupported
      "an aligned collective instruction in a warp of fewer than 32 threads"))
  else if lanes.any fun j => !s.machine.running j then
    .error (.failed (.undefined (.violated
      "an aligned collective instruction in a warp of which a thread has exited")))
  else if lanes.all fun j => position? s.machine j == pos then
    (guards m st s lanes).bind fun gs =>
      if gs.all (·) then
        (terms m c s lanes).bind fun ts =>
          if ts.all (· == ts.headD ⟨[], 0⟩) then (offers m s (lanes.map (·, c))).map some
          else .error (.failed (.undefined (.violated
      "threads at an aligned collective instruction that do not agree on its terms")))
      else if gs.all (!·) then .ok (some (lanes.map fun j => (j, c, [])))
      else .error (.failed (.undefined (.violated
      "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically")))
  else .ok none

/-- The meeting of thread `id` at its aligned instruction: that of its warp, at the place
where it is. -/
def alignedMeeting (m : LModule Form) (id : ThreadId) (st : LStmt Form) (c : Collective)
    (s : Exec) : Except Stop (Option (List (ThreadId × Collective × List Nat))) :=
  alignedAt m (warpOf id) (position? s.machine id) st c s

/-- **One step that thread `id` takes, alone or with its group.** At an ordinary
instruction, and at a collective one that is not aligned and whose guard fails, it is the
step of the thread. At a collective instruction whose guard holds, and at an aligned one
whatever its guard, it is the step of the group. -/
def step (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    Except Stop Exec :=
  match collective? sem m s.machine id with
  | none => thread sem m id s
  | some (st, c) =>
    if c.aligned then
      (alignedMeeting m id st c (enter id s)).bind fun
        | some ms => accepts m (brought ms) ms (enter id s)
        | none    =>
          Interp.unsupported "a thread that waits for the others its instruction names"
    else
      match guardHolds m id st (enter id s) with
      | .ok true => group sem m id c s
      | _        => thread sem m id s

/-- The meeting of thread `id`, if it is at a collective instruction whose guard holds or
at an aligned one; a failure on the way is a failure of the step. -/
def meeting? (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    Option (Except Stop (Option (List (ThreadId × Collective × List Nat)))) :=
  match collective? sem m s.machine id with
  | none => none
  | some (st, c) =>
    if c.aligned then some (alignedMeeting m id st c (enter id s))
    else
      match guardHolds m id st (enter id s) with
      | .ok true => some (meeting sem m id c (enter id s))
      | _        => none

/-- **Thread `id` can take a step now.** It cannot while it waits at a collective
instruction for a thread it names. A step that fails is a step. -/
def ready (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) : Bool :=
  match meeting? sem m id s with
  | some (.ok none) => false
  | _               => true

/-- **The threads a step of thread `id` advances**: itself, or the members of its
meeting. -/
def movers (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    List ThreadId :=
  match meeting? sem m id s with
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
  match meeting? sem m id s with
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
