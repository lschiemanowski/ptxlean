module

public import PTXLean.Core.Run

/-!
# The trace of a run: definitions

What a run did, as a list of events, and three properties of such a list
(`docs/design.md`, 7.3 and 9.1).

**Events** (`Event`).

* `at`: a thread executes the instruction at a place, a function and a position. One for
  each step a thread takes at an instruction, alone or with its group. The events of a
  thread, in order, are the way it took through the program.
* `op`: a memory operation, a load or a store: the thread, the memory (`Place`), the
  address in it, the number of bytes, and what an atomic operation says of itself
  (`Access.atomic`).
* `barrier`: a barrier of a CTA completes for these threads, and whether one of them
  arrived by an aligned instruction.
* `group`: these threads execute a collective instruction together, and whether it is an
  aligned one.
* `initiate`, `observe`: a thread initiates an asynchronous copy, and a thread has waited
  and seen copies of its complete.
* `exit`: a thread has returned from its kernel.

**Where they come from.** The trace is read off the run and is no part of it: `ofRun`
computes it beside `Run.exec`, from the state each step begins in (`ofStep`), so nothing
of the step or the run is changed by it, and a statement about `Run.Behaves` does not
mention it. The memory operations of a step are those in the record of the programs the
step runs (`Interp.record`: the effects `load` and `store`, with where `Interp.locate`
puts them); the events of a barrier and of a group are the kernel's, from what
`Step.completes?` and `Step.meeting?` say. A program does not perform them.

**Properties** (each a check on the list, and the proposition that it holds).

* `Synchronized`: every two memory operations of different threads that overlap, one of
  them a store, are ordered: the later one is by a thread that is after the earlier one
  through its own order and barriers that completed (`later`). This is the premise of
  assumption A1 (`docs/design.md`, 9.1), atomic operations included.
* `RaceFree`: the same, except for two operations that are morally strong relative to
  each other (PTX ISA 8.7): both part of an atomic operation whose scope includes the
  other thread, on the same bytes. "Two conflicting memory operations are said to be in a
  data-race if they are not related in causality order and they are not morally strong"
  (8.7.1). A counter of `atom.add` is race free and not synchronized.
* `Uniform`: the threads a barrier completes for by an aligned instruction, and the
  threads that execute an aligned collective instruction together, took the same way to
  it: the same instructions in the same order, from the start of the launch. And for a
  barrier every thread of the CTA goes that way, also one the barrier does not complete
  for then (a barrier with a thread count completes for some warps): its way in the whole
  trace begins with it, or it is still on it and has not exited. An aligned instruction is
  one that "all threads in CTA" execute, "in conditionally executed code" only if all of
  them "evaluate the condition identically, otherwise behavior is undefined" (9.7.15.1;
  for the warp, 9.7.16.5.14), and the step does not find threads that came to it by
  different ways, or that left for good without coming to it while their warp does not
  take part (`docs/design.md`, 8.5). The check is stricter than the spec: threads that
  branch differently before an aligned instruction that none of the branches is a
  condition of are valid by the spec and not uniform here.

**What orders two operations.** The order of a thread's own operations, the completion
of a barrier, and the initiation and the observed completion of an asynchronous copy.
Everything a thread did before a barrier completed for it is before everything any
thread the barrier completed for does afterwards. The operations of a copy are those of
an agent of its own (`Agent`): they are after what its thread did before it initiated
the copy, and before what the thread does after a wait that saw the copy complete, and
ordered with nothing else. So a load of the destination by the thread itself before it
has waited is not ordered with the store of the copy, nor is one by another thread
across a barrier the thread came to without waiting: these are the accesses the spec
calls undefined, "modifying the source memory location [...] or reading from the
destination memory location before the asynchronous operation completes" (9.7.10.28.1). The exit of a
thread orders nothing here, although a barrier without a count completes when the last
thread it waits for exits: fewer edges make `Synchronized` harder to have, which is the
safe side for a premise. A group step orders nothing either: a collective instruction is
no synchronization of memory.

Not here: acquire and release patterns, fences, the proxies, and the scope `.cluster`,
which is taken as `.cta`.
-/

@[expose] public section

namespace PTX

universe u

namespace Trace

/-- A memory of the machine: the three every thread sees, the shared memory of a CTA, or
the local memory of a thread. -/
inductive Place where
  | global
  | const
  | param
  | shared (cta : Nat)
  | «local» (id : ThreadId)
  /-- A state space that is no memory. -/
  | none
deriving DecidableEq, Repr

/-- The memory an access of thread `id` to a state space is in (`Machine.mem?`). -/
def Place.of (id : ThreadId) : StateSpace → Place
  | .global => .global
  | .const  => .const
  | .param  => .param
  | .shared => .shared id.cta
  | .local  => .local id
  | _       => .none

/-- A memory operation. -/
structure Op where
  id     : ThreadId
  /-- A store; otherwise a load. -/
  write  : Bool
  place  : Place
  addr   : Nat
  size   : Nat
  atomic : Option Atomic
  /-- The operation is one of an asynchronous copy the thread initiated, the one with this
  number, and not of the thread at that point of its program (`Access.copy`). -/
  copy   : Option Nat
deriving DecidableEq, Repr

/-- Who performs an operation: a thread, or one of its asynchronous copies. -/
abbrev Agent := ThreadId × Option Nat

/-- The agent of an operation. -/
def Op.agent (o : Op) : Agent := (o.id, o.copy)

/-- What happened in a run. -/
inductive Event where
  /-- Thread `id` executes the instruction at position `pc` of function `func`. -/
  | at (id : ThreadId) (func pc : Nat)
  /-- A memory operation. -/
  | op (o : Op)
  /-- Barrier `a` of CTA `cta` completes for the threads `ids`. -/
  | barrier (cta a : Nat) (ids : List ThreadId) (aligned : Bool)
  /-- The threads `ids` execute a collective instruction together. -/
  | group (ids : List ThreadId) (aligned : Bool)
  /-- Thread `id` initiates its asynchronous copy number `k` (`cp.async`). -/
  | initiate (id : ThreadId) (k : Nat)
  /-- Thread `id` has waited for the groups of its copies `ks`, and seen them complete
  (`cp.async.wait_group`, `cp.async.wait_all`). -/
  | observe (id : ThreadId) (ks : List Nat)
  /-- Thread `id` has returned from its kernel. -/
  | exit (id : ThreadId)
deriving DecidableEq, Repr

/-! ## The events of a step -/

/-- The event an effect of thread `id` is, if it is one: a memory operation, the
initiation of an asynchronous copy, or a wait that saw copies complete. -/
def ofPerformed (id : ThreadId) (s : Exec) : Prog.Performed Eff → Option Event
  | ⟨.load acc addr n, _⟩    =>
    some (.op ⟨id, false, .of id (Interp.locate acc addr s).1, (Interp.locate acc addr s).2, n,
      acc.atomic, acc.copy⟩)
  | ⟨.store acc addr n _, _⟩ =>
    some (.op ⟨id, true, .of id (Interp.locate acc addr s).1, (Interp.locate acc addr s).2, n,
      acc.atomic, acc.copy⟩)
  | ⟨.initiate _ _, k⟩       => k.map (.initiate id)
  | ⟨.await _, ks⟩           => ks.map (.observe id)
  | _ => none

variable {Form : Type u}

/-- The memory operations of a program thread `id` runs at its instruction, from the
record of the run. -/
def recorded {α : Type} (m : LModule Form) (id : ThreadId) (p : Prog Eff α) (s : Exec) :
    List Event :=
  match Interp.decls? m s.machine id with
  | some d => (Interp.record d id p s).filterMap (ofPerformed id s)
  | none   => []

/-- Where thread `id` is: a function and a position. -/
def site? (M : Machine) (id : ThreadId) : Option (Nat × Nat) :=
  ((M.thread? id).bind (·.top?)).map fun f => (f.func, f.pc)

/-- The events of one step of a thread at its instruction (`Step.thread`): that it is
there, the memory operations of its program, and its exit if the step is its last. -/
def ofThread (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    List Event :=
  match Step.stmt? m s.machine id, site? s.machine id with
  | some st, some (f, pc) =>
    if Step.phase s.machine id = 0 then
      .at id f pc :: recorded m id (Step.program sem st) (Step.enter id s) ++
        (match Step.thread sem m id s with
         | .ok s'   => if s'.machine.running id then [] else [.exit id]
         | .error _ => [])
    else []
  | _, _ => []

/-- The events of the members of a meeting doing their parts, one after the other
(`Step.accepts`). -/
def ofAccepts (m : LModule Form) (table : Nat → Option (List Nat)) :
    List (ThreadId × Collective × List Nat) → Exec → List Event
  | [], _                => []
  | (j, c, d) :: rest, s =>
    ofThread (Step.acting (c.accept (Launch.lane j.thread) d table)) m j s ++
      match Step.thread (Step.acting (c.accept (Launch.lane j.thread) d table)) m j s with
      | .ok s'   => ofAccepts m table rest s'
      | .error _ => []

/-- **The events of one step** (`Step.step`). A parked thread whose barrier is complete,
where the step that completes it does not fail: the completion, for the threads the step
moves on. A group that has met: what each member
read to say on what terms it meets and what it brings, the events of each member doing its
part, and that they did it together. Otherwise the events of the thread's own step. A
step that cannot be taken has no events. -/
def ofStep (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) : List Event :=
  if Step.parked sem m s.machine id then
    match Step.completes? s.machine id with
    | some (a, ps) =>
      -- as `Step.resume`: with an aligned arrival and a thread missing the step fails
      if ps.any (·.2.aligned) && Step.missing s.machine id.cta ps then []
      else [.barrier id.cta a (ps.map fun y => ⟨id.cta, y.1⟩) (ps.any (·.2.aligned))]
    | none         => []
  else match Step.meeting? sem m id s with
  | some (.ok (some ms)) =>
    ms.flatMap (fun x =>
      recorded m x.1 x.2.1.meets { s with oracle := [] } ++
        recorded m x.1 x.2.1.offer { s with oracle := [] }) ++
      ofAccepts m (Step.brought ms) ms (Step.enter id s) ++
      [.group (ms.map (·.1)) (ms.any (·.2.1.aligned))]
  | some _ => []
  | none   => ofThread sem m id s

/-- **The trace of a run**: the events of its steps, in order (`Run.exec`). -/
def ofRun (sem : Semantics Form) (m : LModule Form) : Run.Schedule → Exec → List Event
  | [], _        => []
  | id :: ids, s =>
    ofStep sem m id s ++
      match Step.step sem m id s with
      | .ok s'   => ofRun sem m ids s'
      | .error _ => []

/-! ## What is asked of a trace -/

namespace Op

/-- The two operations touch a byte in common. -/
def overlaps (x y : Op) : Bool :=
  x.place == y.place && decide (x.addr < y.addr + y.size) && decide (y.addr < x.addr + x.size)

/-- **The two operations conflict**: they are of different agents, overlap, and one of
them is a store (8.7.1; two operations of one thread are ordered anyway, and so are two
of one copy). An asynchronous copy is an agent of its own, also beside the thread that
initiated it. -/
def conflicts (x y : Op) : Bool :=
  x.agent != y.agent && x.overlaps y && (x.write || y.write)

/-- The scope of an atomic operation of thread `x` includes thread `y`. `.cluster` is
taken as `.cta`, which is the narrower of the two. -/
def includes (a : Atomic) (x y : ThreadId) : Bool :=
  match a.scope with
  | .cta | .cluster => x.cta == y.cta
  | .gpu | .sys     => true

/-- **The two operations are morally strong relative to each other** (8.7), for two
threads: each is part of an atomic operation whose scope includes the other thread, and
they are on the same bytes. -/
def morallyStrong (x y : Op) : Bool :=
  match x.atomic, y.atomic with
  | some a, some b =>
    includes a x.id y.id && includes b y.id x.id && x.place == y.place && x.addr == y.addr &&
      x.size == y.size
  | _, _ => false

end Op

/-- **The agents that are after**, when one more event has happened: given the agents
everything of which from now on is after some operation, those of which that holds after
the event.

* A barrier that completes for a thread that is after puts every thread it completes for
  after.
* A copy that a thread which is after initiates is after.
* A thread that sees a copy complete which is after is after: "writes performed by
  `cp.async` operations are made visible to the executing thread only after" its wait
  (9.7.10.28.3.3). Nothing else puts a thread after a copy: not the thread's own later
  steps, and not a barrier while the thread has not waited. -/
def step (S : List Agent) : Event → List Agent
  | .barrier _ _ ids _ =>
    if ids.any (fun j => S.contains (j, none)) then S ++ ids.map (·, none) else S
  | .initiate j k => if S.contains (j, none) then (j, some k) :: S else S
  | .observe j ks => if ks.any (fun k => S.contains (j, some k)) then (j, none) :: S else S
  | _ => S

/-- The agents that are after, when these events have happened. -/
def later : List Event → List Agent → List Agent
  | [], S     => S
  | e :: r, S => later r (step S e)

/-- Every later operation that is `bad` beside `x` is by an agent that is after `x`; `S`
are the agents that are after it so far. -/
def scan (bad : Op → Op → Bool) (x : Op) : List Agent → List Event → Bool
  | _, []         => true
  | S, .op y :: r => (!bad x y || S.contains y.agent) && scan bad x S r
  | S, e :: r     => scan bad x (step S e) r

/-- Every two operations that are `bad` beside each other are ordered. -/
def check (bad : Op → Op → Bool) : List Event → Bool
  | []        => true
  | .op x :: r => scan bad x [x.agent] r && check bad r
  | _ :: r    => check bad r

/-- Every two operations that conflict are ordered. -/
def synchronized (tr : List Event) : Bool := check Op.conflicts tr

/-- Every two operations that conflict are ordered, or morally strong. -/
def raceFree (tr : List Event) : Bool := check (fun x y => x.conflicts y && !x.morallyStrong y) tr

/-- The way thread `id` took, from events latest first: the places of its steps, the
last first. -/
def pathOf (id : ThreadId) (seen : List Event) : List (Nat × Nat) :=
  seen.filterMap fun
    | .at j f pc => if j == id then some (f, pc) else none
    | _          => none

/-- The threads took the same way. -/
def alike (seen : List Event) : List ThreadId → Bool
  | []      => true
  | j :: js => js.all fun k => pathOf k seen == pathOf j seen

/-- The way thread `id` takes in the whole trace: the places of its steps, in order. -/
def way (id : ThreadId) (tr : List Event) : List (Nat × Nat) :=
  tr.filterMap fun
    | .at j f pc => if j == id then some (f, pc) else none
    | _          => none

/-- **Thread `u` goes the way `P`** in the trace: it has gone it and beyond, or it is on
it and has not exited. A thread that left the way, or exited before its end, does not. -/
def goes (tr : List Event) (P : List (Nat × Nat)) (u : ThreadId) : Bool :=
  P.isPrefixOf (way u tr) || ((way u tr).isPrefixOf P && !tr.contains (.exit u))

/-- From here on, with the events `seen` before (latest first), in the trace `tr` of the
threads `threads`: the threads of every aligned barrier completion took the same way to
it, and every thread of the CTA goes that way; the threads of every aligned group took
the same way. -/
def uniformFrom (threads : List ThreadId) (tr : List Event) (seen : List Event) :
    List Event → Bool
  | []     => true
  | e :: r =>
    (match e with
      | .barrier c _ ids true =>
        alike seen ids &&
          (match ids with
            | []     => true
            | j :: _ => (threads.filter (·.cta == c)).all (goes tr (pathOf j seen).reverse))
      | .group ids true       => alike seen ids
      | _                     => true) && uniformFrom threads tr (e :: seen) r

/-- The check of `Uniform`, for the trace of a launch with the threads `threads`. -/
def uniform (threads : List ThreadId) (tr : List Event) : Bool := uniformFrom threads tr [] tr

/-- **Every two conflicting memory operations of different threads are ordered**, by the
order of a thread and by barriers. -/
def Synchronized (tr : List Event) : Prop := synchronized tr = true

/-- **There is no data race** (8.7.1): two conflicting operations are ordered, or morally
strong relative to each other. -/
def RaceFree (tr : List Event) : Prop := raceFree tr = true

/-- **Threads that execute an aligned instruction came to it alike**, in the trace of a
launch with the threads `threads`: those a barrier completes for by an aligned
instruction took the same way to it, and every thread of their CTA goes that way too,
whether the barrier completes for it then, did before, or will; those of an aligned group
took the same way. -/
def Uniform (threads : List ThreadId) (tr : List Event) : Prop := uniform threads tr = true

end Trace

end PTX
