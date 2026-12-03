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
* `arrive`: a thread signals its arrival at a barrier of its CTA.
* `barrier`: a barrier of a CTA completes for these threads, whether one of them
  arrived by an aligned instruction, and which of them waited there.
* `group`: these threads execute a collective instruction together, and whether it is an
  aligned one.
* `initiate`, `observe`: a thread initiates an asynchronous copy, and a thread has waited
  and seen copies of its complete.
* `release`, `acquire`: a thread arrives at an `mbarrier` object with release semantics,
  and a wait of a thread with acquire semantics is answered yes; each with the phase of
  the object it is about (`Phase`).
* `deliver`: an operation in flight that an `mbarrier` object tracks has completed: its
  signal was delivered to the object, in a phase.
* `fence`: a thread executes a fence (`membar`, `fence`), with what it is about.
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
  each other (PTX ISA 8.7): both strong, each an atomic operation or a load or a store
  that names a synchronization, with a scope that includes the other thread, through the
  same proxy, on the same bytes. "Two conflicting memory operations are said to be in a
  data-race if they are not related in causality order and they are not morally strong"
  (8.7.1). A counter of `atom.add` is race free and not synchronized.
* `Uniform`: the threads a barrier completes for by an aligned instruction, and the
  threads that execute an aligned collective instruction together, took the same way to
  it: the same instructions in the same order, from the start of the launch, as far as
  the arrival of each at the barrier (a thread at `bar.arrive` has gone on when the
  barrier completes). And for a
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
Everything a thread did before it arrived at a barrier is before everything a thread
that waited at the barrier does after the barrier has completed: "when the barrier
completes, prior memory accesses requested by this thread are performed relative to all
threads participating in the barrier", and `.sync` and `.red` "further guarantee that no
new memory access is requested by this thread before the barrier completes" (9.7.15.1).
A thread that arrived without waiting for the other warps (`bar.arrive`) goes on when its
own warp has arrived: what it does after its arrival is not before anything by the
barrier, and it is not after anything by it. That it has met its warp there orders
nothing here either: fewer edges. The operations of a copy are those of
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

**An `mbarrier` orders through its phases.** When a wait with acquire semantics answers
yes, "all memory accesses (except async operations) requested prior, in program order, to
`mbarrier.arrive` having release semantics during the completed phase by the
participating threads of the CTA are performed and are visible to the executing thread"
(9.7.15.16.19). So what a thread did before it arrived in a phase with release semantics
is before what a thread does after a wait that was answered yes for that phase. Nothing
more: "there is no ordering and visibility guarantee for memory accesses requested by the
thread after `mbarrier.arrive` having release semantics and prior to
`mbarrier.test_wait`", and an arrival or a wait with `.relaxed` "does not provide any
memory ordering semantics and visibility guarantees" and is no event. An initialization
and an invalidation are memory operations, stores to the eight bytes (`slot`): the other
operations on an object are not, they are what synchronizes. A phase is of one
object: the object at an address after an invalidation and a new initialization is
another (`Mbar.life`).

**A copy an `mbarrier` tracks** (`cp.async.bulk`) is an agent of its own, as a copy of
`cp.async` is. It is in the asynchronous proxy, and "a proxy fence is required to
synchronize memory operations across different proxies" (8.6): what its thread did before
is not before the copy, where for a copy of `cp.async` it is. Before such a copy is

* what the asynchronous proxy did before, for a thread that has seen that complete: "X and
  Y are performed to the same address, using the same proxy, and by the same thread block"
  (8.9.5);
* what the generic proxy did before, where a proxy fence was executed on the way from
  there to the copy (below).

What the copy did is before what a thread does after a wait with acquire semantics that
was answered yes for the phase its signal landed in: "the completion of a
`cp{.reduce}.async.bulk` operation is followed by an implicit generic-async proxy fence"
(9.7.10.28.2). Nothing else is before that wait through the copy: the complete-tx "is
ordered only with respect to the memory operations performed by the same asynchronous
instruction, and in particular it does not transitively establish ordering with respect
to prior instructions from the issuing thread" (8.9.1.1). So the completion of a copy
carries the operations of that copy and no others, also not those of an earlier copy to
the same bytes that the issuing thread had seen complete: a thread that reads the buffer
after the second copy has to be after the first by a way of its own, as it is when it
waited for both.

**A proxy fence** (`fence.proxy.async`) "establishes an ordering between memory accesses
that may happen through different proxies", here "between the async proxy and the generic
proxy", in both directions: "between a prior memory access performed via the
from-proxykind and a subsequent memory access performed via the to-proxykind"
(9.7.15.4). Such fences "take effect within a single thread", and "their cross-proxy
synchronizing effect composes with other forms of synchronization according to the rules
of the Memory Consistency Model". The rules of chapter 8 say how for one kind of proxy
fence only, the one for aliases: there is "an alias proxy fence along the base causality
path from X to Y" (8.9.5). The same is taken for this kind: an operation of the generic
proxy is before a tracked copy if a thread that is after the operation executes the
fence, and the thread that starts the copy is after that fence, as the thread itself or
through what orders threads. So every thread that has read a buffer can execute the fence
and come to a barrier, and one of them fills the buffer again after it. The fence has to
cover the memory: without a state space it covers all, with `.global` global memory, with
`.shared::cta` or `.shared::cluster` the shared memory of the CTA of the thread. In the
other direction nothing is added: what is after an operation of the asynchronous proxy
is after it through its completion, which is a fence already.

So the trace of a kernel is synchronized only if every thread that stores to the source,
or loads or stores the destination, with an instruction of its own before a copy,
executes the fence between, or one that is after it does.

**A memory fence** (`membar`, `fence.sc`, `fence.acq_rel`, with `.acquire`, `.release`)
is an event and orders nothing here: fewer edges, the safe side.

Not here: the other acquire and release patterns, the Fence-SC order, the proxies but
for what is said of a tracked copy, and the scope `.cluster`, which is taken as `.cta`.
And one edge the spec has for a tracked copy: a wait with acquire semantics makes visible
"all `cp.async.bulk` asynchronous operations using the same `mbarrier` object requested
prior, in program order, to `mbarrier.arrive` having release semantics during the
completed phase" (9.7.15.16.19). Here the copy is before the waiter through the phase its
completion landed in, and not through a later arrival of its issuer at the same object.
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

/-- The memory an access of thread `id` to a state space is in (`Machine.mem?`). For an
access to the shared memory of another CTA of the cluster, `id` is a thread of that CTA
(`Interp.home`). -/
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
  atomic : Option Sync
  /-- The operation is one of an asynchronous copy the thread initiated, the one with this
  number, and not of the thread at that point of its program (`Access.copy`). -/
  copy   : Option Nat
  /-- The synchronization a load or a store names (`Access.sync`); none for a weak one. -/
  sync   : Option Sync := none
  /-- The proxy the operation is made through (`Access.proxy`). -/
  proxy  : Proxy := .generic
deriving DecidableEq, Repr

/-- Who performs an operation: a thread, or one of its asynchronous copies. -/
abbrev Agent := ThreadId × Option Nat

/-- The agent of an operation. -/
def Op.agent (o : Op) : Agent := (o.id, o.copy)

/-- A phase of an `mbarrier` object: the CTA, the offset of the object in its shared
memory, which object at that offset it is (`Mbar.life`), and the number of the phase. -/
structure Phase where
  cta   : Nat
  addr  : Nat
  life  : Nat
  phase : Nat
deriving DecidableEq, Repr

/-- What happened in a run. -/
inductive Event where
  /-- Thread `id` executes the instruction at position `pc` of function `func`. -/
  | at (id : ThreadId) (func pc : Nat)
  /-- A memory operation. -/
  | op (o : Op)
  /-- Thread `id` signals its arrival at barrier `a` of its CTA (`bar.sync`, `bar.arrive`,
  `bar.red`). -/
  | arrive (id : ThreadId) (a : Nat)
  /-- Barrier `a` of CTA `cta` completes for the threads `ids`, of which `waiters` waited
  there. -/
  | barrier (cta a : Nat) (ids : List ThreadId) (aligned : Bool) (waiters : List ThreadId)
  /-- The threads `ids` execute a collective instruction together. -/
  | group (ids : List ThreadId) (aligned : Bool)
  /-- Thread `id` initiates its asynchronous copy number `k` (`cp.async`). -/
  | initiate (id : ThreadId) (k : Nat)
  /-- Thread `id` has waited for the groups of its copies `ks`, and seen them complete
  (`cp.async.wait_group`, `cp.async.wait_all`). -/
  | observe (id : ThreadId) (ks : List Nat)
  /-- Thread `id` arrives at an `mbarrier` object with release semantics, in this phase. -/
  | release (id : ThreadId) (p : Phase)
  /-- A wait of thread `id` with acquire semantics is answered yes: this phase is
  complete. -/
  | acquire (id : ThreadId) (p : Phase)
  /-- Thread `id` starts its operation in flight number `k`, one that is in no async-group
  and in the asynchronous proxy (`cp.async.bulk`). -/
  | issue (id : ThreadId) (k : Nat)
  /-- The operation number `k` of thread `id`, which an `mbarrier` object tracks, has
  completed: its signal was delivered to the object in this phase. -/
  | deliver (id : ThreadId) (k : Nat) (p : Phase)
  /-- Thread `id` executes a fence. -/
  | fence (id : ThreadId) (f : Fence)
  /-- Thread `id` comes to a `barrier.cluster` instruction: its `k`-th arrival (`wait`
  false), or the wait for its `k`-th arrival. `cluster` is the number of the cluster in
  the grid (`Launch.clusterIndex`); `sync` says that the instruction synchronizes memory
  (an arrival with release semantics, and every wait). -/
  | clusterCome (id : ThreadId) (cluster : Nat) (wait : Bool) (k : Nat) (sync : Bool)
  /-- Thread `id` goes on from the `barrier.cluster` instruction it came to: the threads
  `ids` of its warp, which are those that have not exited, have all come to it, and at a
  wait the barrier has completed `k` times. `aligned` says that the instruction is an
  aligned one. -/
  | clusterGo (id : ThreadId) (cluster : Nat) (wait : Bool) (k : Nat) (aligned : Bool)
      (ids : List ThreadId)
  /-- Thread `id` has returned from its kernel. -/
  | exit (id : ThreadId)
deriving DecidableEq, Repr

/-! ## The events of a step -/

/-- The bytes of an `mbarrier` object, as a store of thread `id` to them: what an
initialization and an invalidation are beside the other operations on those bytes. -/
def slot (id : ThreadId) (s : Exec) (space : Option StateSpace) (addr : Nat) : Op :=
  ⟨id, true, .of id .shared, (Interp.locate { space } addr s).2, Mbar.size, none, none, none,
    .generic⟩

/-- The event an operation of thread `id` on an `mbarrier` object is, with its answer: an
arrival with release semantics, in the phase the object is in when it arrives; a wait with
acquire semantics that was answered yes, for the phase before the one the object is in;
and for an initialization and an invalidation a store to the bytes of the object. The
bytes become an object, or memory again, so an operation of another agent on them has to
be ordered with it: an asynchronous copy to them that was not seen complete is not. -/
def ofMbar (id : ThreadId) (s : Exec) (space : Option StateSpace) (addr : Nat) :
    (op : MbarOp) → Option (Mbar.Seen × op.result) → Option Event
  | .arrive _ _ _ sync, ans =>
    if sync.isSome then
      ans.map fun x =>
        .release id ⟨id.cta, (Interp.locate { space } addr s).2, x.1.life, x.1.phase⟩
    else none
  | .test _ sync, ans =>
    if sync.isSome then
      ans.bind fun x =>
        let yes : Bool := x.2
        if yes then
          some (.acquire id ⟨id.cta, (Interp.locate { space } addr s).2, x.1.life, x.1.phase - 1⟩)
        else none
    else none
  | .init _, _     => some (.op (slot id s space addr))
  | .inval, _      => some (.op (slot id s space addr))
  | .expect _, _   => none
  | .complete _, _ => none

/-- The signals an operation of thread `id` on an object found delivered, as events: each
is of the operation in flight it was for, in the phase it landed in. -/
def landed (id : ThreadId) (s : Exec) (space : Option StateSpace) (addr : Nat)
    (seen : Mbar.Seen) : List Event :=
  seen.delivered.map fun x =>
    .deliver ⟨x.1.cta, x.1.thread⟩ x.1.op
      ⟨id.cta, (Interp.locate { space } addr s).2, seen.life, x.2⟩

/-- The deliveries an effect of thread `id` found: those before an operation on an
`mbarrier` object, and before an object begins to track an operation. They come before
the event of the effect itself. -/
def deliveries (id : ThreadId) (s : Exec) : Prog.Performed Eff → List Event
  | ⟨.mbar space addr _, ans⟩    => (ans.map fun x => landed id s space addr x.1).getD []
  | ⟨.track space addr _ _, ans⟩ => (ans.map (landed id s space addr)).getD []
  | _ => []

/-- The event an effect of thread `id` is, if it is one: a memory operation, the
initiation of an asynchronous copy, a wait that saw copies complete, an arrival at an
`mbarrier` with release semantics, or a wait at one with acquire semantics that was
answered yes. `s` is the state the instruction begins in, for where an address is; which
object an operation was on and the phase it was in is in the answer of the effect
(`Mbar.Seen`). -/
def ofPerformed (id : ThreadId) (s : Exec) : Prog.Performed Eff → Option Event
  | ⟨.load acc addr n, _⟩    =>
    some (.op ⟨id, false, .of (Interp.home acc addr id s) (Interp.locate acc addr s).1,
      (Interp.locate acc addr s).2, n,
      acc.atomic, acc.copy, acc.sync, acc.proxy⟩)
  | ⟨.store acc addr n _, _⟩ =>
    some (.op ⟨id, true, .of (Interp.home acc addr id s) (Interp.locate acc addr s).1,
      (Interp.locate acc addr s).2, n,
      acc.atomic, acc.copy, acc.sync, acc.proxy⟩)
  -- "a weak write of an unstable indeterminate value" (9.7.10.20)
  | ⟨.discard acc addr n, _⟩ =>
    some (.op ⟨id, true, .of id (Interp.locate acc addr s).1, (Interp.locate acc addr s).2, n,
      none, acc.copy, acc.sync, acc.proxy⟩)
  | ⟨.arrive a _ _ _, ans⟩   => ans.map fun _ => .arrive id a
  | ⟨.bring a _ _ _, ans⟩    => ans.map fun _ => .arrive id a
  | ⟨.initiate _ _, k⟩       => k.map (.initiate id)
  | ⟨.await _, ks⟩           => ks.map (.observe id)
  | ⟨.issue, k⟩              => k.map (.issue id)
  | ⟨.fence f, ans⟩          => ans.map fun _ => .fence id f
  -- an arrival that synchronizes: the next of the thread
  | ⟨.cluster wait _ sync, ans⟩ =>
    ans.bind fun _ => (s.machine.thread? id).map fun th =>
      .clusterCome id (s.machine.launch.clusterIndex id.cta) wait
        (if wait then th.cluster.arrived else th.cluster.arrived + 1) sync
  | ⟨.mbar space addr op, ans⟩ => ofMbar id s space addr op ans
  | _ => none

variable {Form : Type u}

/-- The memory operations of a program thread `id` runs at its instruction, from the
record of the run. -/
def recorded {α : Type} (m : LModule Form) (id : ThreadId) (p : Prog Eff α) (s : Exec) :
    List Event :=
  match Interp.decls? m s.machine id with
  | some d =>
    (Interp.record d id p s).flatMap fun e => deliveries id s e ++ (ofPerformed id s e).toList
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
      else if Step.mixed ps then []
      else [.barrier id.cta a (ps.map fun y => ⟨id.cta, y.1⟩) (ps.any (·.2.aligned))
        ((ps.filter (·.2.waits)).map fun y => ⟨id.cta, y.1⟩)]
    | none         =>
      -- A thread that arrived without waiting for the other warps: the barrier completes
      -- with its step if it is complete (`Step.passes?`); or the thread goes on, which
      -- is no event.
      match Step.passes? s.machine id with
      | some (a, some ps) =>
        if ps.any (·.2.aligned) && Step.missing s.machine id.cta ps then []
        else if Step.mixed ps then []
        else [.barrier id.cta a (ps.map fun y => ⟨id.cta, y.1⟩) (ps.any (·.2.aligned))
          ((ps.filter (·.2.waits)).map fun y => ⟨id.cta, y.1⟩)]
      | some (_, none)    => []
      | none              =>
        -- A thread that goes on from a `barrier.cluster` instruction, as `Step.resume`:
        -- its warp has come to it, and at a wait the barrier has completed.
        match Step.clusterStop? s.machine id, s.machine.thread? id with
        | some p, some th =>
          if Step.clusterGoes s.machine id p && !Step.clusterMissing s.machine id p then
            [.clusterGo id (s.machine.launch.clusterIndex id.cta) p.wait
              (if p.wait then th.cluster.waited else th.cluster.arrived) p.aligned
              (((s.machine.launch.warpThreads (Launch.warp id.thread)).filter fun k =>
                s.machine.running ⟨id.cta, k⟩).map fun k => ⟨id.cta, k⟩)]
          else []
        | _, _            => []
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

/-- The scope of a strong operation of thread `x` includes thread `y`. `.cluster` is
taken as `.cta`, which is the narrower of the two. -/
def includes (a : Sync) (x y : ThreadId) : Bool :=
  match a.scope with
  | .cta | .cluster => x.cta == y.cta
  | .gpu | .sys     => true

/-- What the operation says of itself as a strong operation (8.4): what the atomic
operation it is part of names, or what the load or the store names. None for a weak
operation. -/
def strength (o : Op) : Option Sync :=
  match o.atomic with
  | some a => some a
  | none   => o.sync

/-- **The two operations are morally strong relative to each other** (8.7), for two
threads: "each operation is strong and specifies a scope that includes the thread
executing the other operation", "both operations are performed via the same proxy", and
"they overlap completely". -/
def morallyStrong (x y : Op) : Bool :=
  match x.strength, y.strength with
  | some a, some b =>
    includes a x.id y.id && includes b y.id x.id && x.proxy == y.proxy && x.place == y.place &&
      x.addr == y.addr && x.size == y.size
  | _, _ => false

end Op

/-- What can be after an operation: an agent, with everything it does from now on; a
phase of an `mbarrier` object, with everything a thread does after a wait with acquire
semantics that is answered yes for it; the arrival of a thread at a barrier, with
everything a thread that waits there does after the barrier has completed; or a
completion of the barrier of a cluster, the `k`-th, with everything a thread does after
its wait for it. -/
inductive Mark where
  | agent (a : Agent)
  | phase (p : Phase)
  | arrival (id : ThreadId) (a : Nat)
  | round (cluster k : Nat)
deriving DecidableEq, Repr

/-- **What is after an operation**: the agents everything of which from now on is after
it, and the phases. And those of them that are after it by a way on which a thread
executed a proxy fence between the generic and the asynchronous proxy that covers the
memory of the operation (`fenced`): for an operation of the generic proxy, they are what
an operation of the asynchronous proxy can be after it through. -/
structure After where
  base   : List Mark
  fenced : List Mark := []
deriving DecidableEq, Repr

/-- The fence, executed by thread `j`, is a proxy fence between the generic and the
asynchronous proxy that covers the memory `place`: one without a state space covers every
memory, one with `.global` global memory, one with `.shared` the shared memory of the CTA
of the thread. -/
def covers (j : ThreadId) (place : Place) : Fence → Bool
  | .async none           => true
  | .async (some .global) => place == .global
  | .async (some .shared) => place == .shared j.cta
  | _                     => false

/-- **What carries "after" along**, in the generic proxy: given the agents and the phases
that are after some operation, those that are after it when one more event has happened.

* The arrival at a barrier of a thread that is after is after.
* A barrier that completes for a thread whose arrival is after puts every thread that
  waited there after. A thread that arrived without waiting is not put after by it.
* A copy that a thread which is after initiates is after (`cp.async`).
* A thread that sees a copy complete which is after is after: "writes performed by
  `cp.async` operations are made visible to the executing thread only after" its wait
  (9.7.10.28.3.3). Nothing else puts a thread after a copy: not the thread's own later
  steps, and not a barrier while the thread has not waited.
* A phase in which a thread that is after arrives with release semantics is after.
* A thread whose wait with acquire semantics is answered yes for a phase that is after is
  after.
* A completion of the barrier of a cluster for which a thread that is after arrives with
  release semantics is after, and so is a thread that goes on from its wait for a
  completion that is after: "a `barrier.cluster.arrive` operation synchronizes with a
  `barrier.cluster.wait` operation" (8.9.4), and the wait "guarantees that when it
  completes the execution, memory accesses [...] requested, in program order, prior to
  the preceding `barrier.cluster.arrive` by all threads in the cluster are complete and
  visible to the executing thread" (9.7.15.3). An arrival with `.relaxed` carries nothing:
  "there are no memory ordering and visibility guarantees". -/
def carry (S : List Mark) : Event → List Mark
  | .arrive j a => if S.contains (.agent (j, none)) then .arrival j a :: S else S
  | .barrier _ a ids _ waiters =>
    if ids.any (fun j => S.contains (.arrival j a)) then
      S ++ waiters.map fun j => .agent (j, none)
    else S
  | .initiate j k => if S.contains (.agent (j, none)) then .agent (j, some k) :: S else S
  | .observe j ks =>
    if ks.any (fun k => S.contains (.agent (j, some k))) then .agent (j, none) :: S else S
  | .release j p => if S.contains (.agent (j, none)) then .phase p :: S else S
  | .acquire j p => if S.contains (.phase p) then .agent (j, none) :: S else S
  | .clusterCome j c wait k sync =>
    if !wait && sync && S.contains (.agent (j, none)) then .round c k :: S else S
  | .clusterGo j c wait k _ _ =>
    if wait && S.contains (.round c k) then .agent (j, none) :: S else S
  | _ => S

/-- **What is after the operation `x`**, when one more event has happened. What `carry`
says, for what is after and for what is after by a way with a fence alike, and:

* The phase in which the signal of the operation in flight is delivered that `x` is an
  operation of is after: "when the current phase of the `mbarrier` object is complete, it
  implies that all asynchronous operations tracked by this phase are complete, and all
  threads participating in that `mbarrier` object can access the result"
  (9.7.10.28.1.2), and the complete-tx "has `.release` semantics at the `.cluster` scope"
  (9.7.10.28.4.1). The delivery of another operation in flight puts nothing after `x`,
  also where that operation is after `x`: its complete-tx "does not transitively
  establish ordering with respect to prior instructions from the issuing thread"
  (8.9.1.1).
* A thread that is after and executes a proxy fence that covers the memory of `x` is
  after by a way with a fence, from then on.
* An operation in flight of the asynchronous proxy which a thread starts is after: for
  an `x` of that proxy if the thread is after, since two operations of one proxy and one
  thread block are ordered where one comes before the other (8.9.5), so a second bulk
  copy to a buffer is after the first when its thread has seen the first complete; for an
  `x` of the generic proxy if the thread is after by a way with a fence. -/
def step (x : Op) (A : After) : Event → After
  | .deliver j k p => if x.agent == (j, some k) then { A with base := .phase p :: A.base } else A
  | .fence j f =>
    if covers j x.place f && A.base.contains (.agent (j, none)) then
      { A with fenced := .agent (j, none) :: A.fenced }
    else A
  | .issue j k =>
    if (if x.proxy == .async then A.base else A.fenced).contains (.agent (j, none)) then
      { A with base := .agent (j, some k) :: A.base }
    else A
  | e => ⟨carry A.base e, carry A.fenced e⟩

/-- What is after `x`, when these events have happened. -/
def later (x : Op) : List Event → After → After
  | [], A     => A
  | e :: r, A => later x r (step x A e)

/-- Every later operation that is `bad` beside `x` is by an agent that is after `x`; `A`
is what is after it so far. -/
def scan (bad : Op → Op → Bool) (x : Op) : After → List Event → Bool
  | _, []         => true
  | A, .op y :: r => (!bad x y || A.base.contains (.agent y.agent)) && scan bad x A r
  | A, e :: r     => scan bad x (step x A e) r

/-- Every two operations that are `bad` beside each other are ordered, from here on. -/
def checkFrom (bad : Op → Op → Bool) : List Event → Bool
  | []          => true
  | .op x :: r  => scan bad x ⟨[.agent x.agent], []⟩ r && checkFrom bad r
  | _ :: r      => checkFrom bad r

/-- Every two operations that are `bad` beside each other are ordered. -/
def check (bad : Op → Op → Bool) (tr : List Event) : Bool := checkFrom bad tr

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

/-- The way thread `id` took to its latest arrival at barrier `a`, from events latest
first: what it did after that arrival is left out. A thread that arrived without waiting
for the other warps has gone on by the time the barrier completes (`bar.arrive`), and how
it came to the barrier is what an aligned instruction is about. -/
def pathTo (id : ThreadId) (a : Nat) (seen : List Event) : List (Nat × Nat) :=
  pathOf id (seen.dropWhile fun e => e != .arrive id a)

/-- The threads took the same way to their arrivals at barrier `a`. -/
def alikeTo (a : Nat) (seen : List Event) : List ThreadId → Bool
  | []      => true
  | j :: js => js.all fun k => pathTo k a seen == pathTo j a seen

/-- The way thread `id` took to the `barrier.cluster` instruction it came to for the
meeting `k` (its `k`-th arrival, or the wait for it), from events latest first. A thread
of the warp may have gone on from there already when another goes on. -/
def pathToCluster (id : ThreadId) (wait : Bool) (k : Nat) (seen : List Event) :
    List (Nat × Nat) :=
  pathOf id (seen.dropWhile fun
    | .clusterCome j _ w n _ => !(j == id && w == wait && n == k)
    | _                      => true)

/-- The threads took the same way to that instruction. -/
def alikeToCluster (wait : Bool) (k : Nat) (seen : List Event) : List ThreadId → Bool
  | []      => true
  | j :: js => js.all fun i => pathToCluster i wait k seen == pathToCluster j wait k seen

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
the same way; and the threads of a warp that came to an aligned `barrier.cluster`
instruction took the same way to it. -/
def uniformFrom (threads : List ThreadId) (tr : List Event) (seen : List Event) :
    List Event → Bool
  | []     => true
  | e :: r =>
    (match e with
      | .barrier c a ids true _ =>
        alikeTo a seen ids &&
          (match ids with
            | []     => true
            | j :: _ => (threads.filter (·.cta == c)).all (goes tr (pathTo j a seen).reverse))
      | .group ids true       => alike seen ids
      | .clusterGo _ _ wait k true ids => alikeToCluster wait k seen ids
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
took the same way; and so did the threads of a warp to an aligned `barrier.cluster`
instruction, the arrival or the wait, each time one of them goes on from it. (A thread of
the warp that exited without coming to it is undefined in the step, `Step.clusterMissing`;
one that never comes keeps the others there.) The ways are compared when a thread goes
on, as those to a barrier of the CTA are when it completes: threads that stand at an
instruction which none of them has gone on from, in a trace that ends there, have not
been compared. -/
def Uniform (threads : List ThreadId) (tr : List Event) : Prop := uniform threads tr = true

end Trace

end PTX
