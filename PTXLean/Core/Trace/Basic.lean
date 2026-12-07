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
* `op`: a memory operation, a load or a store: the thread and its cluster, the memory
  (`Place`), the address in it, the number of bytes, what an atomic operation says of
  itself (`Access.atomic`), the synchronization a load or a store names, and the proxy.
  An access to a vector is an operation for each element.
* `arrive`: a thread signals its arrival at a barrier of its CTA, and whether by an
  aligned instruction.
* `barrier`: a barrier of a CTA completes for these threads, whether one of them
  arrived by an aligned instruction, and which of them waited there.
* `group`: these threads execute a collective instruction together, and whether it is an
  aligned one.
* `initiate`, `observe`: a thread initiates an asynchronous copy, and a thread has waited
  and seen copies of its complete.
* `release`, `acquire`: a thread arrives at an `mbarrier` object with release semantics
  (and whether by `mbarrier.arrive_drop`), and a wait of a thread with acquire semantics
  is answered yes; each with the phase of the object it is about (`Phase`).
* `issue`, `deliver`: a thread starts an operation in flight of the asynchronous proxy
  (`cp.async.bulk`); and an operation in flight that an `mbarrier` object tracks has
  completed: its signal was delivered to the object, in a phase.
* `clusterCome`, `clusterGo`: a thread comes to a `barrier.cluster` instruction, and goes
  on from it.
* `fence`: a thread executes a fence (`membar`, `fence`), with what it is about and the
  cluster of the thread.
* `exit`: a thread has returned from its kernel.

**Where they come from.** The trace is read off the run and is no part of it: `ofRun`
computes it beside `Run.exec`, from the state each step begins in (`ofStep`), so nothing
of the step or the run is changed by it, and a statement about `Run.Behaves` does not
mention it. The memory operations of a step are those in the record of the programs the
step runs (`Interp.record`: the effects `load` and `store`, with where `Interp.locate`
puts them), and so is the arrival of a thread at a barrier (the effects `arrive` and
`bring`). The completion of a barrier and the meeting of a group are the kernel's, from
what `Step.completes?` and `Step.meeting?` say. A program does not perform them.

**Properties** (each a check on the list, and the proposition that it holds).

* `Synchronized`: every two memory operations of different agents (threads, and their
  asynchronous copies) that overlap, one of them a store, are ordered: the later one is
  by an agent that is after the earlier one, through its own order and what synchronizes
  (`later`): barriers, copies and their completion, the phases of an `mbarrier`, the
  Fence-SC order, and release and acquire patterns. This is the premise of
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
  trace begins with it, or it is still on it and has not exited. That is asked at each
  arrival by an aligned instruction already, of the way the thread took to it, so also
  where the barrier never completes. An aligned instruction is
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
safe side for a premise. A group step orders nothing either, a collective instruction
being no synchronization of memory, but for one that says it is (`Collective.orders`:
`bar.warp.sync`), which puts each member after what each did before.

**An `mbarrier` orders through its phases.** When a wait with acquire semantics answers
yes, "all memory accesses (except async operations) requested prior, in program order, to
`mbarrier.arrive` having release semantics during the completed phase by the
participating threads of the CTA are performed and are visible to the executing thread"
(9.7.15.16.19). So what a thread did before it arrived in a phase with release semantics
is before what a thread does after a wait that was answered yes for that phase. Nothing
more: "there is no ordering and visibility guarantee for memory accesses requested by the
thread after `mbarrier.arrive` having release semantics and prior to
`mbarrier.test_wait`", and an arrival or a wait with `.relaxed` "does not provide any
memory ordering semantics and visibility guarantees" and orders nothing. An initialization
and an invalidation are memory operations, stores to the eight bytes (`slot`). Every
other operation on an object is a use of it, a load of those bytes (`use`): two uses need
no order between them, which is what the object is for, and a use needs one with the
initialization and with the invalidation. A phase is of one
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
`.shared::cta` the shared memory of the CTA of the thread, and with `.shared::cluster`
that of every CTA of its cluster. In the
other direction nothing is added: what is after an operation of the asynchronous proxy
is after it through its completion, which is a fence already.

So the trace of a kernel is synchronized only if every thread that stores to the source,
or loads or stores the destination, with an instruction of its own before a copy,
executes the fence between, or one that is after it does.

**A memory fence** (`membar`, `fence.sc`, `fence.acq_rel`, with `.acquire`, `.release`)
orders in two ways (`carryFence`). `fence.sc` operations that are morally strong relative
to each other are ordered as the trace has them: that is a Fence-SC order (8.9.3), acyclic
and not against the causality order. And a fence with release or acquire semantics is the
first or the last operation of a pattern, with the strong loads and stores of its thread.

**Release and acquire patterns** (8.8; `carryOp`, `carryFence`). A release pattern is a
release operation, or a release fence or operation followed by a strong write; an acquire
pattern is an acquire operation, or a strong read followed by an acquire fence or an
acquire operation on the same bytes. "A release pattern X synchronizes with an acquire
pattern Y, if a write operation in X precedes a read operation in Y in observation order,
and the first operation in X and the last operation in Y are morally strong" (8.9.4); a
write precedes a read in observation order if they are morally strong and the read reads
what the write wrote (8.9.2), which in a run is the last write to those bytes before the
read. So the trace remembers which bytes hold the write of a pattern (`Mark.holds`) and
which thread has read such bytes with a strong load (`Mark.seen`), and what a thread did
before the first operation of its release pattern is before what the other does after
the last of its acquire pattern. Before and after are of instructions: the other
operations of the instruction of a release operation are not before it, and the other
half of an atomic operation that acquires is not after (`Mark.busy`, `Mark.due`, with
the event `at` as the beginning of an instruction; the events a member of a group has
for what it brings come before its `at`, and no collective form has a memory operation
there).

**Scopes.** An operation and a fence say which cluster their thread is in, so the scope
`.cluster` is that of the threads of the cluster (8.5). A vector access is an operation
for each element (8.2.4, `pieces`).

Not here: the observation order through an atomic operation of a third thread; the
patterns of asynchronous operations; the proxies but for what is said of a tracked copy
(aliases, the tensormap, fabric and readonly proxies); the promise of `.uni`.
And one edge the spec has for a tracked copy, in part: a wait with acquire semantics
makes visible "all `cp.async.bulk` asynchronous operations using the same `mbarrier`
object requested prior, in program order, to `mbarrier.arrive` having release semantics
during the completed phase" (9.7.15.16.19). Here the copy is before the waiter through
the phase its completion landed in, and through a later arrival of its issuer at the same
object with `mbarrier.arrive` (`Mark.landed`). It is not through an arrival of the issuer
that comes before the completion is delivered, where the copy may still be in flight,
and not through `mbarrier.arrive_drop`, which the sentence does not name.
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
  /-- The cluster of the thread, as its number in the grid (`Launch.clusterIndex`): what
  the scope `.cluster` of a strong operation is about. The shared memory an operation is
  to is that of a CTA of this cluster. -/
  cluster : Nat := 0
  /-- The read of an atomic reduction (`Access.red`): a strong read that observes nothing
  and completes no acquire pattern (8.11.1). -/
  red     : Bool := false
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
  `bar.red`); `aligned` says that the instruction is an aligned one. -/
  | arrive (id : ThreadId) (a : Nat) (aligned : Bool)
  /-- Barrier `a` of CTA `cta` completes for the threads `ids`, of which `waiters` waited
  there. -/
  | barrier (cta a : Nat) (ids : List ThreadId) (aligned : Bool) (waiters : List ThreadId)
  /-- The threads `ids` execute a collective instruction together; `orders` says that
  the meeting orders memory among them (`Collective.orders`). -/
  | group (ids : List ThreadId) (aligned : Bool) (orders : Bool)
  /-- Thread `id` initiates its asynchronous copy number `k` (`cp.async`). -/
  | initiate (id : ThreadId) (k : Nat)
  /-- Thread `id` has waited for the groups of its copies `ks`, and seen them complete
  (`cp.async.wait_group`, `cp.async.wait_all`). -/
  | observe (id : ThreadId) (ks : List Nat)
  /-- Thread `id` arrives at an `mbarrier` object with release semantics, in this phase;
  `drop` says that it is the arrival of `mbarrier.arrive_drop`. -/
  | release (id : ThreadId) (p : Phase) (drop : Bool)
  /-- A wait of thread `id` with acquire semantics is answered yes: this phase is
  complete. -/
  | acquire (id : ThreadId) (p : Phase)
  /-- Thread `id` starts its operation in flight number `k`, one that is in no async-group
  and in the asynchronous proxy (`cp.async.bulk`). -/
  | issue (id : ThreadId) (k : Nat)
  /-- The operation number `k` of thread `id`, which an `mbarrier` object tracks, has
  completed: its signal was delivered to the object in this phase. -/
  | deliver (id : ThreadId) (k : Nat) (p : Phase)
  /-- Thread `id` executes a fence; `cluster` is the number of its cluster in the grid. -/
  | fence (id : ThreadId) (f : Fence) (cluster : Nat)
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
    .generic, s.machine.launch.clusterIndex id.cta, false⟩

/-- A use of the `mbarrier` object by thread `id`, as a load of its bytes: an operation
on the object that is not its initialization or its invalidation. Two uses do not conflict,
which is what the object is for; a use and the initialization do, and so do a use and the
invalidation: the object "must be initialized prior to use" (9.7.15.16.4), and that the
initialization is visible to the thread that uses it is asked like the visibility of any
store. (Found in a review: a thread could use an object another thread had initialized
with nothing between them that orders memory.) -/
def use (id : ThreadId) (s : Exec) (space : Option StateSpace) (addr : Nat) : Op :=
  { slot id s space addr with write := false }

/-- The events an operation of thread `id` on an `mbarrier` object is, with its answer.
For an initialization and an invalidation a store to the bytes of the object: the
bytes become an object, or memory again, so an operation of another agent on them has to
be ordered with it: an asynchronous copy to them that was not seen complete is not. For
every other operation that was carried out, a use of the object (`use`), and then: for an
arrival with release semantics that it is one, in the phase the object is in when it
arrives; for a wait with acquire semantics that was answered yes, the same for the phase
before the one the object is in. -/
def ofMbar (id : ThreadId) (s : Exec) (space : Option StateSpace) (addr : Nat) :
    (op : MbarOp) → Option (Mbar.Seen × op.result) → List Event
  | .arrive _ drop _ sync, ans =>
    (ans.map fun x =>
      .op (use id s space addr) ::
        (if sync.isSome then
          [.release id ⟨id.cta, (Interp.locate { space } addr s).2, x.1.life, x.1.phase⟩ drop]
        else [])).getD []
  | .test _ sync, ans =>
    (ans.map fun x =>
      let yes : Bool := x.2
      .op (use id s space addr) ::
        (if sync.isSome && yes then
          [.acquire id ⟨id.cta, (Interp.locate { space } addr s).2, x.1.life, x.1.phase - 1⟩]
        else [])).getD []
  | .init _, _       => [.op (slot id s space addr)]
  | .inval, _        => [.op (slot id s space addr)]
  | .expect _, ans   => (ans.map fun _ => .op (use id s space addr)).toList
  | .complete _, ans => (ans.map fun _ => .op (use id s space addr)).toList

/-- The signals an operation of thread `id` on an object found delivered, as events: each
is of the operation in flight it was for, in the phase it landed in. -/
def landed (id : ThreadId) (s : Exec) (space : Option StateSpace) (addr : Nat)
    (seen : Mbar.Seen) : List Event :=
  seen.delivered.flatMap fun x =>
    -- an arrival of the system is for the copies of the thread it was asked for
    (if x.1.arrive then x.1.also else [x.1.op]).map fun k =>
      .deliver ⟨x.1.cta, x.1.thread⟩ k
        ⟨id.cta, (Interp.locate { space } addr s).2, seen.life, x.2⟩

/-- The deliveries an effect of thread `id` found: those before an operation on an
`mbarrier` object, and before an object begins to track an operation. They come before
the event of the effect itself. -/
def deliveries (id : ThreadId) (s : Exec) : Prog.Performed Eff → List Event
  | ⟨.mbar space addr _, ans⟩    => (ans.map fun x => landed id s space addr x.1).getD []
  | ⟨.track space addr _ _, ans⟩ => (ans.map (landed id s space addr)).getD []
  | ⟨.arriveAsync space addr _, ans⟩ => (ans.map (landed id s space addr)).getD []
  | _ => []

/-- The parts of an access of `n` bytes at `addr` that are operations of their own: for a
vector, its elements. "Memory operations with a vector data type are modeled as a set of
equivalent memory operations with a scalar data type, executed in an unspecified order
on the elements in the vector" (8.2.4). So an element of a vector access overlaps a scalar
operation on it completely, and the two can be morally strong. -/
def pieces (addr n : Nat) : Option Nat → List (Nat × Nat)
  | some e =>
    if e == 0 || n % e != 0 then [(addr, n)]
    else (List.range (n / e)).map fun i => (addr + i * e, e)
  | none   => [(addr, n)]

/-- The memory operations an access of thread `id` is: one, or one for each element of a
vector. -/
def opsOf (id : ThreadId) (s : Exec) (write : Bool) (acc : Access) (addr n : Nat) :
    List Event :=
  (pieces (Interp.locate acc addr s).2 n acc.elem).map fun p =>
    .op ⟨id, write, .of (Interp.home acc addr id s) (Interp.locate acc addr s).1, p.1, p.2,
      acc.atomic, acc.copy, acc.sync, acc.proxy, s.machine.launch.clusterIndex id.cta, acc.red⟩

/-- The events an effect of thread `id` is: the memory operations of an access, the
initiation of an asynchronous copy, a wait that saw copies complete, an arrival at an
`mbarrier` with release semantics, or a wait at one with acquire semantics that was
answered yes; none for most effects. `s` is the state the instruction begins in, for
where an address is; which object an operation was on and the phase it was in is in the
answer of the effect (`Mbar.Seen`). -/
def ofPerformed (id : ThreadId) (s : Exec) : Prog.Performed Eff → List Event
  | ⟨.load acc addr n, _⟩    => opsOf id s false acc addr n
  | ⟨.store acc addr n _, _⟩ => opsOf id s true acc addr n
  -- "a weak write of an unstable indeterminate value" (9.7.10.20)
  | ⟨.discard acc addr n, _⟩ =>
    [.op ⟨id, true, .of id (Interp.locate acc addr s).1, (Interp.locate acc addr s).2, n,
      none, acc.copy, acc.sync, acc.proxy, s.machine.launch.clusterIndex id.cta, false⟩]
  -- bytes an operation leaves "indeterminate": a weak write as well
  | ⟨.forget acc addr n, _⟩ =>
    if n == 0 then []
    else
      [.op ⟨id, true, .of id (Interp.locate acc addr s).1, (Interp.locate acc addr s).2, n,
        none, acc.copy, acc.sync, acc.proxy, s.machine.launch.clusterIndex id.cta, false⟩]
  | ⟨.arrive a _ aligned _, ans⟩ => (ans.map fun _ => .arrive id a aligned).toList
  | ⟨.bring a _ aligned _, ans⟩  => (ans.map fun _ => .arrive id a aligned).toList
  | ⟨.initiate _ _, k⟩       => (k.map (.initiate id)).toList
  | ⟨.await _, ks⟩           => (ks.map (.observe id)).toList
  | ⟨.issue, k⟩              => (k.map (.issue id)).toList
  | ⟨.fence f, ans⟩          =>
    (ans.map fun _ => .fence id f (s.machine.launch.clusterIndex id.cta)).toList
  | ⟨.cluster wait _ sync, ans⟩ =>
    (ans.bind fun _ => (s.machine.thread? id).map fun th =>
      .clusterCome id (s.machine.launch.clusterIndex id.cta) wait
        (if wait then th.cluster.arrived else th.cluster.arrived + 1) sync).toList
  | ⟨.mbar space addr op, ans⟩ => ofMbar id s space addr op ans
  -- an object begins to track an operation of the thread, or is to be arrived at for its
  -- copies: uses of the object
  | ⟨.track space addr _ _, ans⟩ => (ans.map fun _ => .op (use id s space addr)).toList
  | ⟨.arriveAsync space addr _, ans⟩ => (ans.map fun _ => .op (use id s space addr)).toList
  | _ => []

variable {Form : Type u}

/-- The memory operations of a program thread `id` runs at its instruction, from the
record of the run. -/
def recorded {α : Type} (m : LModule Form) (id : ThreadId) (p : Prog Eff α) (s : Exec) :
    List Event :=
  match Interp.decls? m s.machine id with
  | some d =>
    (Interp.record d id p s).flatMap fun e => deliveries id s e ++ ofPerformed id s e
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
read to say on what terms it meets and what it brings (its loads: the step keeps nothing
else of those programs), the events of each member doing its part, and, if no part
failed, that they did it together. Otherwise the events of the thread's own step. A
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
    -- what the programs that say the terms and the offer read: the step keeps nothing of
    -- what they did (`Step.peek`), so a store of theirs is no event
    -- A load of theirs is recorded as a weak one: it may have read what the program
    -- itself stored and the step dropped, so it observes no write of another thread.
    let loads (es : List Event) : List Event :=
      es.filterMap fun
        | .op o => if o.write then none else some (.op { o with sync := none, atomic := none })
        | _     => none
    ms.flatMap (fun x =>
      loads (recorded m x.1 x.2.1.meets { s with oracle := [] }) ++
        loads (recorded m x.1 x.2.1.offer { s with oracle := [] })) ++
      ofAccepts m (Step.brought ms) ms (Step.enter id s) ++
      -- that they did it together, if they did: a part that fails ends the step
      (match Step.step sem m id s with
       | .ok _    =>
         [.group (ms.map (·.1)) (ms.any (·.2.1.aligned)) (ms.any (·.2.1.orders))]
       | .error _ => [])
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

/-- The two operations touch a byte in common. Operations are compared byte by byte: two
that begin at different addresses and share a byte overlap, and the order between them is
asked and given for the pair. (8.9.5 says "performed to the same address" of the two ends
of a causality path; this takes that for each byte they have in common. A reading, noted
in a review.) -/
def overlaps (x y : Op) : Bool :=
  x.place == y.place && decide (x.addr < y.addr + y.size) && decide (y.addr < x.addr + x.size)

/-- **The two operations conflict**: they are of different agents, overlap, and one of
them is a store (8.7.1; two operations of one thread are ordered anyway, and so are two
of one copy). An asynchronous copy is an agent of its own, also beside the thread that
initiated it. -/
def conflicts (x y : Op) : Bool :=
  x.agent != y.agent && x.overlaps y && (x.write || y.write)

/-- The scope `σ` of a strong operation of thread `x`, of the cluster `cx`, includes
thread `y` of the cluster `cy` (8.5). -/
def reaches (σ : MemScope) (x : ThreadId) (cx : Nat) (y : ThreadId) (cy : Nat) : Bool :=
  match σ with
  | .cta        => x.cta == y.cta
  | .cluster    => cx == cy
  | .gpu | .sys => true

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
"they overlap completely". Or, in place of the first, "the operations are related in
program order": they are of one agent. (`raceFree` asks this of operations of different
agents only, `conflicts`.) -/
def morallyStrong (x y : Op) : Bool :=
  (x.agent == y.agent ||
    match x.strength, y.strength with
    | some a, some b =>
      reaches a.scope x.id x.cluster y.id y.cluster && reaches b.scope y.id y.cluster x.id x.cluster
    | _, _ => false) &&
  x.proxy == y.proxy && x.place == y.place && x.addr == y.addr && x.size == y.size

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
  /-- A `fence.sc` of thread `id`, of the cluster `cluster`, with this scope: every
  `fence.sc` after it in the Fence-SC order that is morally strong relative to it. -/
  | sc (id : ThreadId) (cluster : Nat) (scope : MemScope)
  /-- A release fence of thread `id` with this scope (`fence.release`, `fence.acq_rel`):
  every strong write of the thread from then on is a release pattern with it. -/
  | released (id : ThreadId) (cluster : Nat) (scope : MemScope)
  /-- The bytes hold, now, what a release pattern wrote, through this proxy: a pattern of
  thread `id`, whose first operation has the scope `first` and whose write has the scope
  `write`. The next write to one of the bytes takes the mark away. A strong read of exactly these bytes that is morally strong relative to the
  write observes it. -/
  | holds (place : Place) (addr size : Nat) (proxy : Proxy) (id : ThreadId) (cluster : Nat)
      (first write : MemScope)
  /-- Thread `id` has made a strong read of these bytes that observed the write of a
  release pattern of thread `by`, whose first operation has the scope `first`: an acquire
  fence of the thread, or an acquire operation of it on these bytes, completes an acquire
  pattern. -/
  | seen (id : ThreadId) (place : Place) (addr size : Nat) («by» : ThreadId) (cluster : Nat)
      (first : MemScope)
  /-- An earlier release operation of thread `id` on these bytes, with this scope, that
  carries what is after: every strong write of the thread to the same bytes from then on
  is a release pattern with it. It says nothing of what the bytes hold, and stays when
  they are written. -/
  | anchor (id : ThreadId) (place : Place) (addr size : Nat) (scope : MemScope)
  /-- The operation is one of a bulk copy of thread `id` whose completion has been
  delivered to this `mbarrier` object: a later arrival of the thread at the object with
  release semantics, by `mbarrier.arrive`, puts its phase after. -/
  | landed (id : ThreadId) (cta addr life : Nat)
  /-- Thread `id` is still in the instruction the operation is one of: what it does there
  is not after the operation in the order of the program. -/
  | busy (id : ThreadId)
  /-- Thread `id` is after from its next instruction on: it has completed an acquire
  pattern in the instruction it is in. -/
  | due (id : ThreadId)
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

/-- The fence, executed by thread `j` of the cluster `cj`, is a proxy fence between the
generic and the asynchronous proxy that covers the memory of the operation `x`: one
without a state space covers every memory, one with `.global` global memory, one with
`.shared::cta` the shared memory of the CTA of the thread, and one with
`.shared::cluster` the shared memory of every CTA of its cluster (an operation on shared
memory is by a thread of the cluster the memory belongs to). -/
def covers (j : ThreadId) (cj : Nat) (x : Op) : Fence → Bool
  | .async none           => true
  | .async (some .global) => x.place == .global
  | .async (some .shared) => x.place == .shared j.cta
  | .asyncCluster         =>
    (match x.place with
     | .shared _ => true
     | _         => false) && x.cluster == cj
  | _                     => false

/-- The two ranges of bytes of a memory have a byte in common. -/
def meet (p : Place) (a n : Nat) (q : Place) (b k : Nat) : Bool :=
  p == q && decide (a < b + k) && decide (b < a + n)

/-- **What a memory fence carries along** (8.9.3, 8.9.4, 8.8), for thread `j` of the
cluster `cj`.

* `fence.sc` (and `membar`): "a `fence.sc` operation X synchronizes with a `fence.sc`
  operation Y if X precedes Y in the Fence-SC order", which "relates every pair of
  morally strong `fence.sc` operations". The order of a run is such an order: it is
  acyclic, and it does not contradict the causality order, which is what the axiom asks
  of it (8.10.2). So the thread is after if a `fence.sc` that is after came before in the
  trace and the two are morally strong: each has a scope that includes the thread of the
  other. And its own `fence.sc` is after if the thread is, also by this very fence: a
  fence is one operation, and the order is transitive.
* A fence with `.acquire` or `.acq_rel` after a strong read that observed the write of a
  release pattern completes an acquire pattern: "a strong read on M followed by an acquire
  memory fence in program order". The pattern synchronizes if "the first operation in X
  and the last operation in Y are morally strong": the first of the release pattern and
  this fence. The thread is after, from here on.
* A fence with `.release` or `.acq_rel` of a thread that is after begins a release
  pattern with every strong write of the thread that follows: "a release or
  acquire-release memory fence followed by a strong write on M in program order", at any
  distance. A `fence.acq_rel` that completes an acquire pattern begins one with what that
  pattern brought: the fence is one operation, the last of the one pattern and the first
  of the other, and the base causality order is transitive (8.9.5). -/
def carryFence (S : List Mark) (j : ThreadId) (cj : Nat) (order : FenceOrder) (σ : MemScope) :
    List Mark :=
  let agent : Mark := .agent (j, none)
  let bySc : Bool := order == .sc && S.any fun
    | .sc i ci τ => Op.reaches τ i ci j cj && Op.reaches σ j cj i ci
    | _          => false
  let byPattern : Bool := (order == .acquire || order == .acqRel) && S.any fun
    | .seen k _ _ _ i ci τ => k == j && Op.reaches τ i ci j cj && Op.reaches σ j cj i ci
    | _                    => false
  let S1 := if bySc || byPattern then agent :: S else S
  let S2 := if order == .sc && (bySc || S.contains agent) then .sc j cj σ :: S1 else S1
  if (order == .release || order == .acqRel) && (byPattern || S.contains agent) then
    .released j cj σ :: S2
  else S2

/-- **What a memory operation carries along** (8.8, 8.9.2, 8.9.4, 8.9.5): the release and
acquire patterns of loads and stores, and a write that is observed.

A write takes away what was known of the bytes it writes (`holds`): a read of them now
observes this write. A strong write `W` of a thread, not one of an asynchronous copy,
is the write of a release pattern that carries what is after, once for each of these:

* it is a release operation (`.release`, `.acq_rel`), and its thread is after and not in
  the instruction of the operation still (`busy`), or will be after from its next
  instruction on by this very instruction (`due`: an `atom.acq_rel`, which is one
  operation, the last of the acquire pattern and the first of the release pattern). Such
  an operation is remembered for the bytes (`anchor`);
* a release fence of the thread is after (`released`);
* a release operation of the thread on the same bytes is (`anchor`): "a release or
  acquire-release operation on M followed by a strong write on M in program order".

"Any memory synchronization established by a release pattern only affects operations
occurring in program order before the first instruction in that pattern": so not the
other operations of the instruction of a release operation, the elements of a vector
store or the load of an atomic operation, and not the release operation itself.

A strong read `R` of exactly the bytes a release pattern wrote, through the same proxy,
that is morally strong relative to the write observes it: "a write W precedes a read R in
observation order if R and W are morally strong and R reads the value written by W". If
`R` is an acquire operation (`.acquire`, `.acq_rel`) the acquire pattern is complete, and
synchronizes if the first operation of the release pattern and `R` are morally strong.
Otherwise the read is remembered (`seen`), for an acquire fence, or for an acquire
operation on the same bytes, which is checked here too: "a strong read on M followed by
an acquire operation on M in program order". The thread is after from its next
instruction on (`due`): "only affects operations occurring in program order after the
last instruction in that pattern", which the other half of an atomic operation is not.

Not here (fewer edges): the observation order through an atomic operation of a third
thread ("for some atomic operation Z, W precedes Z and Z precedes R"); the patterns of an
asynchronous operation; and the second way of the causality order, through a write that
is observed without a pattern ("for some operation Z, X precedes Z in observation order,
and Z precedes Y in proxy-preserved base causality order", 8.9.5), which holds only for a
later operation to the same address through the generic proxy: a condition at the far
end of the path, which this way of carrying "after" along does not have. A read that
completes an acquire pattern is remembered as well (`seen`), which adds nothing.

The read of an atomic reduction (`Op.red`) observes nothing here and completes nothing:
"atomic reductions conceptually perform a strong read", which "does not form an acquire
pattern" (8.11.1). -/
def carryOp (S : List Mark) (o : Op) : List Mark :=
  let cleared :=
    if o.write then S.filter fun
      | .holds p a n _ _ _ _ _ => !meet p a n o.place o.addr o.size
      | _                      => true
    else S
  match o.strength with
  | none    => cleared
  | some sy =>
    if o.copy.isSome then cleared
    else if o.write then
      let carries : Bool := (sy.order == .release || sy.order == .acqRel) &&
        ((S.contains (.agent (o.id, none)) && !S.contains (.busy o.id)) || S.contains (.due o.id))
      let firsts : List MemScope :=
        (if carries then [sy.scope] else []) ++ S.filterMap fun
          | .released j _ σ   => if j == o.id then some σ else none
          | .anchor j p a n σ =>
            if j == o.id && p == o.place && a == o.addr && n == o.size then some σ else none
          | _                 => none
      (if carries then [Mark.anchor o.id o.place o.addr o.size sy.scope] else []) ++
        firsts.map (fun σ => .holds o.place o.addr o.size o.proxy o.id o.cluster σ sy.scope) ++
        cleared
    else if o.red then S
    else
      -- the two are morally strong: the scope `τ` of thread `j`, and that of this read
      let strong (j : ThreadId) (cj : Nat) (τ : MemScope) : Bool :=
        Op.reaches τ j cj o.id o.cluster && Op.reaches sy.scope o.id o.cluster j cj
      let acquires : Bool := sy.order == .acquire || sy.order == .acqRel
      -- the release patterns whose write this read observes: the thread, and the scope
      -- of the first operation
      let observed : List (ThreadId × Nat × MemScope) := S.filterMap fun
        | .holds p a n px j cj σ τ =>
          if p == o.place && a == o.addr && n == o.size && px == o.proxy && strong j cj τ then
            some (j, cj, σ)
          else none
        | _ => none
      let before : Bool := S.any fun
        | .seen k p a n j cj σ =>
          k == o.id && p == o.place && a == o.addr && n == o.size && strong j cj σ
        | _ => false
      let now : Bool := observed.any fun y => strong y.1 y.2.1 y.2.2
      let seen : List Mark :=
        observed.map fun y => .seen o.id o.place o.addr o.size y.1 y.2.1 y.2.2
      if acquires && (now || before) then .due o.id :: (seen ++ S) else seen ++ S

/-- What is after an operation to begin with: its agent, with everything it does from now
on. For an operation of a thread, the thread is still in the instruction of the operation
(`busy`). -/
def seed (x : Op) : List Mark :=
  .agent x.agent :: (if x.copy.isSome then [] else [.busy x.id])

/-- **What carries "after" along**, in the generic proxy: given the agents and the phases
that are after some operation, those that are after it when one more event has happened.

* The arrival at a barrier of a thread that is after is after.
* A barrier that completes for a thread whose arrival is after puts every thread that
  waited there after. A thread that arrived without waiting is not put after by it.
* A group that meets at an instruction which orders memory (`bar.warp.sync`) puts every
  member after, if one of them is: the barrier "guarantee[s] memory ordering among threads
  participating in barrier. Thus, threads within warp that wish to communicate via memory
  can store to memory, execute `bar.warp.sync`, and then safely read values stored by
  other threads in warp" (9.7.15.2). A group at any other collective instruction orders
  nothing.
* A copy that a thread which is after initiates is after (`cp.async`).
* A thread that sees a copy complete which is after is after: "writes performed by
  `cp.async` operations are made visible to the executing thread only after" its wait
  (9.7.10.28.3.3). Nothing else puts a thread after a copy: not the thread's own later
  steps, and not a barrier while the thread has not waited.
* A phase in which a thread that is after arrives with release semantics is after. So is
  one in which the thread of a bulk copy arrives with release semantics, by
  `mbarrier.arrive`, at the object
  that tracked the copy, after the completion of the copy has been delivered there, for
  an operation of that copy (`landed`): a wait that is answered yes for the phase makes
  visible "all `cp.async.bulk` asynchronous operations using the same `mbarrier` object
  requested prior, in program order, to `mbarrier.arrive` having release semantics during
  the completed phase" (9.7.15.16.19). A copy whose completion has not been delivered by
  then is not put before the phase by this arrival: it may still be in flight. An arrival
  of `mbarrier.arrive_drop` does not do this: the sentence names `mbarrier.arrive`, and an
  asynchronous operation is not in the program order of its thread, so the release
  pattern of the arrival does not reach it by itself. And a copy of `cp.async` is not put
  before the phase: for those the sentence before it speaks, of `cp.async.mbarrier.arrive`
  alone.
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
  | .arrive j a _ => if S.contains (.agent (j, none)) then .arrival j a :: S else S
  | .barrier _ a ids _ waiters =>
    if ids.any (fun j => S.contains (.arrival j a)) then
      S ++ waiters.map fun j => .agent (j, none)
    else S
  | .group ids _ true =>
    if ids.any (fun j => S.contains (.agent (j, none))) then
      S ++ ids.map fun j => .agent (j, none)
    else S
  | .initiate j k => if S.contains (.agent (j, none)) then .agent (j, some k) :: S else S
  | .observe j ks =>
    if ks.any (fun k => S.contains (.agent (j, some k))) then .agent (j, none) :: S else S
  | .release j p drop =>
    if S.contains (.agent (j, none)) ||
        (!drop && S.contains (.landed j p.cta p.addr p.life)) then
      .phase p :: S
    else S
  | .acquire j p => if S.contains (.phase p) then .agent (j, none) :: S else S
  | .clusterCome j c wait k sync =>
    if !wait && sync && S.contains (.agent (j, none)) then .round c k :: S else S
  | .clusterGo j c wait k _ _ =>
    if wait && S.contains (.round c k) then .agent (j, none) :: S else S
  | .fence j (.memory order σ) cj => carryFence S j cj order σ
  | .op o => carryOp S o
  -- A thread begins its next instruction: it is in the instruction of the operation no
  -- more, and after if it was to be.
  | .at j _ _ =>
    (S.filter (· != .busy j)).map fun m => if m == .due j then .agent (j, none) else m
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
  (8.9.1.1). With the phase, for an `x` of the asynchronous proxy, that its completion has
  been delivered to the object is kept (`landed`, see `carry`).
* A thread that is after and executes a proxy fence that covers the memory of `x` is
  after by a way with a fence, from then on.
* An operation in flight of the asynchronous proxy which a thread starts is after: for
  an `x` of that proxy by a thread of the same CTA if the thread is after, since two
  operations of one proxy and one thread block ("using the same proxy, and by the same
  thread block") are ordered where one comes before the other (8.9.5), so a second bulk
  copy to a buffer is after the first when its thread has seen the first complete; for an
  `x` of the generic proxy if the thread is after by a way with a fence. -/
def step (x : Op) (A : After) : Event → After
  | .deliver j k p =>
    if x.agent == (j, some k) then
      { A with base := .phase p ::
          ((if x.proxy == .async then [Mark.landed j p.cta p.addr p.life] else []) ++ A.base) }
    else A
  | .fence j f cj =>
    if covers j cj x f && A.base.contains (.agent (j, none)) then
      { A with fenced := .agent (j, none) :: A.fenced }
    else ⟨carry A.base (.fence j f cj), carry A.fenced (.fence j f cj)⟩
  | .issue j k =>
    if (if x.proxy == .async then x.id.cta == j.cta && A.base.contains (.agent (j, none))
        else A.fenced.contains (.agent (j, none))) then
      { A with base := .agent (j, some k) :: A.base }
    else A
  | e => ⟨carry A.base e, carry A.fenced e⟩

/-- What is after `x`, when these events have happened. -/
def later (x : Op) : List Event → After → After
  | [], A     => A
  | e :: r, A => later x r (step x A e)

/-- Every later operation that is `bad` beside `x` is by an agent that is after `x`; `A`
is what is after it so far. An operation is looked at with what is after before it, and
then carries along (`carryOp`). -/
def scan (bad : Op → Op → Bool) (x : Op) : After → List Event → Bool
  | _, []         => true
  | A, .op y :: r =>
    (!bad x y || A.base.contains (.agent y.agent)) && scan bad x (step x A (.op y)) r
  | A, e :: r     => scan bad x (step x A e) r

/-- Every two operations that are `bad` beside each other are ordered, from here on. What
is after an operation begins with `seed`. -/
def checkFrom (bad : Op → Op → Bool) : List Event → Bool
  | []          => true
  | .op x :: r  => scan bad x ⟨seed x, []⟩ r && checkFrom bad r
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
  pathOf id (seen.dropWhile fun
    | .arrive j b _ => !(j == id && b == a)
    | _             => true)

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
threads `threads`: every thread of the CTA goes the way a thread took to its arrival at a
barrier by an aligned instruction; the threads of every aligned barrier completion took
the same way to it, and every thread of the CTA goes that way; the threads of every
aligned group took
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
      | .arrive j _ true      =>
        (threads.filter (·.cta == j.cta)).all (goes tr (pathOf j seen).reverse)
      | .group ids true _     => alike seen ids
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
launch with the threads `threads`: every thread of the CTA goes the way a thread took to
its arrival at a barrier by an aligned instruction, also where the barrier never completes
(a `bar.arrive` whose barrier is not completed in a launch that ends); those a barrier
completes for by an aligned
instruction took the same way to it, and every thread of their CTA goes that way too,
whether the barrier completes for it then, did before, or will; those of an aligned group
took the same way; and so did the threads of a warp to an aligned `barrier.cluster`
instruction, the arrival or the wait, each time one of them goes on from it. (A thread of
the warp that exited without coming to it is undefined in the step, `Step.clusterMissing`;
one that never comes keeps the others there.) The ways to a `barrier.cluster` instruction
are compared when a thread goes on from it: threads that stand at such an instruction
which none of them has gone on from, in a trace that ends there, have not been compared.
Those to a barrier of the CTA are compared at each arrival, and again when it completes. -/
def Uniform (threads : List ThreadId) (tr : List Event) : Prop := uniform threads tr = true

end Trace

end PTX
