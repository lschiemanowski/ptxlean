module

public import PTXLean.Core.Effect
public import PTXLean.Core.Machine

/-!
# The interpreter: definitions

What each effect does to a machine. An instruction is a program over the effects; this is
where the program meets the state.

**One handler.** `Interp.handle` answers an effect for the thread that executes it, from a
state `Exec`: the machine and the answers the oracle has left. With `Prog.run` it executes
a program (`Interp.run`); with `Prog.log` it also gives the record of the run
(`Interp.record`). Execution is a function: whatever is not determined comes from the
oracle, and "the program may do this" means "for some oracle".

**The entry point** is `Interp.exec`: it finds the instruction the thread is at, and runs
the program under the declarations of that instruction. A thread that does not exist, has exited or
is not at an instruction executes nothing, whatever the program is. The handler below it
takes the declarations as given and assumes the thread is there.

**The declarations** (`Decls`) are what is declared where the instruction stands: the
configuration in force, the registers and variables of the function, and the variables of
the module. A program can build any reference, so the handler checks each one: a register
or variable that is not declared there, or not with that type or state space, stops the
run as `unsupported`. A decoder passes on the references linking made, which are
declared; one that reaches the handler undeclared is a mistake of the instruction set,
and it must not read or write a register file under a type it does not have. That holds
for the register a barrier reduction names for its result too, which the kernel writes
later (`Eff.bring`; the check was missing there until a review).

**The oracle** is a list of numbers, consumed in order. Each stands for a value of the
type that was asked for (`Code.ofNat?`), so an oracle can be written down and replayed
from a run on a device. If the list is used up, or the next number does not stand for a
value of that type, the run stops with `Stop.noAnswer`: under this oracle there is no
run. Only the kernel can say this: an instruction can fail with a `Failure`, which has no
such case. An instruction can still leave a run with no answer, by a question nothing
answers (`choose` over a type with no value of the kind asked for, or with a condition no
value meets). That the answers a question allows include what the device does is a matter
of the instruction's definition, which is trusted (`Core/Trust/Basic.lean`).

**Behaviours.** The handler cannot test the proposition of a `choose`; it hands over what
the oracle says. `Interp.Admitted` says that every answer in the record of a run is one
its effect permits (`Eff.admits`). `Interp.Behaves` is the one predicate for what a
program can do: the oracle respected what was asked, and the run ended with this result
or this failure. A run without an answer from the oracle is not a behaviour.

What each effect does:

| Effect | Answer |
|---|---|
| `ctx` | the configuration in force at the instruction, and the windows and function addresses of the layout |
| `readReg`, `readComp` | the register of the current call of the thread; undefined if it was never written |
| `writeReg`, `writeComp` | changes that register and nothing else |
| `exactOf`, `keepExact` | the exact value a register component of the current call holds besides its bits; a write of the component drops it |
| `carry`, `setCarry` | the carry flag of the thread, with the kind of instruction that wrote it; reading it is undefined while it has no value: before it was written, and after a call began or returned; and has no meaning in the model for an instruction of the other kind |
| `cluster` | the thread has come to a `barrier.cluster` instruction (`clustered`): recorded with the thread; undefined for a second arrival before the barrier has completed and for threads of a warp at different instructions, one of them aligned |
| `arrive` | the thread has arrived at a barrier of its CTA (`arrived`): the arrival is recorded with the thread; undefined or without a meaning where the arrival is not one the spec describes |
| `choices` | what the launch lists for the position of the instruction (`Launch.choices`), nothing if it lists nothing; `Sem.choice` takes the one that is listed, or asks the oracle which of several |
| `accuracy` | the bound the launch lists under the name (`Launch.accuracy`), nothing if it lists none |
| `sreg` | the value the launch and the position give (`Launch.sreg?`); for a register that changes while the launch runs, the next answer of the oracle; `unsupported` for a register the environment sets and the launch record does not list |
| `activemask` | the next answer of the oracle, a mask of the lanes of the warp, held to what the model knows: the bit of the thread itself, and no bit of a thread that has exited or is not there (`activeOk`) |
| `addrOf` | where the variable is for this thread (`Machine.addr?`); undefined if it has no storage |
| `load`, `store` | the bytes in the memory the address is in for this thread (`Interp.locate`, `Machine.mem?`): its own local memory, the shared memory of its CTA, global, constant or parameter memory; or, for a generic or `.shared::cluster` address in the slice of another CTA of its cluster, the shared memory of that CTA if it is there (`Interp.home`); undefined if the access faults |
| `forget` | the bytes lose their value, in global memory or the shared memory of the CTA of the thread; undefined if they are not bytes of one writable region, or bytes of an `mbarrier` object; not for another memory |
| `choose` | the next answer of the oracle |
| `fail` | the run stops with that failure |

**Memory events** are not kept apart: the record of a run lists every `load` and `store`
with its address and value, and `Interp.locate` says where the bytes are. A trace of a run
of several threads is read off the records of its steps.

Not here yet: the effects that are not built (`Effect/Basic.lean`); for memory, the rule
that an access to the reserved shared memory is undefined (10.29).
-/

@[expose] public section

namespace PTX

universe u

/-- The state a program runs against: the machine, and the answers the oracle has left. -/
structure Exec where
  machine : Machine
  /-- The answers of the oracle that have not been used, the next one first. -/
  oracle  : List Nat := []
deriving DecidableEq, Repr

/-- Why a run stops. -/
inductive Stop where
  /-- The program failed: undefined behaviour, or something the model has no semantics
  for. -/
  | failed (f : Failure)
  /-- The oracle has no answer left, or its next answer is not a value of the type that
  was asked for. Under this oracle there is no run; it says nothing about the program. -/
  | noAnswer
deriving DecidableEq, Repr

/-- What is declared where an instruction stands. -/
structure Decls where
  /-- The configuration in force. -/
  config  : Config
  /-- The types of the registers of the function, by number. -/
  regs    : List VarType := []
  /-- The state spaces of the variables of the function, by index. -/
  vars    : List StateSpace := []
  /-- The state spaces of the variables of the module, by index. -/
  globals : List StateSpace := []
  /-- The call tables among these variables, each with its functions. -/
  tables  : List (VarRef × List Nat) := []
  /-- The number of bytes of one element of each of these variables. -/
  elems   : List (VarRef × Nat) := []
deriving DecidableEq, Repr

namespace Decls

variable {Form : Type u}

/-- The register is declared, with this type. -/
def hasReg (d : Decls) (r : RegRef) : Bool := d.regs[r.id]? == some r.type

/-- The variable is declared, in this state space. -/
def hasVar (d : Decls) (v : VarRef) : Bool :=
  match v.scope with
  | .module   => d.globals[v.idx]? == some v.space
  | .function => d.vars[v.idx]? == some v.space

/-- What is declared at an instruction of the function `fn` that stands under `config`. -/
def of (m : LModule Form) (fn : LFunction Form) (config : Config) : Decls :=
  { config, regs := fn.regs, vars := fn.vars.map (·.space), globals := m.vars.map (·.space),
    tables :=
      (m.vars.zipIdx.filterMap fun (v, i) => v.callTable?.map (⟨.module, i, v.space⟩, ·)) ++
      (fn.vars.zipIdx.filterMap fun (v, i) => v.callTable?.map (⟨.function, i, v.space⟩, ·)),
    elems :=
      (m.vars.zipIdx.map fun (v, i) => (⟨.module, i, v.space⟩, v.decl.elemBytes)) ++
      (fn.vars.zipIdx.map fun (v, i) => (⟨.function, i, v.space⟩, v.decl.elemBytes)) }

end Decls

namespace Interp

variable {Form : Type u} {α : Type}

/-- A step of the handler: from a state to an answer and the next state, or a stop. -/
abbrev M := StateT Exec (Except Stop)

/-- Stop: the model has no semantics for this. -/
def unsupported (what : String) : Except Stop α := .error (.failed (.unsupported what))

/-- Stop: the spec gives this no meaning. -/
def undefined (why : UBReason) : Except Stop α := .error (.failed (.undefined why))

/-- The thread `id`, if it exists and has not exited. -/
def thread (id : ThreadId) (s : Exec) : Except Stop Thread :=
  match s.machine.thread? id with
  | none   => unsupported "a thread that does not exist"
  | some t => if t.done then unsupported "a thread that has exited" else .ok t

/-- Replace the state of a thread. -/
def setThread (id : ThreadId) (t : Thread) (s : Exec) : Exec :=
  { s with machine := s.machine.setThread id t }

/-- The next answer of the oracle, as a value of the coded type `c`. -/
def ask (c : Code) : M c.type := fun s =>
  match s.oracle with
  | []        => .error .noAnswer
  | n :: rest =>
    match c.ofNat? n with
    | some x => .ok (x, { s with oracle := rest })
    | none   => .error .noAnswer

/-- The next answer of the oracle, as `w` bits. -/
def askBits (w : Nat) : M (BitVec w) := ask (.bits w)

/-- Where the bytes of an access are: the state space whose memory holds them, as
`Machine.mem?` has it for the thread, and the offset there. A generic address is resolved
through the windows; an address in a state space the instruction names is an offset in
that space, except that a global address in the window of the kernel parameters is in
parameter memory (`Memory/Address.lean`). -/
def locate (acc : Access) (addr : Nat) (s : Exec) : StateSpace × Nat :=
  match acc.space with
  | none       => s.machine.launch.layout.windows.resolve addr
  | some space => s.machine.launch.layout.windows.route space addr

/-- **Whose memory an access is to.** The thread's own, as `Machine.mem?` has it for the
thread, with one exception: a generic address in the shared memory of another CTA of its
cluster. "An address in shared memory can be read and written by any thread in a CTA
cluster" (5.1.7); the shared window is that of the cluster, cut into slices, and an
address says whose shared memory it is in (`Memory/Address.lean`). Then a thread of that
CTA stands for the access, if the CTA is there: it has started and has not exited
(`Machine.sharedOwner?`; 2.2.2: the shared memory of a block is visible "to all active
blocks in the cluster"). If it is not there, a thread of no CTA stands for it, which has
no memory.

An access that names `.shared` is to the thread's own CTA: "if no sub-qualifier is
specified with the `.shared` state space, then it defaults to `::cta`"; so the exception
is for a generic address and for an instruction that says `.shared::cluster`
(`Access.cluster`). On an RTX 5090 a load with `.shared::cluster` and one with a generic
address read the shared memory of the other CTA of a cluster, and a load with `.shared`
of such an address fails the launch (`scripts/probes/cluster.py`). -/
def home (acc : Access) (addr : Nat) (id : ThreadId) (s : Exec) : ThreadId :=
  if (acc.space.isNone || acc.cluster) && (locate acc addr s).1 == .shared &&
      s.machine.launch.layout.windows.owner (locate acc addr s).2 !=
        s.machine.launch.ctarank id.cta then
    ⟨(s.machine.sharedOwner? id.cta (locate acc addr s).2).getD s.machine.ctas.length, id.thread⟩
  else id

/-- An access that finds no memory. For shared memory that is an access to the shared
memory of a CTA that is not there (`home`): a slice of the window no CTA of the cluster
owns, or a peer that has not started or has exited. The thread "has to make sure that the
shared memory of the peer CTA exists" (2.2.2), so the behaviour is undefined. For the
state spaces that have no memory in the model nothing is said. -/
def noMemory {α : Type} (space : StateSpace) (off n : Nat) : Except Stop α :=
  if space == .shared then undefined (.fault .shared (.unmapped off n))
  else unsupported "an access to a state space a thread has no memory of"

/-- The `n` bytes at `off` of the memory of `space` are memory the access can be to. None
of them is a byte of an `mbarrier` object: "performing any non-`mbarrier` [...] operations
on an initialized `mbarrier` object results in undefined behavior" (9.7.15.16). And they
lie inside the variable the access says it is to, if it names one: inside the region that
starts where the variable is. Each variable is a region of its own
(`Memory/Basic.lean`). The `mbarrier` objects are those of the CTA whose memory the
access is to (`owner`, `home`); the variable is the thread's own, so an access that says it
is to a variable and lands in the shared memory of another CTA has left it. -/
def within (acc : Access) (id : ThreadId) (s : Exec) (space : StateSpace) (mem : Mem)
    (off n : Nat) (owner : ThreadId := id) : Bool :=
  s.machine.mbarFree owner space off n &&
  match acc.var with
  | none   => true
  | some v =>
    match s.machine.addr? id v with
    | some (sp, base) =>
      sp == space && (mem.regions.find? (·.base == base)).any (·.covers off n)
    | none => false

/-- **The thread with its arrival at barrier `a` recorded**, if the arrival has a meaning
(9.7.15.1). The barrier is one of sixteen; a thread count is "a multiple of the warp
size"; the arrivals at a barrier that has not completed name the same count; and a thread
arrives once.

An aligned instruction says that "all threads in CTA will execute the same `barrier{.cta}`
instruction". So where one of two arrivals at a barrier is by an aligned instruction,
whichever came first, they have to be at the same instruction. For two threads of a warp
that is undefined otherwise ("all threads in warp [...] must execute `barrier{.cta}`
instruction in convergence"). For threads of two warps the spec does not agree with
itself: its example of a producer and a consumer has warps at `bar.arrive` and at
`bar.sync` on one barrier, both aligned forms. That case has no meaning here. -/
def arrived (id : ThreadId) (a : Nat) (count : Option Nat) (aligned waits : Bool) (t : Thread)
    (M : Machine) : Except Stop Thread :=
  match t.top? with
  | none    => unsupported "a thread that is not at an instruction"
  | some fr =>
    let others := (List.range M.launch.block.count).filterMap fun k =>
      (M.thread? ⟨id.cta, k⟩).bind fun th => (th.arrivals.find? (·.barrier == a)).map (k, ·)
    let x : Arrival :=
      { barrier := a, count, waits, aligned, site := (fr.func, fr.pc),
        stamp := others.foldl (fun n y => max n (y.2.stamp + 1)) 0 }
    let elsewhere := others.filter fun y => y.2.site != x.site && (aligned || y.2.aligned)
    if 16 ≤ a then undefined (.violated "a barrier that is not one of the sixteen of the CTA")
    else if count == some 0 then unsupported "a barrier with a thread count of 0"
    else if count.any (· % warpSize != 0) then
      undefined (.violated "a thread count of a barrier that is not a multiple of the warp size")
    else if t.arrivals.any (·.barrier == a) then
      unsupported "a thread that arrives at a barrier again before the barrier has completed"
    else if others.any (·.2.count != count) then
      unsupported "arrivals at one barrier with different thread counts"
    else if elsewhere.any (fun y => Launch.warp y.1 == Launch.warp id.thread) then
      undefined (.violated
        "threads of a warp that execute different barrier instructions, one of them aligned")
    else if !elsewhere.isEmpty then
      unsupported "threads of two warps at different barrier instructions, one of them aligned"
    else .ok { t with arrivals := x :: t.arrivals }

/-- **The thread when it has come to a `barrier.cluster` instruction** (9.7.15.3), if that
has a meaning.

* An arrival: "each thread must arrive at the barrier only once before the barrier
  completes". The barrier has completed as often as every thread of the cluster that has
  not exited has arrived (`Machine.clusterDone`); a thread that arrives when it has
  arrived more often than that arrives a second time, which is undefined.
* A wait is for the latest arrival of the thread. A wait of a thread that has not arrived
  since its last wait has no meaning here: the spec describes the wait only "after"
  an arrival.
* `.aligned` "indicates that all threads in the warp must execute the same
  `barrier.cluster` instruction". A thread of the warp that has come to another
  `barrier.cluster` instruction for the same meeting (the arrival with the same number,
  or the wait for it), one of the two aligned, makes it undefined. Each thread stays at
  its instruction until the others of its warp have come (`Step.clusterGoes`), so the
  first of two threads that go different ways still stands there when the second comes.
  A thread that still stands at the instruction before, its warp having met there, is
  only later in going on, and is not compared (found in a review: two lanes at an
  aligned arrival, of which one goes on to the aligned wait first).

The thread then stands at the instruction (`ClusterBar.stop`). -/
def clustered (id : ThreadId) (wait aligned : Bool) (t : Thread) (M : Machine) :
    Except Stop Thread :=
  match t.top? with
  | none    => unsupported "a thread that is not at an instruction"
  | some fr =>
    let elsewhere := (M.launch.warpThreads (Launch.warp id.thread)).any fun k =>
      (M.thread? ⟨id.cta, k⟩).any fun th =>
        !th.done && th.cluster.stop.any fun p =>
          p.wait == wait &&
            (if wait then th.cluster.waited == t.cluster.arrived
             else th.cluster.arrived == t.cluster.arrived + 1) &&
            p.site != (fr.func, fr.pc) && (aligned || p.aligned)
    if elsewhere then
      undefined (.violated
        "threads of a warp that execute different barrier.cluster instructions, one of them aligned")
    else if wait then
      if t.cluster.waited == t.cluster.arrived then
        unsupported "barrier.cluster.wait by a thread that has not arrived since its last wait"
      else
        .ok { t with cluster :=
          { t.cluster with waited := t.cluster.arrived,
                           stop := some ⟨true, aligned, (fr.func, fr.pc)⟩ } }
    else if !M.clusterDone id.cta t.cluster.arrived then
      undefined (.violated
        "a thread that arrives at the barrier of its cluster again before the barrier has completed")
    else
      .ok { t with cluster :=
        { t.cluster with arrived := t.cluster.arrived + 1,
                         stop := some ⟨false, aligned, (fr.func, fr.pc)⟩ } }

/-- **A mask of the lanes of a warp can be what `activemask` gives thread `id`**: it has
the bit of the thread, and every bit it has is of a thread of the warp that has not
exited. "An active thread will contribute 1 for its entry in the result and exited or
inactive or predicated-off thread will contribute 0" (9.7.15.12); the thread that
executes the instruction is active, and its guard holds. Which of the other threads are
active with it the model does not say: they take their steps one by one, and a thread
that executes the instruction together with this one on the device may be before it or
past it here. -/
def activeOk (M : Machine) (id : ThreadId) (v : BitVec 32) : Bool :=
  v.getLsbD (Launch.lane id.thread) &&
    (List.range warpSize).all fun i =>
      !v.getLsbD i || M.running ⟨id.cta, Launch.warp id.thread * warpSize + i⟩

/-- The thread with what it brings recorded in the arrival it has just made. -/
def brought (b : Brought) (t : Thread) : Thread :=
  match t.arrivals with
  | x :: r => { t with arrivals := { x with brings := some b } :: r }
  | []     => t

/-! ### The stack of a call -/

/-- **The stack of the current call of the thread.** A call that has not used its stack
has none yet: the oracle then says where its top is, an address of the local window that
is a multiple of 8, "the minimum guaranteed alignment". -/
def stackOf (id : ThreadId) : M (Thread × Stack) := fun s =>
  (thread id s).bind fun t =>
    match t.top? with
    | none    => unsupported "a thread that is not at an instruction"
    | some fr =>
      match fr.stack with
      | some st => .ok ((t, st), s)
      | none    =>
        (ask (.below (s.machine.launch.layout.windows.local.size + 1)) s).bind fun x =>
          if x.1.val % 8 != 0 then .error .noAnswer else .ok ((t, ⟨x.1.val, []⟩), x.2)

/-- The thread with `st` as the stack of its current call. -/
def withStack (t : Thread) (st : Stack) : Thread :=
  t.modifyTop fun f => { f with stack := some st }

/-- `stacksave`: the stack pointer. -/
def stackptr (id : ThreadId) : M Nat := fun s =>
  (stackOf id s).bind fun x => .ok (x.1.2.sp, setThread id (withStack x.1.1 x.1.2) x.2)

/-- **`alloca`**: "dynamically allocates memory on the stack frame of the current function
and updates the stack pointer accordingly". The oracle says where the `n` bytes begin and
what they hold: at a multiple of the alignment, which is at least 8, below the stack
pointer, and where nothing is allocated. If there is no such place there is no answer
that fits, and no run: "if sufficient memory is unavailable for allocation on the stack,
then execution of `alloca` may result in stack overflow", and "attempting to access the
allocated memory [...] will result in undefined program behavior". "`size = 0` may not
lead to a valid memory allocation": not defined. -/
def alloca (id : ThreadId) (n align : Nat) : M Nat := fun s =>
  if n == 0 then unsupported "alloca of no bytes"
  else
    (stackOf id s).bind fun x =>
      (ask (.below (x.2.machine.launch.layout.windows.local.size + 1)) x.2).bind fun b =>
        (askBits (8 * n) b.2).bind fun v =>
          if b.1.val % (max align 8) != 0 || x.1.2.sp < b.1.val + n then .error .noAnswer
          else
            match x.1.1.local.alloc ⟨b.1.val, (Mem.toBytes n v.1).toArray, true⟩ with
            | none     => .error .noAnswer
            | some mem =>
              .ok (b.1.val, setThread id
                (withStack { x.1.1 with «local» := mem }
                  { x.1.2 with allocs := (b.1.val, n) :: x.1.2.allocs }) v.2)

/-- **`stackrestore`**: "sets the current stack pointer". The value is one the stack
pointer of the call had and that is still good: its top, or where an allocation that
lives begins. What was allocated below it is freed: "accessing deallocated memory after
executing `stackrestore` results in undefined behavior", which the memory says by having
no region there. With "an arbitrary value" the instruction "may cause corruption of
stack pointer": undefined behaviour. -/
def restore (id : ThreadId) (p : Nat) : M Unit := fun s =>
  (thread id s).bind fun t =>
    match t.top?.bind (·.stack) with
    | none    =>
      undefined (.violated "stackrestore of a value that is not a stack pointer of the call")
    | some st =>
      if p == st.top || st.allocs.any (·.1 == p) then
        .ok ((), setThread id
          (withStack
            { t with «local» :=
                Thread.freeAll t.local ((st.allocs.filter fun a => decide (a.1 < p)).map (·.1)) }
            { st with allocs := st.allocs.filter fun a => decide (p ≤ a.1) }) s)
      else
        undefined (.violated "stackrestore of a value that is not a stack pointer of the call")

/-- Stop as an operation on an `mbarrier` object says. -/
def refused : Mbar.Refused → Except Stop α
  | .undefined what   => undefined (.violated what)
  | .unsupported what => unsupported what

/-- The answer `v` for a special register is none the device gives: for `%smid`, one
that is not below `%nsmid`, "`%smid` ranges from 0 to `%nsmid`-1" (10.8); where the launch
does not say how many there are, they are `2^32 - 1` at most. -/
def smidOut (r : SpecialReg) (nsmid : Option Nat) (v : Nat) : Bool :=
  r == .smid && decide (nsmid.getD (2 ^ 32 - 1) ≤ v)

/-- Where an `mbarrier` operation of thread `id` is: the offset in the shared memory of
its CTA, and the CTA. "If the address specified by `addr` does not fall within the
address window of `.shared::cta` state space then the behavior is undefined." -/
def mbarAt (id : ThreadId) (space : Option StateSpace) (addr : Nat) (s : Exec) :
    Except Stop (Nat × Cta) :=
  match s.machine.cta? id.cta with
  | none   => unsupported "a CTA that does not exist"
  | some c =>
    if (locate { space } addr s).1 == .shared then .ok ((locate { space } addr s).2, c)
    else undefined (.violated "an mbarrier that is not in the shared memory of the CTA")

/-- The object an `mbarrier` operation of thread `id` is on. "Performing any `mbarrier`
operation except `mbarrier.init` on an uninitialized `mbarrier` object results in
undefined behavior." -/
def mbarObj (id : ThreadId) (space : Option StateSpace) (addr : Nat) (s : Exec) :
    Except Stop (Nat × Cta × Mbar) :=
  (mbarAt id space addr s).bind fun (off, c) =>
    match c.mbars.find? off with
    | some o => .ok (off, c, o)
    | none   => undefined (.violated "an mbarrier operation where no mbarrier object is")

/-- The state with the objects of the CTA of thread `id` replaced. -/
def setMbars (id : ThreadId) (ms : Mbars) (s : Exec) : Exec :=
  { s with machine := s.machine.setMbars id.cta ms }

/-- **The pending signals of an object that have been delivered by now**, as the oracle
says: asked for a number, it answers 0 for no more, or `i + 1` for the pending signal at
place `i`, and is asked again. The object with those signals delivered, and the signals,
each with the phase it landed in. Nothing is asked where no signal is pending.

A delivery that has no meaning (a count of transactions out of range) is undefined
behaviour of the program: the system would perform it. -/
def deliver : Nat → Mbar → List (Mbar.Signal × Nat) → M (Mbar × List (Mbar.Signal × Nat))
  | 0, o, acc        => fun s => .ok ((o, acc.reverse), s)
  | fuel + 1, o, acc => fun s =>
    if o.signals.isEmpty then .ok ((o, acc.reverse), s)
    else
      (ask (.below (o.signals.length + 1)) s).bind fun (i, s') =>
        match (i : Fin (o.signals.length + 1)).val with
        | 0     => .ok ((o, acc.reverse), s')
        | j + 1 =>
          match o.land j with
          | .error e => refused e
          | .ok x    => deliver fuel x.1 ((x.2, o.phase) :: acc) s'

/-- The object an operation is on, as the operation finds it: with the signals delivered
that the oracle says have been. -/
def mbarLive (id : ThreadId) (space : Option StateSpace) (addr : Nat) :
    M (Nat × Cta × Mbar × Mbar.Seen) := fun s =>
  (mbarObj id space addr s).bind fun (off, c, o) =>
    (deliver o.signals.length o [] s).bind fun (x, s') =>
      .ok ((off, c, x.1, ⟨x.1.life, x.1.phase, x.2⟩), s')

/-- **An operation of thread `id` on an `mbarrier` object** (`Memory/Mbarrier.lean`).

Every operation but `init` is on the object with the signals delivered that the oracle
says have been (`deliver`).

* `init`: the eight bytes are bytes of the shared memory, at an address that is a multiple
  of 8, and none of them is of an object: "the behavior of performing an `mbarrier.init`
  operation on a memory location containing a valid `mbarrier` object is undefined".
* `inval`: the object is gone, and the eight bytes are memory again. What they hold is
  not said, so the oracle is asked for it. An object with a signal pending cannot be
  invalidated.
* `arrive`: the oracle is asked for the bits of the state. Bits the device cannot have
  given (`Mbar.admits`) are no answer: under such an oracle there is no run.
* `test`: a wait that answers yes is remembered by the object (`Mbar.waited`). -/
def mbar (id : ThreadId) (space : Option StateSpace) (addr : Nat) :
    (op : MbarOp) → M (Mbar.Seen × op.result)
  | .init count => fun s =>
    (mbarAt id space addr s).bind fun (off, c) =>
      if !c.mbars.free off Mbar.size then
        undefined (.violated "mbarrier.init where an mbarrier object is")
      else
        -- The bytes are there, at a multiple of 8. What they hold does not matter, nor
        -- whether they hold anything (`Mem.loadWith`, with no answer of the oracle).
        match c.shared.loadWith off Mbar.size 0 with
        | .error f => undefined (.fault .shared f)
        | .ok _    =>
          match Mbar.init c.mbars.next count with
          | .error e => refused e
          | .ok o    => .ok ((⟨o.life, o.phase, []⟩, ()), setMbars id (c.mbars.add off o) s)
  | .inval => fun s =>
    (mbarLive id space addr s).bind fun (y, s1) =>
      if !y.2.2.1.signals.isEmpty then
        undefined (.violated
          "mbarrier.inval of an object while an operation it tracks is in flight")
      else
        (askBits (8 * Mbar.size) s1).bind fun (b, s') =>
          match y.2.1.shared.store y.1 Mbar.size b with
          | .error f => undefined (.fault .shared f)
          | .ok mem  =>
            .ok ((y.2.2.2, ()), setMbars id (y.2.1.mbars.remove y.1)
              { s' with machine := s'.machine.setMem id .shared mem })
  | .expect n => fun s =>
    (mbarLive id space addr s).bind fun (y, s1) =>
      match y.2.2.1.expect n with
      | .error e => refused e
      | .ok o'   => .ok ((y.2.2.2, ()), setMbars id (y.2.1.mbars.set y.1 o') s1)
  | .complete n => fun s =>
    (mbarLive id space addr s).bind fun (y, s1) =>
      match y.2.2.1.completeTx n with
      | .error e => refused e
      | .ok o'   => .ok ((y.2.2.2, ()), setMbars id (y.2.1.mbars.set y.1 o') s1)
  | .arrive count drop noComplete _ => fun s =>
    (mbarLive id space addr s).bind fun (y, s1) =>
      match y.2.2.1.arrive count drop noComplete with
      | .error e => refused e
      | .ok o'   =>
        (askBits 64 s1).bind fun (b, s') =>
          if y.2.2.1.admits s.machine.mbarTokens (y.2.2.1.token b noComplete) then
            .ok ((y.2.2.2, b), setMbars id (y.2.1.mbars.set y.1
              { o' with tokens := y.2.2.1.token b noComplete :: o'.tokens }) s')
          else .error .noAnswer
  | .test probe _ => fun s =>
    (mbarLive id space addr s).bind fun (y, s1) =>
      match y.2.2.1.names probe with
      | none       =>
        undefined (.violated
          "mbarrier: a wait for a phase that is neither the current one nor the one before")
      | some false => .ok ((y.2.2.2, false), setMbars id (y.2.1.mbars.set y.1 y.2.2.1) s1)
      | some true  =>
        .ok ((y.2.2.2, true),
          setMbars id (y.2.1.mbars.set y.1 { y.2.2.1 with waited := true }) s1)

/-- The object at an address tracks the operation number `op` of thread `id` from now
on. -/
def track (id : ThreadId) (space : Option StateSpace) (addr : Nat) (op bytes : Nat) :
    M Mbar.Seen := fun s =>
  (mbarLive id space addr s).bind fun (y, s1) =>
    .ok (y.2.2.2, setMbars id
      (y.2.1.mbars.set y.1
        (y.2.2.1.attach { cta := id.cta, thread := id.thread, op, bytes })) s1)

/-- **The system will arrive at the object for the copies of thread `id`**
(`cp.async.mbarrier.arrive`): "all prior `cp.async` operations initiated by the executing
thread", which are the copies the thread has initiated so far (`Copies.all`), also those a
wait of it has seen complete. The arrival is a signal that is pending, delivered when the
oracle says (`deliver`): the copies are performed when they are initiated, and that they
are in flight is in the record of a run alone. -/
def arriveAsync (id : ThreadId) (space : Option StateSpace) (addr : Nat) (noinc : Bool) :
    M Mbar.Seen := fun s =>
  (thread id s).bind fun t =>
    (mbarLive id space addr s).bind fun (y, s1) =>
      match y.2.2.1.awaitArrival noinc with
      | .error e => refused e
      | .ok o    =>
        .ok (y.2.2.2, setMbars id
          (y.2.1.mbars.set y.1
            (o.attach { cta := id.cta, thread := id.thread, op := 0, bytes := 0, arrive := true,
                        also := t.copies.all })) s1)

/-- What an effect does when thread `id` performs it, under the declarations `d`. The thread is taken to be at that instruction (`Interp.exec`). -/
def handle (d : Decls) (id : ThreadId) : {ι : Type} → Eff ι → M ι
  | _, .ctx => fun s =>
    .ok ({ config := d.config, windows := s.machine.launch.layout.windows,
           funcs := s.machine.launch.layout.funcs, tables := d.tables, elems := d.elems }, s)
  | _, .readReg r => fun s =>
    if d.hasReg r then
      (thread id s).bind fun t =>
        match t.readReg r with
        | some v => .ok (v, s)
        | none   => undefined (.unwritten r)
    else unsupported "a register that is not declared"
  | _, .writeReg r v => fun s =>
    if d.hasReg r then
      (thread id s).bind fun t => .ok ((), setThread id (t.writeReg r v) s)
    else unsupported "a register that is not declared"
  | _, .readComp r i => fun s =>
    if d.hasReg r then
      (thread id s).bind fun t =>
        match t.readComp r i.val with
        | some v => .ok (v, s)
        | none   => undefined (.unwritten r)
    else unsupported "a register that is not declared"
  | _, .writeComp r i v => fun s =>
    if d.hasReg r then
      (thread id s).bind fun t => .ok ((), setThread id (t.writeComp r i.val v) s)
    else unsupported "a register that is not declared"
  | _, .exactOf r i => fun s =>
    if d.hasReg r then
      (thread id s).bind fun t => .ok (t.exactAt r i.val, s)
    else unsupported "a register that is not declared"
  | _, .keepExact r i c => fun s =>
    if d.hasReg r then
      (thread id s).bind fun t => .ok ((), setThread id (t.keepExact r i.val c) s)
    else unsupported "a register that is not declared"
  | _, .carry k => fun s =>
    (thread id s).bind fun t =>
      match t.carry with
      | some (k', c) =>
        if k' = k then .ok (c, s)
        else unsupported
          "a carry flag that an addition wrote and a subtraction reads, or the other way round"
      | none         => undefined .noCarry
  | _, .setCarry k c => fun s =>
    (thread id s).bind fun t => .ok ((), setThread id { t with carry := some (k, c) } s)
  | _, .arrive a count aligned waits => fun s =>
    (thread id s).bind fun t =>
      (arrived id a count aligned waits t s.machine).map fun t' => ((), setThread id t' s)
  | _, .bring a count aligned b => fun s =>
    -- the register the result goes to is one the function declares, with this type, and
    -- the component is one it has: the kernel writes it when the barrier completes
    if d.hasReg b.dst && b.comp.all (fun i => decide (i < b.dst.type.len)) then
      (thread id s).bind fun t =>
        (arrived id a count aligned true t s.machine).map fun t' =>
          ((), setThread id (brought b t') s)
    else unsupported "a register that is not declared"
  | _, .cluster wait aligned _ => fun s =>
    (thread id s).bind fun t =>
      (clustered id wait aligned t s.machine).map fun t' => ((), setThread id t' s)
  | _, .initiate dst n => fun s =>
    (thread id s).bind fun t =>
      -- where the bytes are: an address is cut to the width of the state space (6.4.1), so
      -- two addresses can name one location
      let off := (locate { space := some .shared } dst s).2
      if t.copies.clashes off n then
        undefined (.violated "two asynchronous copies of one group to the same location")
      else .ok (t.copies.next, setThread id { t with copies := t.copies.initiate off n } s)
  | _, .commit => fun s =>
    (thread id s).bind fun t => .ok ((), setThread id { t with copies := t.copies.commit } s)
  | _, .await n => fun s =>
    (thread id s).bind fun t =>
      .ok (t.copies.seen n, setThread id { t with copies := t.copies.await n } s)
  | _, .mbar space addr op => fun s => (thread id s).bind fun _ => mbar id space addr op s
  | _, .issue => fun s =>
    (thread id s).bind fun t =>
      .ok (t.copies.next, setThread id { t with copies := t.copies.issue } s)
  | _, .track space addr op bytes => fun s =>
    (thread id s).bind fun _ => track id space addr op bytes s
  | _, .arriveAsync space addr noinc => arriveAsync id space addr noinc
  | _, .pendingOf state => fun s =>
    (thread id s).bind fun _ =>
      match Mbars.pendingOf? s.machine.mbarTokens state with
      | some n => .ok (n, s)
      | none   =>
        undefined (.violated
          "mbarrier.pending_count: a state that no arrival with .noComplete returned")
  | _, .fence _ => fun s => (thread id s).bind fun _ => .ok ((), s)
  | _, .stackptr => stackptr id
  | _, .alloca n align => alloca id n align
  | _, .restore p => restore id p
  | _, .choices => fun s =>
    (thread id s).bind fun t =>
      .ok (((t.top?.bind fun f => s.machine.launch.choices.lookup (f.func, f.pc)).getD []), s)
  | _, .accuracy name => fun s => .ok (s.machine.launch.accuracy.lookup name, s)
  | _, .sreg r => fun s =>
    (thread id s).bind fun _ =>
      match s.machine.launch.sreg? id r with
      | some v => .ok (v, s)
      | none   =>
        if r.source == .varying then
          (askBits r.type.width s).bind fun (v, s') =>
            -- "`%smid` ranges from 0 to `%nsmid`-1" (10.8): an answer outside that is none
            -- the device gives, and under this oracle there is no run
            if smidOut r ((s.machine.launch.sreg? id .nsmid).map (·.toNat)) v.toNat then
              .error .noAnswer
            else .ok (v, s')
        else unsupported "a special register the launch record does not list"
  | _, .activemask => fun s =>
    (thread id s).bind fun _ =>
      (askBits 32 s).bind fun (v, s') =>
        -- an answer that names a thread which has exited, or not the thread itself, is
        -- none the device gives: under this oracle there is no run
        if activeOk s.machine id v then .ok (v, s') else .error .noAnswer
  | _, .addrOf v => fun s =>
    if d.hasVar v then
      (thread id s).bind fun _ =>
        match s.machine.addr? id v with
        | some a => .ok (a, s)
        | none   => undefined (.noStorage v)
    else unsupported "a variable that is not declared"
  | _, .load acc addr n => fun s =>
    (thread id s).bind fun _ =>
      match s.machine.mem? (home acc addr id s) (locate acc addr s).1 with
      | none     => noMemory (locate acc addr s).1 (locate acc addr s).2 n
      | some mem =>
        if within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n
            (home acc addr id s) then
          match mem.load (locate acc addr s).2 n with
          | .ok v    => .ok (v, s)
          | .error (.indeterminate _ _) =>
            -- Bytes without a value: the oracle says what they read as, this time.
            (askBits (8 * n) s).bind fun (o, s') =>
              match mem.loadWith (locate acc addr s).2 n o with
              | .ok v    => .ok (v, s')
              | .error f => undefined (.fault (locate acc addr s).1 f)
          | .error f => undefined (.fault (locate acc addr s).1 f)
        else undefined (.fault (locate acc addr s).1 (.unmapped (locate acc addr s).2 n))
  | _, .store acc addr n v => fun s =>
    (thread id s).bind fun _ =>
      match s.machine.mem? (home acc addr id s) (locate acc addr s).1 with
      | none     => noMemory (locate acc addr s).1 (locate acc addr s).2 n
      | some mem =>
        if within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n
            (home acc addr id s) then
          match mem.store (locate acc addr s).2 n v with
          | .ok mem' =>
            .ok ((), { s with machine :=
              s.machine.setMem (home acc addr id s) (locate acc addr s).1 mem' })
          | .error f => undefined (.fault (locate acc addr s).1 f)
        else undefined (.fault (locate acc addr s).1 (.unmapped (locate acc addr s).2 n))
  | _, .discard acc addr n => fun s =>
    (thread id s).bind fun _ =>
      if (locate acc addr s).1 != .global then
        undefined (.violated "discard of an address that is not in global memory")
      else
        match s.machine.mem? id .global with
        | none     => unsupported "an access to a state space a thread has no memory of"
        | some mem =>
          match mem.forget (locate acc addr s).2 n with
          | .ok mem' => .ok ((), { s with machine := s.machine.setMem id .global mem' })
          | .error f => undefined (.fault .global f)
  | _, .forget acc addr n => fun s =>
    (thread id s).bind fun _ =>
      -- No bytes: nothing happens ("ignoreBytesLeft" of a bulk copy can be 0).
      if n == 0 then .ok ((), s)
      -- Global memory and the shared memory of the CTA are there for the whole launch.
      -- Local memory is not: its regions come and go with calls, and a region that
      -- comes where one was must not find bytes without a value (`Mem.free`).
      else if (locate acc addr s).1 != .global && (locate acc addr s).1 != .shared then
        unsupported "bytes without a value in a memory other than global and shared memory"
      else
        match s.machine.mem? id (locate acc addr s).1 with
        | none     => noMemory (locate acc addr s).1 (locate acc addr s).2 n
        | some mem =>
          if within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n then
            match mem.forget (locate acc addr s).2 n with
            | .ok mem' =>
              .ok ((), { s with machine := s.machine.setMem id (locate acc addr s).1 mem' })
            | .error f => undefined (.fault (locate acc addr s).1 f)
          else undefined (.fault (locate acc addr s).1 (.unmapped (locate acc addr s).2 n))
  | _, .choose c _ => ask c
  | _, .fail f => fun _ => .error (.failed f)

/-- Run a program for thread `id` under the declarations `d`: its result and the state afterwards,
or why it stopped. -/
def run (d : Decls) (id : ThreadId) (p : Prog Eff α) (s : Exec) : Except Stop (α × Exec) :=
  p.run (handle d id) s

/-- The record of that run: the effects performed, in order, with their answers. -/
def record (d : Decls) (id : ThreadId) (p : Prog Eff α) (s : Exec) :
    List (Prog.Performed Eff) :=
  (p.log (handle d id) s).1

/-- Every answer in the record of the run is one its effect permits: the oracle respected
what was asked of it, as far as it was asked. -/
def Admitted (d : Decls) (id : ThreadId) (p : Prog Eff α) (s : Exec) : Prop :=
  ∀ e ∈ record d id p s, Eff.Admitted e

/-- What a program can do: the oracle respected what was asked of it, and the run ended
with this result and state, or with this failure. A run for which the oracle has no answer
is no behaviour: the outcomes here are those a program can have, and `noAnswer` is not
among them. -/
def Behaves (d : Decls) (id : ThreadId) (p : Prog Eff α) (s : Exec)
    (out : Except Failure (α × Exec)) : Prop :=
  Admitted d id p s ∧ run d id p s = out.mapError .failed

/-! ## The entry point -/

/-- What is declared at the instruction thread `id` is at. `none` if the thread does not exist,
has exited, or is not at an instruction of a function of the module. -/
def decls? (m : LModule Form) (M : Machine) (id : ThreadId) : Option Decls :=
  (M.thread? id).bind fun t => t.top?.bind fun f => (m.funcs[f.func]?).bind fun fn =>
    (fn.body.bind (·[f.pc]?)).map fun st => Decls.of m fn st.config

/-- Execute a program for thread `id` at the instruction it is at. A thread that is not at
an instruction executes nothing. -/
def exec (m : LModule Form) (id : ThreadId) (p : Prog Eff α) (s : Exec) :
    Except Stop (α × Exec) :=
  match decls? m s.machine id with
  | some d => run d id p s
  | none    => unsupported "a thread that is not at an instruction"

end Interp

end PTX
