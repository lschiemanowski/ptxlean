module

public import PTXLean.Core.Machine.Launch

/-!
# The machine state: definitions

The state of one launch: the memory all threads see, and for each CTA its shared memory
and its threads.

```
Machine
├─ launch                  what is fixed while it runs
├─ global, const, param    one memory each
└─ CTAs
   ├─ shared memory
   ├─ mbarrier objects     each at an offset of the shared memory
   └─ threads              each a `Thread`
```

**All threads exist from the start**, each at the first instruction of the kernel. The
device starts CTAs as others finish; that is one of the orders in which the threads here
can take their steps, because a thread that has not moved has done nothing another could
observe. So whatever holds for every order holds on the device.

**The life of a CTA.** One thing about a CTA whose threads have not moved can be observed:
whether its shared memory is there for the other CTAs of its cluster. The spec says the
CTA that accesses "has to make sure that the shared memory of the peer CTA exists" and
that the peer "hasn't exited" (2.2.2); its examples meet at a cluster barrier first. So a
CTA has **started** once one of its threads has taken a step (`Cta.started`, set by the
kernel through `Machine.markStarted`), it has exited when all its threads have
(`Machine.ctaDone`), and its shared memory is there for its peers only in between
(`Machine.ctaLive`, `Machine.sharedOwner?`). At the start no CTA has started. A program
that reaches into a peer without making sure of it first therefore has an order of steps
in which that access is undefined.

**How it starts.** The memory at the start is not computed either. A `Start` supplies it:
the arguments of the kernel, global and constant memory as they are now, and for every CTA
and thread the regions of shared memory and of the kernel's frame variables, with the
bytes they hold at first (8.2.6: unknown but constant). `Machine.init` checks that the
memory is what the module and the launch call for, and gives no machine otherwise. What
it builds:

* global and constant memory: as supplied. They belong to the context, not to the launch
  (5.1.4, Table 7): initializers are applied when the module is loaded, and a launch sees
  what earlier launches left (`scripts/probes/global-persist.ptx`). So the contents are
  free. What is required is a region for each variable the layout places, at its place,
  with its size (`Layout.holds`); that global regions lie outside every window; and that
  constant ones lie inside theirs and are read-only. The memory right after loading,
  `Layout.image`, is one such memory if the layout places no variable the module only
  declares (`Layout.holds_image`), and so is the memory a launch ends with, which is how
  launches follow one another.
* parameter memory: one read-only region per kernel parameter, at its place, holding the
  argument.
* shared memory of a CTA of rank `r`: one region for each `.shared` variable the layout
  places that has storage of its own (`Start.sharedStatics`), at its place in the slice
  of rank `r`; and, if the launch asks for dynamic
  shared memory, one more region of that size in the slice. The `.extern .shared` arrays
  of open size are names for that region and must be placed at its start.
* each thread: one call of the kernel, with the regions of its frame variables
  (`Thread.push`).

**Variables without storage.** The layout may leave a static variable without a place and
a call a frame variable without a region (`Memory/Layout.lean`, `Thread/Basic.lean`),
because the assembler drops what the code does not use. Such a variable has no address
(`Machine.addr?`), and naming it is undefined behaviour. `Start.placesNamed` says that
every variable the code names has storage at the start; a theorem about a program assumes
it, or more.

The `mbarrier` objects of a CTA are with it (`Cta.mbars`); the arrivals of a thread at
the barriers and its asynchronous copies are with the thread (`Thread.arrivals`,
`Thread.copies`). The trace is no part of the machine (`Core/Trace`).
-/

@[expose] public section

namespace PTX

universe u

/-- What the memory of a launch holds at the start. -/
structure Start where
  /-- The arguments of the kernel, in the order of its parameters. -/
  args   : List (Array (BitVec 8)) := []
  /-- Global memory as it is when the launch begins: the variables of the module and what
  the host allocated. -/
  global : Mem := {}
  /-- Constant memory as it is when the launch begins. -/
  const  : Mem := {}
  /-- For each CTA, the regions of its shared memory. -/
  shared : List (List Region) := []
  /-- For each CTA and each of its threads, the regions of the frame variables of the
  kernel, as `Thread.push` takes them. -/
  frames : List (List (List (Option Region))) := []
deriving DecidableEq, Repr

/-- One CTA (thread block). -/
structure Cta where
  shared  : Mem := {}
  threads : List Thread := []
  /-- One of its threads has taken a step. From then on, until it exits, its shared memory
  is there for the other CTAs of its cluster. -/
  started : Bool := false
  /-- Its `mbarrier` objects, each at an offset of its shared memory
  (`Memory/Mbarrier.lean`). While an object lives its eight bytes are no memory. -/
  mbars   : Mbars := {}
deriving DecidableEq, Repr

/-- The state of one launch. -/
structure Machine where
  launch : Launch
  global : Mem := {}
  const  : Mem := {}
  /-- The kernel parameters. -/
  param  : Mem := {}
  /-- The CTAs, by linear index in the grid. -/
  ctas   : List Cta := []
deriving DecidableEq, Repr

/-- Apply `f` to element `i` of a list, if there is one. -/
def modifyAt {α : Type u} (l : List α) (i : Nat) (f : α → α) : List α :=
  match l[i]? with
  | some a => l.set i (f a)
  | none   => l

namespace Layout

variable {Form : Type u}

/-- The memory holds the variables of a state space that the layout places: for each, a
region at its place, of its size, writable or not as given. What the regions contain is
free. A variable the module only declares (`.extern`) is among them if it is placed: a
place means storage. -/
def holds (l : Layout) (m : LModule Form) (space : StateSpace) (writable : Bool) (mem : Mem) :
    Bool :=
  ((l.statics m).filter fun s => s.var.space == space).all
    fun s => mem.regions.any fun r =>
      r.base == s.place.offset && r.size == s.place.size && r.writable == writable

end Layout

namespace Start

variable {Form : Type u}

/-- The regions of the kernel parameters: argument `j` at the place of parameter `j`,
read-only. `none` if an argument is missing or has the wrong size. -/
def paramRegions (s : Start) (l : Launch) (f : LFunction Form) : Option (List Region) :=
  if s.args.length == f.params.length then
    (f.params.zip s.args).mapM fun (p, bytes) =>
      match p with
      | .reg _ => none
      | .var v =>
        (l.params[v.idx]?.bind id).bind fun place =>
          if bytes.size == place.size then
            some { base := place.offset, bytes, writable := false }
          else none
  else none

/-- Global and constant memory are what the module calls for: well formed; holding the
variables the module defines, the constant ones read-only; global regions outside every
window and below `2^bits`; constant regions inside the constant window and read-only. -/
def memOk (s : Start) (l : Layout) (m : LModule Form) : Bool :=
  let w := l.windows
  decide s.global.WellFormed && decide s.const.WellFormed &&
  l.holds m .global true s.global && l.holds m .const false s.const &&
  (s.global.regions.all fun r =>
    decide (r.base + r.size ≤ 2 ^ m.config.addressSize.bits) &&
      w.all.all fun v => (⟨v.base, v.size⟩ : Placement).disjoint ⟨r.base, r.size⟩) &&
  (s.const.regions.all fun r => !r.writable && decide (r.base + r.size ≤ w.const.size))

/-- The `.shared` variables the layout places that have storage of their own, with their
places: those the module defines, and those it declares with a size (`.extern`). The
toolchain gives the latter storage like the others: on an RTX 5090 an `.extern .shared`
array of 16 bytes that nothing defines is stored to and read
(`scripts/probes/shared-extern-sized.ptx`). The `.extern .shared` arrays of open size are
names for the dynamic shared memory and not among them. -/
def sharedStatics (l : Launch) (m : LModule Form) : List Static :=
  (l.layout.statics m).filter fun s => s.var.space == .shared && !s.var.isLaunchShared

/-- The regions are the shared memory of a CTA of the given rank: one writable region for
each `.shared` variable that has storage of its own, at its place in the slice, and after them one
for the dynamic shared memory if the launch asks for any. That one lies in the slice, and
the `.extern .shared` arrays of open size are placed at its start. -/
def sharedOk (l : Launch) (m : LModule Form) (rank : Nat) (rs : List Region) : Bool :=
  let w := l.layout.windows
  let statics := sharedStatics l m
  let dyn := rs.drop statics.length
  rs.length == statics.length + (if l.dynamicShared == 0 then 0 else 1) &&
  ((statics.zip rs).all fun (s, r) =>
    r.writable && r.base == s.place.offset + w.sliceBase rank && r.size == s.place.size) &&
  dyn.all fun r =>
    r.writable && r.size == l.dynamicShared &&
    decide (w.sliceBase rank ≤ r.base) && decide (r.base + r.size ≤ w.sliceBase (rank + 1)) &&
    (l.layout.statics m).all fun s =>
      !s.var.isLaunchShared || s.place.offset + w.sliceBase rank == r.base

/-- Every variable the code of the launch names has storage when the launch begins: the
static ones in the layout, for the kernel and the functions it can reach
(`LModule.reach`), and the frame variables of the kernel in every thread. (A later call is
given its regions when it is made.) Another kernel of the module does not count. -/
def placesNamed (s : Start) (l : Launch) (m : LModule Form) : Bool :=
  l.layout.placesNamed m (m.reach l.entry) &&
  match m.funcs[l.entry]? with
  | none   => false
  | some f => s.frames.all fun ts => ts.all fun rs => Frame.placesNamed f rs

end Start

namespace Machine

variable {Form : Type u}

/-- One CTA at the start: its shared memory, and its threads each in a call of the
kernel. -/
def initCta (m : LModule Form) (l : Launch) (cta : Nat) (shared : List Region)
    (frames : List (List (Option Region))) : Option Cta :=
  if Start.sharedOk l m (l.ctarank cta) shared && frames.length == l.block.count then
    (Mem.allocAll {} shared).bind fun sh =>
    (frames.mapM fun rs => ({} : Thread).push m l.entry l.layout.windows rs).map fun threads =>
      { shared := sh, threads }
  else none

/-- The machine at the start of a launch. `none` if the launch is not admissible or the
memory supplied is not what the module and the launch call for. -/
def init (m : LModule Form) (l : Launch) (s : Start) : Option Machine :=
  match m.funcs[l.entry]? with
  | none => none
  | some f =>
    if l.admissible m && s.memOk l.layout m &&
        s.shared.length == l.grid.count && s.frames.length == l.grid.count then
      ((s.paramRegions l f).bind (Mem.allocAll {})).bind fun param =>
      ((List.range l.grid.count).mapM fun i =>
          initCta m l i (s.shared.getD i []) (s.frames.getD i [])).map
        fun ctas => { launch := l, global := s.global, const := s.const, param, ctas }
    else none

/-! ## Threads and CTAs -/

def cta? (M : Machine) (cta : Nat) : Option Cta := M.ctas[cta]?

def thread? (M : Machine) (id : ThreadId) : Option Thread :=
  (M.ctas[id.cta]?).bind (·.threads[id.thread]?)

/-- Replace the state of a thread. -/
def setThread (M : Machine) (id : ThreadId) (t : Thread) : Machine :=
  { M with ctas := modifyAt M.ctas id.cta fun c => { c with threads := c.threads.set id.thread t } }

/-- The shared memory of a CTA. -/
def shared? (M : Machine) (cta : Nat) : Option Mem := (M.ctas[cta]?).map (·.shared)

def setShared (M : Machine) (cta : Nat) (mem : Mem) : Machine :=
  { M with ctas := modifyAt M.ctas cta fun c => { c with shared := mem } }

/-- The `mbarrier` objects of a CTA. -/
def mbars? (M : Machine) (cta : Nat) : Option Mbars := (M.ctas[cta]?).map (·.mbars)

def setMbars (M : Machine) (cta : Nat) (ms : Mbars) : Machine :=
  { M with ctas := modifyAt M.ctas cta fun c => { c with mbars := ms } }

/-- The states the arrivals at the `mbarrier` objects of the launch returned, in every
CTA. -/
def mbarTokens (M : Machine) : List Mbar.Token := M.ctas.flatMap (·.mbars.tokens)

/-- **The bytes are memory an instruction can load and store**: no `mbarrier` object of
the CTA of thread `id` has one of the `n` bytes at `off` of the memory of `space`. The
objects are in shared memory, so of any other memory this holds. -/
def mbarFree (M : Machine) (id : ThreadId) (space : StateSpace) (off n : Nat) : Bool :=
  space != .shared || ((M.mbars? id.cta).map (·.free off n)).getD true

/-- Every thread of the CTA has exited. -/
def ctaDone (M : Machine) (cta : Nat) : Bool :=
  match M.ctas[cta]? with
  | some c => c.threads.all (·.done)
  | none   => true

/-- Every thread has exited. -/
def done (M : Machine) : Bool := M.ctas.all fun c => c.threads.all (·.done)

/-- Thread `id` is running: it is a thread of the machine and has not exited. -/
def running (M : Machine) (id : ThreadId) : Bool :=
  match M.thread? id with
  | some t => !t.done
  | none   => false

/-- One of the threads of the CTA has taken a step. -/
def ctaStarted (M : Machine) (cta : Nat) : Bool :=
  match M.ctas[cta]? with
  | some c => c.started
  | none   => false

/-- Record that a thread of the CTA takes a step. The kernel does this with every step of
a thread. -/
def markStarted (M : Machine) (cta : Nat) : Machine :=
  { M with ctas := modifyAt M.ctas cta fun c => { c with started := true } }

/-- The CTA has started and has not exited: its shared memory is there for the other CTAs
of its cluster (2.2.2). -/
def ctaLive (M : Machine) (cta : Nat) : Bool := M.ctaStarted cta && !M.ctaDone cta

/-- The CTAs of the cluster of a CTA. A launch without clusters has clusters of one
CTA. -/
def clusterCtas (M : Machine) (cta : Nat) : List Nat :=
  (List.range M.launch.nctarank).map (M.launch.ctaOfRank cta)

/-- **The barrier of the cluster of CTA `cta` has completed `k` times**: every thread of
the cluster that has not exited has arrived at it `k` times or more. "When all non-exited
threads in the cluster have executed `barrier.cluster.arrive`, the barrier completes and
is automatically reinitialized" (9.7.15.3). A thread only arrives or exits, so once this
holds it holds from then on. (While a thread of the cluster has not exited, the arrivals
of the others are as many as the fewest or one more, so this is the number of
completions; when all have exited it holds of every `k`, and nobody asks.) -/
def clusterDone (M : Machine) (cta k : Nat) : Bool :=
  (M.clusterCtas cta).all fun c =>
    (List.range M.launch.block.count).all fun t =>
      (M.thread? ⟨c, t⟩).all fun th => th.done || decide (k ≤ th.cluster.arrived)

/-! ## Memory as a thread sees it -/

/-- The memory of a state space for a thread: global, constant and parameter memory are
the machine's, shared memory is that of its CTA, local memory its own. -/
def mem? (M : Machine) (id : ThreadId) : StateSpace → Option Mem
  | .global => some M.global
  | .const  => some M.const
  | .param  => some M.param
  | .shared => M.shared? id.cta
  | .local  => (M.thread? id).map (·.local)
  | _       => none

/-- Replace the memory of a state space for a thread. -/
def setMem (M : Machine) (id : ThreadId) (space : StateSpace) (mem : Mem) : Machine :=
  match space with
  | .global => { M with global := mem }
  | .const  => { M with const := mem }
  | .param  => { M with param := mem }
  | .shared => M.setShared id.cta mem
  | .local  =>
    match M.thread? id with
    | some t => M.setThread id { t with «local» := mem }
    | none   => M
  | _       => M

/-- The CTA whose shared memory holds offset `off` of the shared window, for an access
with `.shared::cluster` by a thread of CTA `cta`: the CTA of its cluster that owns the
slice. `none` if there is no such CTA in the cluster, or it is another CTA that has not
started or has exited (2.2.2). -/
def sharedOwner? (M : Machine) (cta off : Nat) : Option Nat :=
  let rank := M.launch.layout.windows.owner off
  if rank < M.launch.nctarank then
    let c := M.launch.ctaOfRank cta rank
    if c == cta || M.ctaLive c then some c else none
  else none

/-- Where a variable is for a thread: the state space whose memory holds it (as
`Machine.mem?` gives it) and its offset there.

* A static variable is at its place in the layout, for `.shared` in the slice of the
  thread's CTA.
* A frame variable is in **local** memory, where the current call has it. That includes
  the `.param` variables of a call: the state space a variable is declared in does not say
  which memory holds it.
* A kernel parameter is in parameter memory, at its place. -/
def addr? (M : Machine) (id : ThreadId) (ref : VarRef) : Option (StateSpace × Nat) :=
  (M.thread? id).bind fun t => t.top?.bind fun f =>
    match ref.space with
    | .global | .const => (M.launch.layout.addr? (some f.func) ref).map (ref.space, ·)
    | .shared =>
      (M.launch.layout.addr? (some f.func) ref).map fun a =>
        (.shared, a + M.launch.layout.windows.sliceBase (M.launch.ctarank id.cta))
    | .local | .param =>
      match ref.scope with
      | .module   => none
      | .function =>
        match f.addr? ref.idx with
        | some a => some (.local, a)
        | none   =>
          if f.func == M.launch.entry then
            (M.launch.params[ref.idx]?.bind fun p => p).map fun p => (.param, p.offset)
          else none
    | _ => none

end Machine

end PTX
