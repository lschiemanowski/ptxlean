module

public import PTXLean.Core.Linked
public import PTXLean.Core.Memory

/-!
# Threads: definitions

The state one thread owns: its calls in progress, its local memory and the carry flag.
Where the thread is in the grid, and the memory it shares with others, is the machine state
(`PTXLean.Core.Machine`).

**Registers** belong to a call, because a PTX register is declared in a function (5.1.1).
A register is kept per component, so that `mov.f32 v.x, a` writes one component of a
vector register and leaves the others alone (`ptxas` accepts a component as a
destination). A scalar register has the single component 0.

A component that was **never written** has no value. The spec does not say what reading
one gives, `ptxas` accepts it without a warning, and on the RTX 5090 it gave leftover data.
So a read of it returns `none`, which the kernel turns into undefined behaviour. This
promises less than "some fixed value": a compiler need not make two such reads agree.

**Frame variables.** The `.local` variables of a function exist once per call, and so do
its `.param` variables: the parameters and return values of a device function, and the
blocks a function declares to pass arguments (5.1.6). A parameter whose address is taken
"is located on the stack frame and its address is in the `.local` state space" (Table 7);
here every `.param` variable of a call is in local memory from the start, which is the same
to a program that does not guess addresses. The exception is the parameters of a kernel:
they exist once per launch and belong to the machine.

Where the variables of a call are is not computed. The spec fixes no stack layout, and a
program can observe the addresses. So whoever makes the call supplies the regions of the
frame variables, each with its address and its first contents (8.2.6: unknown but
constant), and `Frame.fits` says what the regions must satisfy. A theorem about a program
holds for every choice that fits. The regions are freed when the call returns.

A frame variable **may have no region**, like a static variable without a place
(`Memory/Layout.lean`): the assembler drops a variable the code does not use, and then
its size need not fit the local window. Such a variable has no address, and an
instruction that names it has undefined behaviour. `Frame.placesNamed` says that every
frame variable the function names has a region, and `Frame.complete` that every one has;
a theorem states the one it needs. As everywhere in `Mem`, each
variable is a region of its own, so an access that runs over the end of a local array is a
fault.

**The carry flag** belongs to the thread, not to a call, but it does not survive one: "the
condition code register is not preserved across calls" (9.7.2). So it has no value after a
call begins and after a call returns, and reading it then is undefined behaviour. It has
the kind of instruction that wrote it, an addition or a subtraction (`FlagKind`): a
device keeps the two differently, and one cannot read the flag of the other.

**Return values.** A caller is in the middle of its `call` while the callee runs, and the
frame of the caller remembers where the instruction wants the return values (`rets`), so
that the return of the callee can put them there.

Memory a call allocates while it runs (`alloca`) and the stack pointer are with the frame
(`Frame.stack`).
-/

@[expose] public section

namespace PTX

universe u

/-! ## Registers -/

/-- The register components of one call that have been written: the bits of each, under
the number of the register and of the component. A component that is not listed was never
written. -/
structure RegFile where
  cells : List ((Nat × Nat) × Nat) := []
deriving DecidableEq, Repr

namespace RegFile

/-- Set the entry for `k`, in place if there is one. -/
def put (k : Nat × Nat) (v : Nat) : List ((Nat × Nat) × Nat) → List ((Nat × Nat) × Nat)
  | [] => [(k, v)]
  | (k', v') :: rest => if k == k' then (k, v) :: rest else (k', v') :: put k v rest

/-- The bits of a component, if it was written. -/
def get (f : RegFile) (reg comp : Nat) : Option Nat := f.cells.lookup (reg, comp)

def set (f : RegFile) (reg comp : Nat) (v : Nat) : RegFile := ⟨put (reg, comp) v f.cells⟩

end RegFile

/-! ## Call frames -/

/-- **The stack of a call** (`alloca`, 9.7.19): memory "on the stack frame of the current
function" that the call allocates as it goes. "The stack grows down", and the stack
pointer is "the lowest address of the memory allocated" last. -/
structure Stack where
  /-- The stack pointer of the call while nothing is allocated. -/
  top    : Nat
  /-- The allocations that live, the latest first: where each begins in local memory, and
  its size. The latest is the lowest. -/
  allocs : List (Nat × Nat) := []
deriving DecidableEq, Repr

/-- The stack pointer. -/
def Stack.sp (s : Stack) : Nat := (s.allocs.head?.map (·.1)).getD s.top

/-- One call in progress. -/
structure Frame where
  /-- The function, as an index into the module's functions. -/
  func   : Nat
  /-- The position of the instruction the call is at. For a call that waits for a callee
  this is the `call` instruction. -/
  pc     : Nat := 0
  /-- How far that instruction has got, for an instruction that takes several steps
  (`docs/design.md`, 8.5). It is kept per frame because a caller is in the middle of its
  `call` while the callee runs. -/
  phase  : Nat := 0
  regs   : RegFile := {}
  /-- The exact values register components hold besides their bits (`Exact`), under the
  number of the register and of the component: one entry for a component, with a value
  for each element of a packed type. Every write of a component drops the entry it
  held. -/
  exacts : List ((Nat × Nat) × Exact) := []
  /-- For each variable of the function, in the order of `LFunction.vars`: where it is in
  local memory, if it lives in this frame. -/
  places : List (Option Placement) := []
  /-- For a call that waits for a callee: where its `call` instruction wants the return
  values. The return of the callee puts them there (`Step.ret`). -/
  rets   : List RetDest := []
  /-- The stack of the call, once it has used it (`stacksave`, `alloca`): where its top
  is, is asked of the oracle then. What it allocated is freed when the call returns, as
  its frame variables are, "automatically deallocated when the function exits". -/
  stack  : Option Stack := none
deriving DecidableEq, Repr

namespace Frame

/-- One component of a register, if it was written. -/
def readComp (f : Frame) (r : RegRef) (i : Nat) : Option (BitVec r.type.base.width) :=
  (f.regs.get r.id i).map (BitVec.ofNat _)

def writeComp (f : Frame) (r : RegRef) (i : Nat) (v : BitVec r.type.base.width) : Frame :=
  { f with regs := f.regs.set r.id i v.toNat,
           exacts := f.exacts.filter fun e => e.1 != (r.id, i) }

/-- The exact value a component holds besides its bits, if it holds one. -/
def exactAt (f : Frame) (r : RegRef) (i : Nat) : Option Exact := f.exacts.lookup (r.id, i)

/-- Let a component hold an exact value besides its bits. -/
def keepExact (f : Frame) (r : RegRef) (i : Nat) (c : Exact) : Frame :=
  { f with exacts := ((r.id, i), c) :: f.exacts.filter fun e => e.1 != (r.id, i) }

/-- A whole register, if every component was written. Component 0 is in the low bits. -/
def readReg (f : Frame) (r : RegRef) : Option (BitVec r.type.width) :=
  if (List.range r.type.len).all fun i => (f.regs.get r.id i).isSome then
    some (r.type.ofComponents fun i => (f.readComp r i).getD 0)
  else none

/-- Write every component of a register. -/
def writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) : Frame :=
  (List.range r.type.len).foldl (fun f i => f.writeComp r i (r.type.component v i)) f

/-- Go to the instruction at `pc`. -/
def jump (f : Frame) (pc : Nat) : Frame := { f with pc, phase := 0 }

/-- Go to the next instruction. -/
def advance (f : Frame) : Frame := f.jump (f.pc + 1)

/-- The offset in local memory of variable `idx` of the function, if it lives in the
frame. -/
def addr? (f : Frame) (idx : Nat) : Option Nat := (f.places[idx]?.bind id).map (·.offset)

/-- Where the regions of the frame start: those of its frame variables, and what it
allocated on its stack. -/
def bases (f : Frame) : List Nat :=
  (f.places.filterMap fun p => p.map (·.offset)) ++
    ((f.stack.map fun st => st.allocs.map (·.1)).getD [])

end Frame

/-! ## Which variables live in a frame -/

namespace LFunction

variable {Form : Type u}

/-- Variable `i` of the function is a parameter of a kernel. -/
def isKernelParam (f : LFunction Form) (i : Nat) : Bool :=
  f.kind == .entry && f.params.any fun
    | .var v => v.idx == i
    | .reg _ => false

/-- Variable `i` of the function lives in the call frame: a `.local` variable, or a
`.param` variable that is not a parameter of a kernel. -/
def inFrame (f : LFunction Form) (i : Nat) (v : LVar) : Bool :=
  v.space == .local || (v.space == .param && !f.isKernelParam i)

end LFunction

namespace Frame

variable {Form : Type u}

/-- The regions can hold frame variables of a call of `f`: there is at most one for each
variable that lives in the frame and none for the others; each is writable, has the size
the declaration gives (if it gives one), starts at a multiple of the variable's alignment
(5.4.5) and lies inside the local window. -/
def fits (f : LFunction Form) (w : Windows) (rs : List (Option Region)) : Bool :=
  rs.length == f.vars.length &&
  (f.vars.zipIdx.zip rs).all fun ((v, i), r) =>
    match r with
    | none   => true
    | some r =>
      f.inFrame i v && r.writable &&
      (match v.size? with
        | some n => r.size == n
        | none   => true) &&
      r.base % (v.decl.alignment.getD 1) == 0 &&
      (decide (r.base + r.size ≤ w.local.size) &&
        w.local.base % (v.decl.alignment.getD 1) == 0)

/-- Every variable that lives in the frame has a region. -/
def complete (f : LFunction Form) (rs : List (Option Region)) : Bool :=
  (f.vars.zipIdx.zip rs).all fun ((v, i), r) => r.isSome == f.inFrame i v

/-- The frame variables an instruction of `f` names in its operands, by index. -/
def named (f : LFunction Form) (s : LStmt Form) : List Nat :=
  (s.instr.operands.flatMap (·.atoms)).filterMap fun
    | .var v _ =>
      if v.scope == .function && (f.vars[v.idx]?.any (f.inFrame v.idx)) then some v.idx
      else none
    | _        => none

/-- Every frame variable an instruction of `f` names has a region. This is what a theorem
about a program assumes of the regions a call is given; on the device it holds because
the assembler keeps the variables the code uses. -/
def placesNamed (f : LFunction Form) (rs : List (Option Region)) : Bool :=
  (f.body.getD []).all fun s => (named f s).all fun i => (rs[i]?.bind id).isSome

/-- The frame of a call that has just begun. -/
def new (func : Nat) (rs : List (Option Region)) : Frame :=
  { func, places := rs.map fun r => r.map fun r => ⟨r.base, r.size⟩ }

end Frame

/-! ## Threads -/

/-- The reductions of `bar.red` (9.7.15.1): "population-count (`.popc`),
all-threads-True (`.and`), and any-thread-True (`.or`)". -/
inductive RedOp where
  | popc | and | or
deriving DecidableEq, Repr

/-- The result of a reduction over the predicates that were brought: "the result of
`.popc` is the number of threads with a True predicate, while `.and` and `.or` indicate if
all the threads had a True predicate or if any of the threads had a True predicate". -/
def RedOp.result : RedOp → List Bool → Nat
  | .popc, vs => (vs.filter id).length
  | .and, vs  => (vs.all id).toNat
  | .or, vs   => (vs.any id).toNat

/-- **What a thread brings to a barrier to be reduced** (`bar.red`): the reduction, its
predicate ("or its complement": the instruction has said which), and the register the
result goes to when the barrier completes, or the one component of it (`comp`), with the
others kept. -/
structure Brought where
  op    : RedOp
  value : Bool
  dst   : RegRef
  comp  : Option Nat := none
deriving DecidableEq, Repr

/-- **An arrival at a barrier of the CTA** (9.7.15.1): which of the sixteen barriers, the
thread count the instruction named (none: all threads of the CTA), whether the thread
waits there for the others (`.sync`) or goes on (`.arrive`), whether the instruction was
an aligned one, and where it stands, as a function and a position. A thread keeps it from
the instruction that signals its arrival until the barrier completes. -/
structure Arrival where
  barrier : Nat
  count   : Option Nat := none
  waits   : Bool := true
  aligned : Bool := true
  site    : Nat × Nat := (0, 0)
  /-- Its place among the arrivals at the barrier since the barrier last completed: later
  arrivals have larger numbers. It says which warps arrived first. -/
  stamp   : Nat := 0
  /-- What the thread brings to be reduced, if its instruction is `bar.red`. -/
  brings  : Option Brought := none
deriving DecidableEq, Repr

/-- **The asynchronous copies of a thread** (`cp.async`, 9.7.10.28.1.1). "A commit
operation creates a per-thread async-group containing all prior asynchronous operations
[...] initiated by the executing thread but none of the asynchronous operations following
the commit operation", and a wait is for "only N or fewer of the most recent
cp.async-groups" to be pending.

The copies of a thread are numbered in the order it initiates them. Kept here is which of
them are in no group yet, the groups that no wait has seen complete, and the copies of
the groups a wait has seen complete. The bytes are not kept: a copy is performed when it is initiated (`Instructions/CpAsync.lean` says why
that is enough), and what is in flight shows in the trace of a run
(`Core/Trace/Basic.lean`). -/
structure Copies where
  /-- How many copies the thread has initiated: the number of the next. -/
  next   : Nat := 0
  /-- The copies that are in no group yet: the number of each, its destination and the
  number of its bytes. -/
  fresh  : List (Nat × Nat × Nat) := []
  /-- The groups that no wait has seen complete, the oldest first: the numbers of the
  copies of each. -/
  groups : List (List Nat) := []
  /-- The copies of the groups that a wait has seen complete. An arrival of the system for
  the copies of the thread comes after these too (`cp.async.mbarrier.arrive`). -/
  past   : List Nat := []
deriving DecidableEq, Repr

namespace Copies

/-- The copies the thread has initiated: those in no group, those of the groups no wait
has seen complete, and those of the groups a wait has. -/
def all (c : Copies) : List Nat := c.fresh.map (·.1) ++ c.groups.flatten ++ c.past

/-- A copy to `n` bytes at `dst` is initiated. -/
def initiate (c : Copies) (dst n : Nat) : Copies :=
  { c with next := c.next + 1, fresh := (c.next, dst, n) :: c.fresh }

/-- An operation in flight that is in no group gets the next number: one whose completion
an `mbarrier` object tracks. -/
def issue (c : Copies) : Copies := { c with next := c.next + 1 }

/-- A copy to `n` bytes at `dst` would write a byte that a copy of the group being made
writes: "two or more `cp.async` operations within a `cp.async`-group copying data to the
same location results in undefined behavior" (9.7.10.28.3.2). -/
def clashes (c : Copies) (dst n : Nat) : Bool :=
  c.fresh.any fun x => decide (dst < x.2.1 + x.2.2) && decide (x.2.1 < dst + n)

/-- The copies that are in no group become a group, the most recent one. -/
def commit (c : Copies) : Copies :=
  { c with fresh := [], groups := c.groups ++ [c.fresh.map (·.1)] }

/-- The copies a wait for all but the `n` most recent groups sees complete. -/
def seen (c : Copies) (n : Nat) : List Nat := (c.groups.take (c.groups.length - n)).flatten

/-- After that wait: the `n` most recent groups, or fewer, are left, and the copies it saw
complete are remembered as such. -/
def await (c : Copies) (n : Nat) : Copies :=
  { c with groups := c.groups.drop (c.groups.length - n), past := c.past ++ c.seen n }

end Copies

/-- **A `barrier.cluster` instruction a thread has come to and not passed** (9.7.15.3):
whether it is the wait, whether the instruction is an aligned one, and where it stands,
as a function and a position. -/
structure ClusterStop where
  wait    : Bool
  aligned : Bool
  site    : Nat × Nat
deriving DecidableEq, Repr

/-- **What a thread has done at the barrier of its cluster** (`barrier.cluster`, 9.7.15.3).
A cluster has one barrier, which "completes and is automatically reinitialized" when
"all non-exited threads in the cluster have executed `barrier.cluster.arrive`". So the
state of the barrier is what the threads of the cluster have here: the barrier has
completed `k` times once every thread of the cluster that has not exited has arrived `k`
times, and that stays so. There is no other record of it. -/
structure ClusterBar where
  /-- How often the thread has arrived. -/
  arrived : Nat := 0
  /-- The arrival its latest wait is for, or was: how often it had arrived when it came
  to that wait. -/
  waited  : Nat := 0
  /-- The `barrier.cluster` instruction the thread is at, from when it comes to it until
  it goes on. -/
  stop    : Option ClusterStop := none
deriving DecidableEq, Repr

/-- The state one thread owns. -/
structure Thread where
  /-- The calls in progress, innermost first. A thread without one has exited. -/
  frames  : List Frame := []
  /-- Local memory (5.1.5): the frame variables of the calls in progress. -/
  «local» : Mem := {}
  /-- The carry flag of the condition code register, which `add.cc`, `addc`, `sub.cc`,
  `subc`, `mad.cc` and `madc` read and write (9.7.2). `none` when it has no value: until
  it is first written, and again after a call begins or returns, because "the condition
  code register is not preserved across calls". Reading it then has no meaning in the
  model, as for a register that was never written; the spec only withholds the value.
  With the bit it has the kind of instruction that wrote it, an addition or a
  subtraction (`FlagKind`): the other kind cannot read it. -/
  carry   : Option (FlagKind × Bool) := none
  /-- The aligned collective instructions the thread has passed without executing them,
  because its guard failed: the function and the position of each, the last first. The
  spec asks that "all threads in the warp evaluate the condition identically" (9.7.16.5.14);
  two threads at such an instruction are compared only if they have passed it equally
  often, which is what tells one time round a loop from the next (`Step.position?`).
  Nothing a program does reads it. -/
  passed  : List (Nat × Nat) := []
  /-- The barriers of the CTA the thread has arrived at and that have not completed since
  (`Arrival`). The state of a barrier is what the threads of the CTA have here: there is
  no other record of it. A thread that has exited keeps them (`halt`). -/
  arrivals : List Arrival := []
  /-- The asynchronous copies the thread has initiated, and their groups (`Copies`). -/
  copies : Copies := {}
  /-- What the thread has done at the barrier of its cluster (`ClusterBar`). A thread that
  has exited keeps it: it says whether the thread came to an instruction the others of
  its warp are at. -/
  cluster : ClusterBar := {}
deriving DecidableEq, Repr

namespace Thread

variable {Form : Type u}

/-- The call the thread is executing. -/
def top? (t : Thread) : Option Frame := t.frames.head?

/-- The thread has exited. -/
def done (t : Thread) : Bool := t.frames.isEmpty

/-- Change the frame of the call the thread is executing. -/
def modifyTop (t : Thread) (g : Frame → Frame) : Thread :=
  match t.frames with
  | [] => t
  | f :: rest => { t with frames := g f :: rest }

def readComp (t : Thread) (r : RegRef) (i : Nat) : Option (BitVec r.type.base.width) :=
  t.top?.bind (·.readComp r i)

def writeComp (t : Thread) (r : RegRef) (i : Nat) (v : BitVec r.type.base.width) : Thread :=
  t.modifyTop (·.writeComp r i v)

/-- The exact value a register component of the current call holds besides its bits, if
it holds one. -/
def exactAt (t : Thread) (r : RegRef) (i : Nat) : Option Exact :=
  t.top?.bind (·.exactAt r i)

/-- Let a register component of the current call hold an exact value. -/
def keepExact (t : Thread) (r : RegRef) (i : Nat) (c : Exact) : Thread :=
  t.modifyTop (·.keepExact r i c)

/-- A register of the current call, if every component was written. -/
def readReg (t : Thread) (r : RegRef) : Option (BitVec r.type.width) :=
  t.top?.bind (·.readReg r)

def writeReg (t : Thread) (r : RegRef) (v : BitVec r.type.width) : Thread :=
  t.modifyTop (·.writeReg r v)

/-- The offset in local memory of a frame variable of the current call. -/
def addr? (t : Thread) (idx : Nat) : Option Nat := t.top?.bind (·.addr? idx)

/-- The instruction the thread is at. -/
def stmt? (t : Thread) (m : LModule Form) : Option (LStmt Form) :=
  t.top?.bind fun f => (m.funcs[f.func]?.bind (·.body)).bind (·[f.pc]?)

/-- Begin a call of function `fn`, with `rs` as the regions of its frame variables. `none`
if the function has no body, the regions do not fit it, or one of them overlaps a region
that is allocated or starts where one starts. The callee begins without a carry (9.7.2). -/
def push (t : Thread) (m : LModule Form) (fn : Nat) (w : Windows) (rs : List (Option Region)) :
    Option Thread :=
  match m.funcs[fn]? with
  | none => none
  | some f =>
    let new := rs.filterMap id
    if f.body.isSome && Frame.fits f w rs &&
        new.all (fun r => t.local.regions.all (·.base != r.base)) then
      (t.local.allocAll new).map fun mem =>
        { t with frames := Frame.new fn rs :: t.frames, «local» := mem, carry := none }
    else none

/-- Free the regions that start at the given addresses. -/
def freeAll (m : Mem) (bases : List Nat) : Mem := bases.foldl Mem.free m

/-- End the current call: its frame goes, and its frame variables are freed. The caller has
no carry afterwards (9.7.2). -/
def pop (t : Thread) : Option Thread :=
  match t.frames with
  | [] => none
  | f :: rest =>
    some { t with frames := rest, «local» := freeAll t.local f.bases, carry := none }

/-- End the thread: every call goes, and all local memory with them. Its arrivals at
barriers stay: an arrival is what the thread signalled to the barrier, "marks warps'
arrival at barrier" (9.7.15.1), and it counts there until the barrier completes, whether
or not the thread is still there then (a thread that has gone on from `bar.arrive` can
return first). A thread that waits at a barrier does not exit. -/
def halt (t : Thread) : Thread :=
  { t with frames := [], «local» := {}, copies := {} }

end Thread

end PTX
