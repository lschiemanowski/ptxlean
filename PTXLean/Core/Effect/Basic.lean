module

public import PTXLean.Core.Prog
public import PTXLean.Core.Linked
public import PTXLean.Core.Memory

/-!
# Effects: definitions

What an instruction can ask of the machine. The meaning of an instruction is a program
over `Eff` (`Prog Eff`), and `Eff` is a **closed list**: an instruction definition is a
value built from these constructors, so it cannot do anything that is not listed here.
What each effect does to a machine is said by the kernel's handler (`Interp`), not here.

An operation is an effect only if it touches something the kernel owns: machine state, the
oracle, or the outcome of the execution. Arithmetic on bits and floats is ordinary Lean
code.

**Asking instead of computing.** An instruction does not compute what the kernel knows; it
asks. A special register is read with `sreg`, and the kernel computes it from the
position, looks it up in the launch record or asks the oracle, as the register requires.
The address of a variable is asked with `addrOf`, and the kernel answers or, for a
variable without storage, declares the behaviour undefined. So these rules are stated
once, and an instruction cannot get them wrong. Only plain constants come as a record
(`Ctx`).

**Failure.** `fail` ends the program: it has no answer (`Empty`), so there is no
continuation to run. There are two kinds (`Failure`). `undefined` is for behaviour the
spec gives no meaning, raised by the kernel (a register that was never written) or by an
instruction (a precondition the spec states). `unsupported` is for what the model has no
semantics for; it is never a claim about the spec. These are all an instruction can
raise. That a run has no oracle to go with is the kernel's to say (`Stop.noAnswer` in
`Interp`), and an instruction has no way to say it.

**Choice.** `choose c ok` asks the oracle for a value of the coded type `c` that satisfies
`ok`. The codes are few and their values are plain data (`Code.ofNat?`), so the oracle can
be written down and replayed from a run on a device.

`ok` is a proposition, so a handler cannot test it: it hands over whatever the oracle
says. That the answer satisfies `ok` is a condition on the oracle, and it is stated on the
record of a run: `Eff.admits e x` says that `x` is an answer the effect `e` permits, and
an oracle is admissible for a run if every answer in its record is admitted
(`Prog.Performed`, `Eff.Admitted`). The kernel's statements are about such runs only.

**The assembler's choice.** Some of what an instruction does is the assembler's to
decide, and the spec leaves it open (multiply-add fusion). The launch says which choices
the assembler may make at an instruction (`choices`); `choice` is the one made this time.
With one choice listed nothing is asked. With several the oracle is asked each time the
instruction runs, because an assembler does not always choose once for an instruction of
the text: where it unrolls a loop it chooses for each copy.

**What is taken of the device.** Where the spec leaves a result open, an instruction can
ask what the launch lists about the device (`accuracy`): a bound, under a name the
instruction set gives a meaning. With a bound listed the instruction holds the oracle's
answer to it; with none it holds the answer to nothing more than the spec says.

**Control** is the result of an instruction's program, not an effect: there is exactly one
control decision per instruction.

**Memory.** `load` and `store` take an address, a size and how the instruction accesses
(`Access`). The kernel finds the memory that holds the bytes, so an instruction cannot
resolve an address wrongly. A fault is undefined behaviour, with the fault as the reason.

Not here yet, each to come with the instructions that need it: barrier state, operations
in flight; and of the control results, `trap`.
-/

@[expose] public section

namespace PTX

/-! ## Failure -/

/-- Why a behaviour is undefined. -/
inductive UBReason where
  /-- A register, or a component of one, was read before it was written. -/
  | unwritten (r : RegRef)
  /-- A variable was named that has no storage. -/
  | noStorage (v : VarRef)
  /-- A memory access that has no meaning: the bytes are not allocated, or read-only and
  written, or the address is not a multiple of the access size (6.4.1). The fault names
  the offset in the memory of the state space the access was resolved to. -/
  | fault (space : StateSpace) (f : Fault)
  /-- The carry flag was read when it had no value: before an instruction wrote it, or
  after a call began or returned ("the condition code register is not preserved across
  calls", 9.7.2). The spec withholds the value there and does not call the read
  undefined; that the read has no meaning is a restriction of the model, as for a
  register that was never written. -/
  | noCarry
  /-- An instruction found a precondition violated that the spec states for it. -/
  | violated (what : String)
deriving DecidableEq, Repr

/-- Why a program cannot continue. -/
inductive Failure where
  /-- The spec gives the execution no meaning. -/
  | undefined (why : UBReason)
  /-- The model has no semantics for this. -/
  | unsupported (what : String)
deriving DecidableEq, Repr

/-! ## What the oracle can be asked -/

/-- The types of values the oracle supplies. -/
inductive Code where
  | bool
  /-- `w` bits -/
  | bits (w : Nat)
  /-- a number below `n` -/
  | below (n : Nat)
deriving DecidableEq, Repr

namespace Code

/-- The type of the values of a code. -/
def type : Code → Type
  | bool    => Bool
  | bits w  => BitVec w
  | below n => Fin n

/-- A value as a number, which is how an oracle is written down. -/
def toNat : (c : Code) → c.type → Nat
  | bool, b    => b.toNat
  | bits _, v  => v.toNat
  | below _, i => i.val

/-- The value of a code that a number stands for, if it stands for one. -/
def ofNat? : (c : Code) → Nat → Option c.type
  | bool, n    => if n == 0 then some false else if n == 1 then some true else none
  | bits w, n  => if n < 2 ^ w then some (BitVec.ofNat w n) else none
  | below m, n => if h : n < m then some ⟨n, h⟩ else none

end Code

/-! ## Context and control -/

/-- What an instruction may know without asking: constants that are the same for every
execution of the instruction in a launch. -/
structure Ctx where
  /-- The configuration in force where the instruction stands. -/
  config  : Config
  /-- The windows of the generic address space. -/
  windows : Windows
  /-- The address of each function of the module. -/
  funcs   : List Nat := []
  /-- The call tables that can be named where the instruction stands: the variables
  declared as arrays of function names, each with its functions (9.7.14.5). A program
  sees no other part of a declaration. -/
  tables  : List (VarRef × List Nat) := []
deriving DecidableEq, Repr

/-- The memory synchronizing effect an atomic operation names (`.sem`, 9.7.15.5). -/
inductive MemOrder where
  | relaxed | acquire | release | acqRel
deriving DecidableEq, Repr

/-- The threads that can observe the synchronizing effect of an operation (`.scope`). -/
inductive MemScope where
  | cta | cluster | gpu | sys
deriving DecidableEq, Repr

/-- What an atomic operation says of itself: its `.sem` and its `.scope`, with the defaults
of the spec, `.relaxed` and `.gpu`. -/
structure Atomic where
  order : MemOrder := .relaxed
  scope : MemScope := .gpu
deriving DecidableEq, Repr

/-- How an instruction accesses memory: what the kernel needs to find the bytes, and what
the instruction says of the access.

It says which state space the instruction names, which variable the access is to if it
must stay inside one, for a vector access how large an element is, and whether the access
is part of an atomic operation. To come with the instructions that need them: the
synchronization of a load or a store (`.volatile`, `.relaxed`, `.acquire`, `.release`,
`.mmio`) with its scope, and `.shared::cluster`. -/
structure Access where
  /-- The state space the address is in, as the instruction names it; `none` for a generic
  address (6.4.1.1). -/
  space : Option StateSpace := none
  /-- The variable the access is to, if the instruction says that its bytes belong to one
  variable. The kernel then makes an access that leaves the variable undefined behaviour,
  wherever it lands. An instruction says so for a `.param` variable it names: parameter
  memory is not an address space a program can walk through (7.1), so `[pa+4]` beyond the
  end of `pa` is no access to whatever lies next to it. -/
  var   : Option VarRef := none
  /-- For an access to a vector: the number of bytes of one element. "Memory operations
  with a vector data type are modeled as a set of equivalent memory operations with a
  scalar data type, executed in an unspecified order on the elements" (8.2.4). The
  kernel reads or writes all the bytes at once, so there is no order in the model; this
  says where the elements are, for whatever relates the memory operations of an
  execution to each other. `none` for an access to one scalar value. -/
  elem  : Option Nat := none
  /-- The access is one of the two of an atomic operation, the load of the old value or
  the store of the new one (`atom`, 9.7.15.5), with what the operation says of itself. The
  two are one operation on the location: no memory operation of another thread comes
  between them. In the model that is so because an instruction is one step. The kernel
  does not look at this field; it is in the record of a run, for whatever relates the
  memory operations of an execution to each other (8.4). -/
  atomic : Option Atomic := none
  /-- The access is made by an asynchronous copy the thread initiated, the one with this
  number (`cp.async`, `Eff.initiate`), and not by the thread at this point of its program:
  "the `cp` instruction will initiate the memory copy operation asynchronously and control
  will return to the executing thread before the copy operation is complete". The kernel
  does not look at this field; it is in the record of a run, where the operation counts as
  one of the copy (`Trace.Op.copy`). -/
  copy   : Option Nat := none
deriving DecidableEq, Repr

/-- What happens after an instruction: the result of its program. -/
inductive Control where
  /-- Go to the next instruction. -/
  | next
  /-- Go to the instruction at `pc` of the current function. -/
  | jump (pc : Nat)
  /-- Stay at this instruction, in phase `k`: it waits for something (8.5). -/
  | phase (k : Nat)
  /-- Call a function: the kernel makes the call from the call site, begins the frame of
  the callee and passes the arguments (`Step.call`). -/
  | call (c : Call)
  /-- Return from the current call. -/
  | ret
  /-- End the thread. -/
  | exit
deriving DecidableEq, Repr

/-! ## The effects -/

/-- The effects an instruction can perform. `Eff ι` are those whose answer has type
`ι`. -/
inductive Eff : Type → Type where
  /-- The constants of the context. -/
  | ctx : Eff Ctx
  /-- Read a register of the current call. Undefined if a component was never written. -/
  | readReg (r : RegRef) : Eff (BitVec r.type.width)
  /-- Write a register of the current call. -/
  | writeReg (r : RegRef) (v : BitVec r.type.width) : Eff Unit
  /-- Read one component of a register. Undefined if it was never written. The index is
  below the number of components, so a component the register does not have cannot be
  asked for. -/
  | readComp (r : RegRef) (i : Fin r.type.len) : Eff (BitVec r.type.base.width)
  /-- Write one component of a register. -/
  | writeComp (r : RegRef) (i : Fin r.type.len) (v : BitVec r.type.base.width) : Eff Unit
  /-- The exact value a register component holds besides its bits, if it holds one
  (`Exact`). -/
  | exactOf (r : RegRef) (i : Fin r.type.len) : Eff (Option Exact)
  /-- Let a register component hold an exact value besides its bits. Every write of the
  component drops it. -/
  | keepExact (r : RegRef) (i : Fin r.type.len) (c : Exact) : Eff Unit
  /-- The carry flag of the condition code register (9.7.2), read by an instruction of
  the kind `k`. Undefined if it has no value; without a meaning in the model if an
  instruction of the other kind wrote it (`FlagKind`). -/
  | carry (k : FlagKind) : Eff Bool
  /-- Set the carry flag, as an instruction of the kind `k`. -/
  | setCarry (k : FlagKind) (c : Bool) : Eff Unit
  /-- Signal the arrival of the thread at barrier `a` of its CTA, with the thread count
  `count` (none: all threads of the CTA), as an aligned instruction or not, to wait there
  or not (9.7.15.1). The kernel records it with the thread (`Thread.arrivals`); what a
  barrier is waiting for and when it completes is the kernel's (`Step.barrierOpen`). -/
  | arrive (a : Nat) (count : Option Nat) (aligned waits : Bool) : Eff Unit
  /-- The thread initiates an asynchronous copy to `n` bytes at `dst` of the shared memory
  of its CTA: the number of the copy among those of the thread (`Thread.copies`).
  Undefined if a copy of the thread that is in no group yet writes one of those bytes. -/
  | initiate (dst n : Nat) : Eff Nat
  /-- The copies of the thread that are in no group become a group
  (`cp.async.commit_group`). -/
  | commit : Eff Unit
  /-- The thread waits until at most the `n` most recent of its groups are pending
  (`cp.async.wait_group`): the numbers of the copies it has seen complete by that. -/
  | await (n : Nat) : Eff (List Nat)
  /-- What the assembler may choose for the instruction, where it has a choice: the numbers
  the launch lists for the position of the instruction, none where it lists nothing. They
  are the same for every execution of the instruction in a launch. -/
  | choices : Eff (List Nat)
  /-- The bound the launch lists under a name, if it lists one (`Launch.accuracy`): what is
  taken to be true of the device where the spec leaves a result open. It is the same for
  every execution in a launch. -/
  | accuracy (name : String) : Eff (Option Rat)
  /-- Read a special register (chapter 10). -/
  | sreg (r : SpecialReg) : Eff (BitVec r.type.width)
  /-- Where a variable is: the state space whose memory holds it and its offset there.
  Undefined if it has no storage. -/
  | addrOf (v : VarRef) : Eff (StateSpace × Nat)
  /-- Read `n` bytes of memory at an address, lowest address in the low bits. The kernel
  finds the memory that holds them: the thread's local memory, the shared memory of its
  CTA, global, constant or parameter memory. Undefined if the access faults. -/
  | load (acc : Access) (addr n : Nat) : Eff (BitVec (8 * n))
  /-- Write `n` bytes of memory at an address. Undefined if the access faults. -/
  | store (acc : Access) (addr n : Nat) (v : BitVec (8 * n)) : Eff Unit
  /-- Ask the oracle for a value of a coded type that satisfies `ok`. -/
  | choose (c : Code) (ok : c.type → Prop) : Eff c.type
  /-- Stop: the program cannot continue. -/
  | fail (f : Failure) : Eff Empty

/-- An answer the effect permits. Only the oracle is bound: its answer must satisfy what
was asked for. Every other effect is answered by the kernel, which is not in question
here. -/
def Eff.admits : {ι : Type} → Eff ι → ι → Prop
  | _, .choose _ ok, x => ok x
  | _, _, _            => True

/-- The answer recorded for an effect, if there is one, is one the effect permits. -/
def Eff.Admitted (p : Prog.Performed Eff) : Prop :=
  match p.answer with
  | some x => p.effect.admits x
  | none   => True

/-! ## Programs

What instruction meanings are written with: one program for each effect and for the two
kinds of failure. -/

namespace Sem

variable {α : Type}

def ctx : Prog Eff Ctx := .perform .ctx
def readReg (r : RegRef) : Prog Eff (BitVec r.type.width) := .perform (.readReg r)
def writeReg (r : RegRef) (v : BitVec r.type.width) : Prog Eff Unit := .perform (.writeReg r v)
def readComp (r : RegRef) (i : Fin r.type.len) : Prog Eff (BitVec r.type.base.width) :=
  .perform (.readComp r i)
def writeComp (r : RegRef) (i : Fin r.type.len) (v : BitVec r.type.base.width) : Prog Eff Unit :=
  .perform (.writeComp r i v)
def exactOf (r : RegRef) (i : Fin r.type.len) : Prog Eff (Option Exact) := .perform (.exactOf r i)
def keepExact (r : RegRef) (i : Fin r.type.len) (c : Exact) : Prog Eff Unit :=
  .perform (.keepExact r i c)
def carry (k : FlagKind) : Prog Eff Bool := .perform (.carry k)
def setCarry (k : FlagKind) (c : Bool) : Prog Eff Unit := .perform (.setCarry k c)
def arrive (a : Nat) (count : Option Nat) (aligned waits : Bool) : Prog Eff Unit :=
  .perform (.arrive a count aligned waits)
def initiate (dst n : Nat) : Prog Eff Nat := .perform (.initiate dst n)
def commit : Prog Eff Unit := .perform .commit
def await (n : Nat) : Prog Eff (List Nat) := .perform (.await n)
def choices : Prog Eff (List Nat) := .perform .choices
def accuracy (name : String) : Prog Eff (Option Rat) := .perform (.accuracy name)
def sreg (r : SpecialReg) : Prog Eff (BitVec r.type.width) := .perform (.sreg r)
def addrOf (v : VarRef) : Prog Eff (StateSpace × Nat) := .perform (.addrOf v)
def choose (c : Code) (ok : c.type → Prop := fun _ => True) : Prog Eff c.type :=
  .perform (.choose c ok)

/-- **What the assembler chose for the instruction**, this time. Where the launch lists
nothing it is 0, and where it lists one choice it is that one: the oracle is not asked,
and the choice is the same every time the instruction runs. Where the launch lists
several, the oracle says which of them, by its place in the list, each time the
instruction runs. -/
def choice : Prog Eff Nat :=
  choices.bind fun cs =>
    match cs with
    | []  => .pure 0
    | [k] => .pure k
    | _   =>
      (choose (.below cs.length)).bind fun i =>
        .pure (cs.getD ((Code.below cs.length).toNat i) 0)

/-- Read a value of type `t` from memory. The types that are loaded and stored have a
whole number of bytes. -/
def load (acc : Access) (t : DataType) (addr : Nat) : Prog Eff (BitVec t.width) :=
  (Prog.perform (.load acc addr (t.width / 8))).bind fun v => .pure (v.setWidth t.width)

/-- Write a value of type `t` to memory. -/
def store (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width) : Prog Eff Unit :=
  .perform (.store acc addr (t.width / 8) (v.setWidth _))

/-- The access `acc`, made to a vector with elements of type `t`. -/
def vecAccess (acc : Access) (t : DataType) : Access := { acc with elem := some (t.width / 8) }

/-- The `n` elements of type `t` in the bytes of a vector: element `i` is in the bytes
from `i` times the size of an element on, so the first element is at the lowest address
(checked on an RTX 5090, `scripts/probes/vectors.ptx`). -/
def elems (t : DataType) (n : Nat) (v : BitVec (8 * (n * (t.width / 8)))) :
    List (BitVec t.width) :=
  (List.range n).map fun i => (v >>> (i * (8 * (t.width / 8)))).setWidth t.width

/-- Read a vector of `n` values of type `t` from memory, in one access to all its bytes.
As for every access, the bytes lie in one region; a vector whose elements lie in two
regions next to each other is a fault, though each element could be read alone.
The address must be a multiple of the size of the whole vector: vector loads and stores
"require addresses aligned to a multiple of the access size" (5.4.2), and the device
faults on one that is only a multiple of the element size (`docs/design.md`, 12). -/
def loadVec (acc : Access) (t : DataType) (n : Nat) (addr : Nat) :
    Prog Eff (List (BitVec t.width)) :=
  (Prog.perform (.load (vecAccess acc t) addr (n * (t.width / 8)))).bind fun v =>
    .pure (elems t n v)

/-- The bytes of a vector of `n` values of type `t`: element `i` in the bytes from `i`
times the size of an element on, as `elems` reads them. Of each value the low bits that
fill an element are kept. -/
def pack (t : DataType) (n : Nat) (vs : List (BitVec t.width)) :
    BitVec (8 * (n * (t.width / 8))) :=
  (vs.take n).zipIdx.foldl
    (fun acc (v, i) => acc ||| ((v.setWidth _) <<< (i * (8 * (t.width / 8))))) 0

/-- Write a vector of `n` values of type `t` to memory, in one access to all its bytes. As
for `loadVec`: the address is a multiple of the size of the whole vector, and the bytes
lie in one region. -/
def storeVec (acc : Access) (t : DataType) (n : Nat) (addr : Nat) (vs : List (BitVec t.width)) :
    Prog Eff Unit :=
  .perform (.store (vecAccess acc t) addr (n * (t.width / 8)) (pack t n vs))

/-- Stop with a failure. The program has any result type, because it has no result. -/
def fail (f : Failure) : Prog Eff α := .step (.fail f) Empty.elim

/-- Stop: the spec gives this no meaning. -/
def undefined (why : UBReason) : Prog Eff α := fail (.undefined why)

/-- Stop: the model has no semantics for this. -/
def unsupported (what : String) : Prog Eff α := fail (.unsupported what)

end Sem

end PTX
