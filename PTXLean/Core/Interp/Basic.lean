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
and it must not read or write a register file under a type it does not have.

**The oracle** is a list of numbers, consumed in order. Each stands for a value of the
type that was asked for (`Code.ofNat?`), so an oracle can be written down and replayed
from a run on a device. If the list is used up, or the next number does not stand for a
value of that type, the run stops with `Stop.noAnswer`: under this oracle there is no
run. Only the kernel can say this. An instruction can fail with a `Failure`, which has no
such case, so no instruction can make a run disappear.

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
| `arrive` | the thread has arrived at a barrier of its CTA (`arrived`): the arrival is recorded with the thread; undefined or without a meaning where the arrival is not one the spec describes |
| `choices` | what the launch lists for the position of the instruction (`Launch.choices`), nothing if it lists nothing; `Sem.choice` takes the one that is listed, or asks the oracle which of several |
| `accuracy` | the bound the launch lists under the name (`Launch.accuracy`), nothing if it lists none |
| `sreg` | the value the launch and the position give (`Launch.sreg?`); for a register that changes while the launch runs, the next answer of the oracle; `unsupported` for a register the environment sets and the launch record does not list |
| `addrOf` | where the variable is for this thread (`Machine.addr?`); undefined if it has no storage |
| `load`, `store` | the bytes in the memory the address is in for this thread (`Interp.locate`, `Machine.mem?`): its own local memory, the shared memory of its CTA, global, constant or parameter memory; undefined if the access faults |
| `choose` | the next answer of the oracle |
| `fail` | the run stops with that failure |

**Memory events** are not kept apart: the record of a run lists every `load` and `store`
with its address and value, and `Interp.locate` says where the bytes are. A trace of a run
of several threads is read off the records of its steps.

Not here yet: the effects that are not built (`Effect/Basic.lean`); for memory, the
shared memory of the other CTAs of a cluster, and the rule that an access to the
reserved shared memory is undefined (10.29).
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
      (fn.vars.zipIdx.filterMap fun (v, i) => v.callTable?.map (⟨.function, i, v.space⟩, ·)) }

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

/-- The `n` bytes at `off` of the memory of `space` lie inside the variable the access
says it is to, if it names one: inside the region that starts where the variable is. Each
variable is a region of its own (`Memory/Basic.lean`). -/
def within (acc : Access) (id : ThreadId) (s : Exec) (space : StateSpace) (mem : Mem)
    (off n : Nat) : Bool :=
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
      (M.thread? ⟨id.cta, k⟩).bind fun th =>
        if th.done then none else (th.arrivals.find? (·.barrier == a)).map (k, ·)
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

/-- What an effect does when thread `id` performs it, under the declarations `d`. The thread is taken to be at that instruction (`Interp.exec`). -/
def handle (d : Decls) (id : ThreadId) : {ι : Type} → Eff ι → M ι
  | _, .ctx => fun s =>
    .ok ({ config := d.config, windows := s.machine.launch.layout.windows,
           funcs := s.machine.launch.layout.funcs, tables := d.tables }, s)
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
  | _, .initiate dst n => fun s =>
    (thread id s).bind fun t =>
      if t.copies.clashes dst n then
        undefined (.violated "two asynchronous copies of one group to the same location")
      else .ok (t.copies.next, setThread id { t with copies := t.copies.initiate dst n } s)
  | _, .commit => fun s =>
    (thread id s).bind fun t => .ok ((), setThread id { t with copies := t.copies.commit } s)
  | _, .await n => fun s =>
    (thread id s).bind fun t =>
      .ok (t.copies.seen n, setThread id { t with copies := t.copies.await n } s)
  | _, .choices => fun s =>
    (thread id s).bind fun t =>
      .ok (((t.top?.bind fun f => s.machine.launch.choices.lookup (f.func, f.pc)).getD []), s)
  | _, .accuracy name => fun s => .ok (s.machine.launch.accuracy.lookup name, s)
  | _, .sreg r => fun s =>
    (thread id s).bind fun _ =>
      match s.machine.launch.sreg? id r with
      | some v => .ok (v, s)
      | none   =>
        if r.source == .varying then askBits r.type.width s
        else unsupported "a special register the launch record does not list"
  | _, .addrOf v => fun s =>
    if d.hasVar v then
      (thread id s).bind fun _ =>
        match s.machine.addr? id v with
        | some a => .ok (a, s)
        | none   => undefined (.noStorage v)
    else unsupported "a variable that is not declared"
  | _, .load acc addr n => fun s =>
    (thread id s).bind fun _ =>
      match s.machine.mem? id (locate acc addr s).1 with
      | none     => unsupported "an access to a state space a thread has no memory of"
      | some mem =>
        if within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n then
          match mem.load (locate acc addr s).2 n with
          | .ok v    => .ok (v, s)
          | .error f => undefined (.fault (locate acc addr s).1 f)
        else undefined (.fault (locate acc addr s).1 (.unmapped (locate acc addr s).2 n))
  | _, .store acc addr n v => fun s =>
    (thread id s).bind fun _ =>
      match s.machine.mem? id (locate acc addr s).1 with
      | none     => unsupported "an access to a state space a thread has no memory of"
      | some mem =>
        if within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n then
          match mem.store (locate acc addr s).2 n v with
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
