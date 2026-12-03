module

import PTXLean.Core
import Tests.Core.Machine
import Tests.Core.Effect

/-!
# Checked examples for `PTXLean.Core.Interp` and `PTXLean.Core.InstrDef`

Programs run against a machine like that of `Tests/Core/Machine.lean`: 4 by 2 CTAs of 3
by 2 threads, in clusters of 2 by 2. The kernel here also declares registers and has
three instructions before its `ret`. The thread that executes is thread 4 of CTA 5 unless
said otherwise.

Programs are executed through `Interp.exec`, at the instruction the thread is at. The two
instruction bodies, a move and an addition, are those of `Tests/Core/Effect.lean`; they
are examples, not instruction definitions.
-/

namespace PTX.Tests.Interp

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables
open PTX.Tests.Effect (move add r0 r1 r2 wide vec half quad mustBe)
open PTX.Tests.Machine (me)

/-! ### A kernel with registers -/

/-- The module of the machine examples, with a kernel that declares the registers
`r0`, `r1`, `r2` (`.u32`), `wide` (`.u64`), `vec` (`.v2 .u32`), `half` (`.u16`) and `quad`
(`.b128`), and computes `r2 = 40 + %laneid`. -/
def items : List Item :=
  [.var (var .global u32 "g" (init := [val (.int 7)])),
   .var (var .shared u32 "s" [some 4]),
   .var { var .shared b8 "dyn" [none] with linkage := .extern },
   .func { kind := .entry, name := "k", params := [par u64 "pbuf", par u32 "n"],
           body := some [.decl (var .local u32 "t"), .decl (par u32 "arg"),
                         reg u32 "r0", reg u32 "r1", reg u32 "r2", reg u64 "wide",
                         vreg 2 "vec", reg u16 "half", reg b128 "quad",
                         ins "mov" ["u32"] [r "r0", n 40],
                         ins "mov" ["u32"] [r "r1", r "%laneid"],
                         ins "add" ["u32"] [r "r2", r "r0", r "r1"],
                         ret] },
   func "f" (body := some [ret])]

def linked : Option (LModule LInstr) := (check table toy (modOf items)).toOption

example : linked.isSome = true := by decide +kernel
-- The registers of the kernel are those the examples of `Tests/Core/Effect.lean` name.
example : linked.map (fun m => m.funcs.map (·.regs))
    = some [[r0.type, r1.type, r2.type, wide.type, vec.type, half.type, quad.type], []] := by
  decide +kernel

/-- The module and the machine at the start of the launch of the machine examples. -/
def world : Option (LModule LInstr × Machine) :=
  linked.bind fun m =>
    (Machine.init m (Machine.launch m) (Machine.start m (Machine.launch m))).map (m, ·)

example : world.isSome = true := by decide +kernel

/-- How a run ended. -/
inductive Res (β : Type) where
  | ok (b : β)
  | stopped (why : Stop)
deriving DecidableEq, Repr

def undefined {β : Type} (why : UBReason) : Res β := .stopped (.failed (.undefined why))
def unsupported {β : Type} (what : String) : Res β := .stopped (.failed (.unsupported what))

/-- Execute a program for a thread from the machine at the start, with an oracle, and look
at the result and the state afterwards with `g`; or why the run stopped. -/
def exec {α β : Type} (p : Prog Eff α) (g : α → Exec → β) (oracle : List Nat := [])
    (id : ThreadId := me) : Option (Res β) :=
  world.map fun (m, M) =>
    match PTX.Interp.exec m id p ⟨M, oracle⟩ with
    | .ok (a, s)  => .ok (g a s)
    | .error why  => .stopped why

/-- A register of a thread, as a number, if it was written. -/
def regOf (r : RegRef) (id : ThreadId := me) (s : Exec) : Option Nat :=
  ((s.machine.thread? id).bind (·.readReg r)).map (·.toNat)

/-! ### Registers -/

-- A constant into a register of the thread; no other thread has it.
example : exec (move u32 (.reg r0) (.imm (.s64 7))) (fun _ s => (regOf r0 me s, regOf r0 ⟨5, 3⟩ s))
    = some (.ok (some 7, none)) := by decide +kernel
-- Two moves and an addition.
def sum : Prog Eff Control := do
  let _ ← move u32 (.reg r0) (.imm (.s64 40))
  let _ ← move u32 (.reg r1) (.imm (.s64 2))
  add u32 (.reg r2) (.reg r0) (.reg r1)

example : exec sum (fun c s => (c, regOf r2 me s)) = some (.ok (.next, some 42)) := by
  decide +kernel
-- A register that was never written: undefined, with the register as the reason.
example : exec (add u32 (.reg r2) (.reg r0) (.reg r1)) (fun _ _ => ())
    = some (undefined (.unwritten r0)) := by decide +kernel
-- A component of a vector register is written alone; the register as a whole has no
-- value until every component is written.
def comps : Prog Eff Unit := do
  Sem.write u32 (.reg vec (some 1)) 9
  let y ← Sem.read u32 (.reg vec (some 1))
  Sem.write u32 (.reg r0) y

example : exec comps (fun _ s => (regOf r0 me s, regOf vec me s)) = some (.ok (some 9, none)) := by
  decide +kernel
example : exec (do comps; Sem.write u32 (.reg vec (some 0)) 3) (fun _ s => regOf vec me s)
    = some (.ok (some 0x00000009_00000003)) := by decide +kernel

/-! ### References are checked against the declarations

A program can build any reference. One that is not declared where the instruction stands,
or not with that type or state space, is not acted on. -/

-- A register number the function does not have.
example : exec (Sem.writeReg ⟨900, ⟨u64, 1⟩⟩ 0x1_0000_0007) (fun _ _ => ())
    = some (unsupported "a register that is not declared") := by decide +kernel
example : exec (Sem.readReg ⟨900, ⟨u32, 1⟩⟩) (fun _ _ => ())
    = some (unsupported "a register that is not declared") := by decide +kernel
-- A declared register under another type: `r0` is `.u32`, not `.u64` and not a vector.
example : exec (Sem.writeReg ⟨0, ⟨u64, 1⟩⟩ 0x1_0000_0007) (fun _ s => regOf r0 me s)
    = some (unsupported "a register that is not declared") := by decide +kernel
example : exec (Sem.writeComp ⟨0, ⟨u32, 2⟩⟩ 1 5) (fun _ _ => ())
    = some (unsupported "a register that is not declared") := by decide +kernel
-- A variable under a state space it is not declared in: `g` is `.global`.
example : exec (Sem.addrOf ⟨.module, 0, .global⟩) (fun a _ => a)
    = some (.ok (.global, 0x100000)) := by decide +kernel
example : exec (Sem.addrOf ⟨.module, 0, .const⟩) (fun a _ => a)
    = some (unsupported "a variable that is not declared") := by decide +kernel
-- A variable the module does not have.
example : exec (Sem.addrOf ⟨.module, 5, .global⟩) (fun a _ => a)
    = some (unsupported "a variable that is not declared") := by decide +kernel

/-! ### Special registers -/

/-- What an instruction of type `t` reads from a special register. -/
def sreg (t : DataType) (a : LAtom) (fit : Fit := .exact) (oracle : List Nat := [])
    (id : ThreadId := me) : Option (Res (Nat × List Nat)) :=
  exec (Sem.read t a fit) (fun v s => (v.toNat, s.oracle)) oracle id

-- From the position: thread 4 of a block of 3 by 2 is (1, 1, 0), CTA 5 of a grid of 4 by
-- 2 is (1, 1, 0).
example : sreg u32 (.sreg .tid (some 0)) = some (.ok (1, [])) := by decide +kernel
example : sreg u32 (.sreg .tid (some 1)) = some (.ok (1, [])) := by decide +kernel
example : sreg u32 (.sreg .ctaid (some 0)) (id := ⟨6, 0⟩) = some (.ok (2, [])) := by
  decide +kernel
example : sreg u32 (.sreg .laneid) = some (.ok (4, [])) := by decide +kernel
-- From the launch record: `%gridid` is 5, also for a `mov` of 32 bits.
example : sreg u64 (.sreg .gridid) = some (.ok (5, [])) := by decide +kernel
example : sreg u32 (.sreg .gridid) .legacy = some (.ok (5, [])) := by decide +kernel
-- `%envreg1` is listed for the launch as 3 and for CTA 5 as 4.
example : sreg b32 (.sreg (.envreg 1)) = some (.ok (4, [])) := by decide +kernel
example : sreg b32 (.sreg (.envreg 1)) (id := ⟨0, 0⟩) = some (.ok (3, [])) := by decide +kernel
-- A register the environment sets that the launch record does not list has no value in
-- the model. This is not undefined behaviour.
example : sreg u32 (.sreg .totalSmemSize)
    = some (unsupported "a special register the launch record does not list") := by
  decide +kernel
-- A register that changes while the launch runs is answered by the oracle, one answer
-- per read.
example : sreg u32 (.sreg .clock) (oracle := [1000, 1007]) = some (.ok (1000, [1007])) := by
  decide +kernel
example : exec (do let a ← Sem.read u32 (.sreg .clock); let b ← Sem.read u32 (.sreg .clock)
                   pure (a.toNat, b.toNat)) (fun v s => (v, s.oracle)) [1000, 1007, 3]
    = some (.ok ((1000, 1007), [3])) := by decide +kernel
example : sreg u32 (.sreg .warpid) (oracle := [2]) = some (.ok (2, [])) := by decide +kernel
-- An oracle that is used up, or whose answer is not a value of 32 bits: no run.
example : sreg u32 (.sreg .clock) = some (.stopped .noAnswer) := by decide +kernel
example : sreg u32 (.sreg .clock) (oracle := [2 ^ 32]) = some (.stopped .noAnswer) := by
  decide +kernel
-- The oracle is not asked for what the launch gives.
example : sreg u32 (.sreg .laneid) (oracle := [9]) = some (.ok (4, [9])) := by decide +kernel

/-! ### Addresses, the oracle, the context -/

-- The `.shared` array `s` is in the slice of the thread's CTA; the `.local` variable `t`
-- is in the frame.
example : exec (Sem.addrOf ⟨.module, 1, .shared⟩) (fun a _ => a)
    = some (.ok (.shared, 0x3000)) := by decide +kernel
example : exec (Sem.addrOf ⟨.module, 1, .shared⟩) (fun a _ => a) (id := ⟨0, 0⟩)
    = some (.ok (.shared, 0)) := by decide +kernel
example : exec (Sem.addrOf ⟨.function, 2, .local⟩) (fun a _ => a)
    = some (.ok (.local, 0x100)) := by decide +kernel

-- A choice is the next answer of the oracle, as a value of the type asked for.
example : exec (Sem.choose (.below 3)) (fun x s => (x.val, s.oracle)) [2, 9]
    = some (.ok (2, [9])) := by decide +kernel
example : exec (Sem.choose (.below 3)) (fun x _ => x.val) [3] = some (.stopped .noAnswer) := by
  decide +kernel
example : exec (Sem.choose .bool) (fun x _ => Code.bool.toNat x) [1] = some (.ok 1) := by
  decide +kernel
example : exec (Sem.choose .bool) (fun x _ => Code.bool.toNat x) = some (.stopped .noAnswer) := by
  decide +kernel

-- The context: the configuration in force at the instruction, and the windows of the
-- launch.
example : exec Sem.ctx (fun c _ => (c.config.version, c.config.arch, c.windows.slice))
    = some (.ok (⟨9, 2⟩, ⟨120, .base⟩, 0x1000)) := by decide +kernel
-- A failure an instruction raises ends the run with that failure. It is a `Failure`, and
-- a `Failure` cannot say that the oracle has no answer (`Interp.run_fail_ne_noAnswer`).
example : exec (do Sem.write u32 (.reg r0) 1; Sem.undefined (.violated "a shift of 99") : Prog Eff Unit)
    (fun _ _ => ()) = some (undefined (.violated "a shift of 99")) := by decide +kernel

/-! ### Memory

The kernel finds the memory an address is in for the thread: thread 4 of CTA 5, whose
shared memory is the slice from `0x3000` of the shared window. `g` is at `0x100000` of
global memory and holds 7; the kernel parameter `n` is at 8 of parameter memory and holds
6; the `.local` variable `t` is at `0x100` of the thread's local memory. -/

def glob : Access := { space := some .global }
def shar : Access := { space := some .shared }
def generic : Access := { space := none }

/-- What a program gives, as a number. -/
def value (p : Prog Eff (BitVec 32)) (id : ThreadId := me) : Option (Res Nat) :=
  exec p (fun v _ => v.toNat) [] id

example : value (Sem.load glob u32 0x100000) = some (.ok 7) := by decide +kernel
-- A generic address outside every window is a global address.
example : value (Sem.load generic u32 0x100000) = some (.ok 7) := by decide +kernel
-- Parameter memory, by its state space and through the window of the generic addresses
-- (which begins at `0x40000`).
example : value (Sem.load { space := some .param } u32 8) = some (.ok 6) := by decide +kernel
example : value (Sem.load generic u32 0x40008) = some (.ok 6) := by decide +kernel
-- A store, read back; narrower types see the low bytes first.
example : value (do Sem.store shar u32 0x3004 0xABCD1234; Sem.load shar u32 0x3004)
    = some (.ok 0xABCD1234) := by decide +kernel
example : exec (do Sem.store shar u32 0x3004 0xABCD1234; Sem.load shar u16 0x3004)
    (fun v _ => v.toNat) = some (.ok 0x1234) := by decide +kernel
-- The same bytes through a generic address: the shared window begins at `0x30000`.
example : value (do Sem.store shar u32 0x3004 0xABCD1234; Sem.load generic u32 0x33004)
    = some (.ok 0xABCD1234) := by decide +kernel
-- Shared memory is the CTA's: a store by this thread is seen by a thread of its CTA and
-- by no other CTA. Local memory is the thread's own.
example : exec (Sem.store shar u32 0x3004 9) (fun _ s =>
      ((s.machine.mem? ⟨5, 0⟩ .shared).bind fun m => (m.load 0x3004 4).toOption.map (·.toNat),
       (s.machine.mem? ⟨1, 0⟩ .shared).bind fun m => (m.load 0x1004 4).toOption.map (·.toNat)))
    = some (.ok (some 9, some 0)) := by decide +kernel
example : exec (Sem.store { space := some .local } u32 0x100 9) (fun _ s =>
      ((s.machine.mem? me .local).bind fun m => (m.load 0x100 4).toOption.map (·.toNat),
       (s.machine.mem? ⟨5, 3⟩ .local).bind fun m => (m.load 0x100 4).toOption.map (·.toNat)))
    = some (.ok (some 9, some 0)) := by decide +kernel

-- An address in a named state space other than global memory is cut to the address width
-- of a state space, 32 bits here: adding `2^32` or `2^63` reads the same word, as on the
-- GPU (scripts/probes/space-width.ptx). A global address is not cut.
example : value (do Sem.store shar u32 0x3004 0xABCD1234; Sem.load shar u32 (0x3004 + 2 ^ 32))
    = some (.ok 0xABCD1234) := by decide +kernel
example : value (do Sem.store shar u32 0x3004 0xABCD1234; Sem.load shar u32 (0x3004 + 2 ^ 63))
    = some (.ok 0xABCD1234) := by decide +kernel
example : value (Sem.load glob u32 (0x100000 + 2 ^ 32))
    = some (undefined (.fault .global (.unmapped (0x100000 + 2 ^ 32) 4))) := by decide +kernel

-- An access that faults is undefined behaviour, with the fault as the reason: an address
-- that is not a multiple of the size, bytes that are not allocated, a store to read-only
-- memory, and the shared memory of another CTA.
example : value (Sem.load glob u32 0x100001)
    = some (undefined (.fault .global (.misaligned 0x100001 4))) := by decide +kernel
example : value (Sem.load glob u32 0x500000)
    = some (undefined (.fault .global (.unmapped 0x500000 4))) := by decide +kernel
example : exec (Sem.store { space := some .param } u32 8 1) (fun _ _ => ())
    = some (undefined (.fault .param (.readOnly 8 4))) := by decide +kernel
example : value (Sem.load shar u32 0x2004)
    = some (undefined (.fault .shared (.unmapped 0x2004 4))) := by decide +kernel
-- A state space a thread has no memory of.
example : value (Sem.load { space := some .reg } u32 0)
    = some (unsupported "an access to a state space a thread has no memory of") := by
  decide +kernel
/-! ### Bytes without a value

`Sem.forget`: the bytes lose their value, in global memory or in the shared memory of the
CTA of the thread. A load of them asks the oracle, each time, until they are written. -/

/-- What a program gives with these answers of the oracle, as a number. -/
def asked (p : Prog Eff (BitVec 32)) (oracle : List Nat) : Option (Res Nat) :=
  exec p (fun v _ => v.toNat) oracle

-- Two loads of the word after it has lost its value: what the oracle says, each time.
example : asked (do
      Sem.store shar u32 0x3004 0xABCD1234
      Sem.forget shar 0x3004 4
      let a ← Sem.load shar u32 0x3004
      let b ← Sem.load shar u32 0x3004
      pure (a + b)) [5, 9] = some (.ok 14) := by decide +kernel
-- Only the bytes that were named: the word before it is as it was.
example : asked (do
      Sem.store shar u32 0x3000 0x11223344
      Sem.forget shar 0x3004 4
      Sem.load shar u32 0x3000) [] = some (.ok 0x11223344) := by decide +kernel
-- A store gives the bytes a value again, and no answer is asked for.
example : asked (do
      Sem.forget shar 0x3004 4
      Sem.store shar u32 0x3004 77
      Sem.load shar u32 0x3004) [] = some (.ok 77) := by decide +kernel
-- Without an answer there is no run.
example : asked (do Sem.forget shar 0x3004 4; Sem.load shar u32 0x3004) []
    = some (.stopped .noAnswer) := by decide +kernel
-- The same in global memory, and through a generic address.
example : asked (do Sem.forget glob 0x100000 4; Sem.load glob u32 0x100000) [3]
    = some (.ok 3) := by decide +kernel
example : asked (do Sem.forget generic 0x33004 4; Sem.load shar u32 0x3004) [3]
    = some (.ok 3) := by decide +kernel
-- Bytes that are in no region, as for a store.
example : exec (Sem.forget shar 0x2004 4) (fun _ _ => ())
    = some (undefined (.fault .shared (.unmapped 0x2004 4))) := by decide +kernel
-- Not in local memory, whose regions come and go with the calls of the thread, and not
-- in parameter memory.
example : (exec (Sem.forget { space := some .local } 0x100 4) (fun _ _ => ()),
    exec (Sem.forget { space := some .param } 8 4) (fun _ _ => ()))
    = (some (unsupported
        "bytes without a value in a memory other than global and shared memory"),
       some (unsupported
        "bytes without a value in a memory other than global and shared memory")) := by
  decide +kernel
-- No bytes: nothing happens, also where the address is in no region.
example : exec (Sem.forget shar 0x2004 0) (fun _ s => s.oracle) [1, 2]
    = some (.ok [1, 2]) := by decide +kernel
-- An `mbarrier` object can be initialized where the bytes have no value: what they hold
-- is of no matter to it (found in a review: the initialization looked at the bytes with
-- a load). After the invalidation the bytes hold what the oracle said then, and a load
-- asks nothing.
example : asked (do
      Sem.forget shar 0x3000 8
      Sem.mbar (some .shared) 0x3000 (.init 1)
      Sem.mbar (some .shared) 0x3000 .inval
      Sem.load shar u32 0x3000) [0x1122334455667788]
    = some (.ok 0x55667788) := by decide +kernel
-- `Sem.discard` is for global memory only: elsewhere it is undefined.
example : exec (Sem.discard shar 0x3004 4) (fun _ _ => ())
    = some (undefined (.violated "discard of an address that is not in global memory")) := by
  decide +kernel

/-! ### Threads -/

-- A thread that does not exist executes nothing, whatever the program: not a register
-- access, not a program without effects, and it uses up no answer of the oracle.
example : exec (move u32 (.reg r0) (.imm (.s64 7))) (fun _ _ => ()) (id := ⟨8, 0⟩)
    = some (unsupported "a thread that is not at an instruction") := by decide +kernel
example : exec (pure .exit : Prog Eff Control) (fun c _ => c) (id := ⟨8, 0⟩)
    = some (unsupported "a thread that is not at an instruction") := by decide +kernel
example : exec (Sem.choose .bool) (fun _ s => s.oracle) [1] (id := ⟨5, 6⟩)
    = some (unsupported "a thread that is not at an instruction") := by decide +kernel
-- A run changes the thread that executes and nothing else of the machine
-- (`Interp.run_launch`, `Interp.run_thread_of_ne`).
example : exec sum (fun _ s => (s.machine.launch, s.machine.global, s.machine.thread? ⟨5, 3⟩,
      s.machine.shared? 5))
    = world.map (fun (_, M) => .ok (M.launch, M.global, M.thread? ⟨5, 3⟩, M.shared? 5)) := by
  decide +kernel

/-! ### The record -/

/-- The declarations at the instruction the thread is at. -/
def decls : Option Decls := world.bind fun (m, M) => Interp.decls? m M me

example : decls.map (fun d => (d.regs.length, d.vars, d.globals))
    = some (7, [.param, .param, .local, .param], [.global, .shared, .shared]) := by
  decide +kernel

/-- The record of a run from the machine at the start, described as in
`Tests/Core/Effect.lean`. -/
def recorded {α : Type} (p : Prog Eff α) (oracle : List Nat := []) :
    Option (List (String × Nat × Nat)) :=
  world.bind fun (m, M) => (Interp.decls? m M me).map fun d =>
    (Interp.record d me p ⟨M, oracle⟩).map Effect.describe

example : recorded sum = some [("write", 0, 40), ("write", 1, 2), ("read", 0, 40),
    ("read", 1, 2), ("write", 2, 42)] := by decide +kernel
-- The effect that fails is the last, without an answer.
example : recorded (add u32 (.reg r2) (.reg r0) (.reg r1)) = some [("read", 0, 0)] := by
  decide +kernel

-- The record lists the memory accesses, with their addresses and the values stored.
example : recorded (do Sem.store shar u32 0x3004 9; let _ ← Sem.load shar u32 0x3004; pure ())
    = some [("store", 0x3004, 9), ("load", 0x3004, 0)] := by decide +kernel

/-! ### Behaviours

The handler hands over what the oracle says. Whether that was permitted, and whether there
was an answer at all, is part of what counts as a behaviour of the program. -/

section
variable (d : Decls) (M : Machine)

theorem ask_bool_one : Interp.ask .bool ⟨M, [1]⟩ = .ok (true, ⟨M, []⟩) := rfl
theorem ask_bool_zero : Interp.ask .bool ⟨M, [0]⟩ = .ok (false, ⟨M, []⟩) := rfl

-- With the answer 1 the oracle respected a request for `true`, and the program behaves:
-- it gives `true` and the oracle is used up.
example : Interp.Behaves d me (Sem.choose .bool (mustBe true)) ⟨M, [1]⟩ (.ok (true, ⟨M, []⟩)) := by
  refine ⟨?_, ?_⟩
  · rw [Interp.admitted_choose]
    intro x s' h
    rw [ask_bool_one] at h
    cases h
    rfl
  · rw [Interp.run_choose]; rfl
-- With the answer 0 it did not: the run is there, but it is no behaviour.
example (out : Except Failure (Code.bool.type × Exec)) :
    ¬ Interp.Behaves d me (Sem.choose .bool (mustBe true)) ⟨M, [0]⟩ out := by
  rintro ⟨h, _⟩
  rw [Interp.admitted_choose] at h
  have := h false ⟨M, []⟩ (ask_bool_zero M)
  simp [mustBe] at this
-- With no answer left, nothing was asked that the oracle could get wrong, even for a
-- request nothing satisfies. The run is admitted, and still no behaviour.
example : Interp.Admitted d me (Sem.choose .bool (fun _ => False)) ⟨M, []⟩ := by
  rw [Interp.admitted_choose]
  intro x s' h
  cases h
example (out : Except Failure (Code.bool.type × Exec)) :
    ¬ Interp.Behaves d me (Sem.choose .bool (fun _ => False)) ⟨M, []⟩ out :=
  Interp.not_behaves_of_noAnswer _ (by rw [Interp.run_choose]; rfl) out
-- A program that asks nothing of the oracle is admitted, whatever the state.
example (s : Exec) : Interp.Admitted d me ((Sem.readReg r0).bind fun v => Sem.writeReg r1 v) s := by
  rw [Interp.admitted_bind]
  exact ⟨Interp.admitted_readReg _ _, fun _ _ _ => Interp.admitted_writeReg _ _ _⟩
-- A failure is a behaviour: an instruction that fails does so in the open.
example (s : Exec) : Interp.Behaves d me (Sem.undefined (.violated "x") : Prog Eff Unit) s
    (.error (.undefined (.violated "x"))) :=
  ⟨Interp.admitted_fail _ _, Interp.run_fail _ _⟩
end

/-! ### An instruction set, and the instructions of the kernel

The dynamic half of an instruction set gives each decoded form its program. A toy for the
decoder of the linking examples, which decodes an instruction to itself: `mov` and `add`
of type `.u32`, with the operands as linking resolved them. -/

def sem : Semantics LInstr where
  exec i :=
    match i.opcode, i.operands with
    | "mov", [.atom dst, .atom src]     => move u32 dst src
    | "add", [.atom dst, .atom a, .atom b] => add u32 dst a b
    | "ret", []                         => pure .ret
    | _, _                              => Sem.unsupported "not in the toy instruction set"

def toySet : InstrSet LInstr := ⟨toy, sem⟩

/-- The programs of the instructions of the kernel, in order. -/
def kernelProgs : Option (List (Prog Eff Control)) :=
  linked.bind fun m => (m.funcs[0]?.bind (·.body)).map fun body =>
    body.map fun st => toySet.semantics.exec st.form

/-- Run programs one after the other, as long as control goes to the next. -/
def runAll : List (Prog Eff Control) → Prog Eff Control
  | []      => pure .next
  | p :: ps => do
    match ← p with
    | .next => runAll ps
    | c     => pure c

-- The kernel as linked: `r2 = 40 + %laneid`, then `ret`. The operands are the references
-- linking made, to the registers the kernel declares.
example : (kernelProgs.bind fun ps => exec (runAll ps) (fun c s => (c, regOf r2 me s)))
    = some (.ok (.ret, some 44)) := by decide +kernel
example : (kernelProgs.bind fun ps => exec (runAll ps) (fun c s => (c, regOf r2 ⟨2, 0⟩ s))
      (id := ⟨2, 0⟩)) = some (.ok (.ret, some 40)) := by decide +kernel

/-! ### What the launch lists about the device

`Sem.accuracy` gives the bound the launch lists under a name (`Launch.accuracy`), and
nothing if it lists none. It asks nothing of the oracle. -/

/-- What a program finds under `name` on the machine at the start, with these bounds
listed in its launch, and the oracle afterwards. -/
def listed (bounds : List (String × Rat)) (name : String) (oracle : List Nat := []) :
    Option (Res (Option Rat × List Nat)) :=
  world.map fun (m, M) =>
    match PTX.Interp.exec m me (Sem.accuracy name)
        ⟨{ M with launch := { M.launch with accuracy := bounds } }, oracle⟩ with
    | .ok (a, s)  => .ok (a, s.oracle)
    | .error why  => .stopped why

example : listed [] "mma" = some (.ok (none, [])) := by decide +kernel
example : listed [("mma", 1 / 8), ("other", 2)] "mma" [7] = some (.ok (some (1 / 8), [7])) := by
  decide +kernel
example : listed [("other", 2)] "mma" = some (.ok (none, [])) := by decide +kernel

end PTX.Tests.Interp
