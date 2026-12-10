module

public import PTXLean.Core
public import PTXLean.Instructions
public import Tests.Instructions.Common

/-!
# The laws of the instructions, applied

The laws about instructions (`Mov.behaves_exec`, `Add.behaves_exec`, `Fma.behaves_exec`,
`Fma.behaves_exec_nan`, and those of `setp`, `bra`, `ret`, `ld`, `st` and `call`) and the
lift to a step (`Step.behaves_next`, `Step.behaves_call`, `Step.behaves_ret`,
`PTXLean/Core/Logic`) are stated for any state. Here they are
applied to a linked kernel on a machine, to see that they can be: that their hypotheses
are facts one can establish about a concrete state, and that the state they give is the
one the step function computes.

Each step is a theorem of the form "the step behaves with `out` exactly if `out` is this
state". Nothing in the two proofs evaluates the step; what is evaluated are the
hypotheses (the thread is at this statement, the register is declared, the register
holds 5). They are stated for the state before the step and carried to where the program
runs (`Interp.Reads.enter`, `Interp.Writes.enter`).
-/

@[expose] public section

namespace PTX.Tests.Instructions.Laws

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

/-- The kernel:

```
.reg .u32 %a;  .reg .u32 %b;
0  mov.u32 %a, 5
1  add.u32 %b, %a, %a
2  ret
``` -/
def body : List Stmt :=
  [reg u32 "%a", reg u32 "%b",
   ins "mov" ["u32"] [r "%a", n 5],
   ins "add" ["u32"] [r "%b", r "%a", r "%a"], ret]

/-- The kernel, linked and decoded. -/
def linked : Option (LModule IForm) :=
  (link PTX.Instructions.decoder (modOf [kernel body])).toOption

def m : LModule IForm := linked.get (by decide +kernel)

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

/-- One thread, at the first instruction, with no register written. -/
def M0 : Machine :=
  (Machine.init m launch { shared := [[]], frames := [[[]]] }).get (by decide +kernel)

def s0 : Exec := ⟨M0, []⟩
def id0 : ThreadId := ⟨0, 0⟩
def rA : RegRef := ⟨0, ⟨u32, 1⟩⟩
def rB : RegRef := ⟨1, ⟨u32, 1⟩⟩

def st0 : LStmt IForm := (Step.stmt? m s0.machine id0).get (by decide +kernel)
def d0 : Decls := (Interp.decls? m s0.machine id0).get (by decide +kernel)
def th0 : Thread := (s0.machine.thread? id0).get (by decide +kernel)
def f0 : PTX.Instructions.Mov.Form := ⟨u32, .reg rA none, .imm (.s64 5)⟩

/-- The state after the `mov`, as the law gives it. -/
def s1 : Exec :=
  Interp.setThread id0 ((th0.writeReg rA (u32.widen _ (5 : BitVec u32.width))).modifyTop (·.advance))
    (Interp.setDest id0 u32 (.reg rA none) (5 : BitVec u32.width) (Step.enter id0 s0))

/-- **The step at `mov.u32 %a, 5`**, from the law of `mov`: it has one outcome, `s1`. Every
hypothesis of the law is a fact about this state that is decided by evaluation. -/
theorem step0 (out : Except Failure Exec) :
    Step.Behaves semantics m id0 s0 out ↔ out = .ok s1 := by
  have hat : Step.At m id0 s0 st0 d0 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  -- What is known of the operands, in the state before the step.
  have hth : Interp.thread id0 s0 = .ok th0 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hr : Interp.Reads d0 id0 f0.t f0.src s0 (5 : BitVec u32.width) .legacy :=
    Interp.reads_imm (by decide +kernel)
  have hw : Interp.Writes d0 id0 f0.t f0.dst s0 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : st0.form = .mov f0 := by decide +kernel
  have hp : Interp.Behaves d0 id0 (Step.program semantics st0) (Step.enter id0 s0)
      (.ok (.next, Interp.setDest id0 u32 (.reg rA none) (5 : BitVec u32.width)
        (Step.enter id0 s0))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Mov.behaves_exec f0 hr.enter
      (Interp.Holds.enter (Interp.holds_imm _ _)) hw.enter
  exact Step.behaves_next hat hp
    (Interp.thread_setDest_reg _ (by rw [Step.thread_enter]; exact hth)) out

-- In that state `%a` holds 5 and the thread is at the `add`.
example : (s1.machine.thread? id0).bind (·.readReg rA) = some 5 := by decide +kernel
example : ((s1.machine.thread? id0).bind (·.top?)).map (·.pc) = some 1 := by decide +kernel
-- The law and the evaluator agree: the step function gives the same state.
example : (Step.thread semantics m id0 s0).toOption = some s1 := by decide +kernel

/-! The `add` from there. -/

def st1 : LStmt IForm := (Step.stmt? m s1.machine id0).get (by decide +kernel)
def d1 : Decls := (Interp.decls? m s1.machine id0).get (by decide +kernel)
def th1 : Thread := (s1.machine.thread? id0).get (by decide +kernel)
def f1 : PTX.Instructions.Add.Form := ⟨u32, false, .reg rB none, .reg rA none, .reg rA none⟩

/-- The state after the `add`, as the law gives it. -/
def s2 : Exec :=
  Interp.setThread id0
    ((th1.writeReg rB (u32.widen _ (10 : BitVec u32.width))).modifyTop (·.advance))
    (Interp.setDest id0 u32 (.reg rB none) (10 : BitVec u32.width) (Step.enter id0 s1))

/-- **The step at `add.u32 %b, %a, %a`**, from the law of `add`: both sources read as 5,
and the one outcome is `s2`. -/
theorem step1 (out : Except Failure Exec) :
    Step.Behaves semantics m id0 s1 out ↔ out = .ok s2 := by
  have hat : Step.At m id0 s1 st1 d1 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 s1 = .ok th1 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have ha : Interp.Reads d1 id0 f1.t f1.a s1 (5 : BitVec u32.width) :=
    Interp.reads_reg (r := rA) (t := u32) (v := (5 : BitVec rA.type.width)) (by decide)
      (by decide) (by decide +kernel) hth (by decide +kernel)
  have hw : Interp.Writes d1 id0 f1.t f1.dst s1 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : st1.form = .add f1 := by decide +kernel
  have hsum : PTX.Instructions.Add.value f1 (5 : BitVec u32.width) (5 : BitVec u32.width) =
      (10 : BitVec u32.width) := rfl
  have hp : Interp.Behaves d1 id0 (Step.program semantics st1) (Step.enter id0 s1)
      (.ok (.next, Interp.setDest id0 f1.t f1.dst
        (PTX.Instructions.Add.value f1 (5 : BitVec u32.width) (5 : BitVec u32.width))
        (Step.enter id0 s1))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Add.behaves_exec f1 ha.enter ha.enter hw.enter
  rw [hsum] at hp
  exact Step.behaves_next hat hp
    (Interp.thread_setDest_reg _ (by rw [Step.thread_enter]; exact hth)) out

example : (s2.machine.thread? id0).bind (·.readReg rB) = some 10 := by decide +kernel
example : (s2.machine.thread? id0).bind (·.readReg rA) = some 5 := by decide +kernel

/-! A component of a special register, as `mov.u32 %a, %tid.x` reads it: this thread is
the first of its CTA, so `%tid.x` reads as 0. -/

example : Interp.Reads d0 id0 u32 (.sreg .tid (some 0)) s0
    (u32.narrow (SpecialReg.tid.type.component (0 : BitVec SpecialReg.tid.type.width) 0))
    .legacy :=
  Interp.reads_sreg_comp (th := th0) (by decide) (by decide)
    (Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)) (by decide +kernel)

/-! ## `fma`: a number, and a NaN the oracle chooses -/

/-- The kernel:

```
.reg .f32 %a, %b, %z, %d, %e;
0  mov.f32 %a, 1.0
1  mov.f32 %b, +inf
2  mov.f32 %z, 0.0
3  fma.rn.f32 %d, %a, %a, %a   // 1 * 1 + 1
4  fma.rn.f32 %e, %b, %z, %a   // infinity times zero: a NaN
5  ret
``` -/
def fbody : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%z", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x3f800000)],
   ins "mov" ["f32"] [r "%b", .const (.f32Bits 0x7f800000)],
   ins "mov" ["f32"] [r "%z", .const (.f32Bits 0)],
   ins "fma" ["rn", "f32"] [r "%d", r "%a", r "%a", r "%a"],
   ins "fma" ["rn", "f32"] [r "%e", r "%b", r "%z", r "%a"], ret]

def fm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel fbody])).toOption).get (by decide +kernel)

def fM0 : Machine :=
  (Machine.init fm launch { shared := [[]], frames := [[[]]] }).get (by decide +kernel)

/-- `k` steps of the thread, by the step function. -/
def fsteps : Nat → Exec → Option Exec
  | 0, s     => some s
  | k + 1, s => (Step.thread semantics fm id0 s).toOption.bind (fsteps k)

/-- The state after the three `mov`s, with two answers of the oracle left. -/
def t3 : Exec := (fsteps 3 ⟨fM0, [0x7fffffff, 7]⟩).get (by decide +kernel)

def rFa : RegRef := ⟨0, ⟨f32, 1⟩⟩
def rFb : RegRef := ⟨1, ⟨f32, 1⟩⟩
def rFz : RegRef := ⟨2, ⟨f32, 1⟩⟩
def rFd : RegRef := ⟨3, ⟨f32, 1⟩⟩
def rFe : RegRef := ⟨4, ⟨f32, 1⟩⟩

def fst3 : LStmt IForm := (Step.stmt? fm t3.machine id0).get (by decide +kernel)
def fd3 : Decls := (Interp.decls? fm t3.machine id0).get (by decide +kernel)
def fth3 : Thread := (t3.machine.thread? id0).get (by decide +kernel)
def ff3 : PTX.Instructions.Fma.Form :=
  { rnd := .rn, ftz := false, sat := false, t := f32, dst := .reg rFd none,
    a := .reg rFa none, b := .reg rFa none, c := .reg rFa none }

/-- The bits of 1.0 and 2.0 in single precision. -/
def one : BitVec f32.width := 0x3f800000
def two : BitVec f32.width := BitVec.ofNat _ 0x40000000

/-- The state after the first `fma`, as the law gives it: `%d` holds 2.0. -/
def t4 : Exec :=
  Interp.setThread id0 ((fth3.writeReg rFd (f32.widen _ two)).modifyTop (·.advance))
    (Interp.setDest id0 f32 (.reg rFd none) two (Step.enter id0 t3))

/-- **The step at `fma.rn.f32 %d, %a, %a, %a`**, from the law of `fma` for a result that
is not a NaN: one outcome, with the encoding of the value in `%d`. The oracle is not
asked. -/
theorem fstep3 (out : Except Failure Exec) :
    Step.Behaves semantics fm id0 t3 out ↔ out = .ok t4 := by
  have hat : Step.At fm id0 t3 fst3 fd3 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 t3 = .ok fth3 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have ha : Interp.Reads fd3 id0 ff3.t ff3.a t3 one :=
    Interp.reads_reg (r := rFa) (t := f32) (v := (0x3f800000 : BitVec rFa.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hw : Interp.Writes fd3 id0 ff3.t ff3.dst t3 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : fst3.form = .fma ff3 := by decide +kernel
  have hv : PTX.Instructions.Fma.value ff3 one one one ≠ .nan := by decide +kernel
  have hn : FloatFormat.binary32.encode? (PTX.Instructions.Fma.value ff3 one one one) =
      some 0x40000000 := by decide +kernel
  have hp : Interp.Behaves fd3 id0 (Step.program semantics fst3) (Step.enter id0 t3)
      (.ok (.next, Interp.setDest id0 ff3.t ff3.dst two (Step.enter id0 t3))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Fma.behaves_exec ff3 (fmt := .binary32) rfl ha.enter ha.enter
      ha.enter hw.enter hv hn
  exact Step.behaves_next hat hp
    (Interp.thread_setDest_reg _ (by rw [Step.thread_enter]; exact hth)) out

example : (t4.machine.thread? id0).bind (·.readReg rFd) = some 0x40000000 := by decide +kernel
example : t4.oracle = [0x7fffffff, 7] := by decide +kernel
example : (Step.thread semantics fm id0 t3).toOption = some t4 := by decide +kernel

/-! The second `fma` has a NaN as value, and the oracle is asked. -/

def fst4 : LStmt IForm := (Step.stmt? fm t4.machine id0).get (by decide +kernel)
def fd4 : Decls := (Interp.decls? fm t4.machine id0).get (by decide +kernel)
def fth4 : Thread := (t4.machine.thread? id0).get (by decide +kernel)
def ff4 : PTX.Instructions.Fma.Form :=
  { rnd := .rn, ftz := false, sat := false, t := f32, dst := .reg rFe none,
    a := .reg rFb none, b := .reg rFz none, c := .reg rFa none }

/-- The answer of the oracle: the NaN an RTX 5090 gives. -/
def nan : BitVec f32.width := 0x7fffffff

/-- The state before the second `fma`, with the first answer used up. -/
def t4' : Exec := { t4 with oracle := [7] }

/-- The state after the second `fma`, as the law gives it: `%e` holds the answer. -/
def t5 : Exec :=
  Interp.setThread id0 ((fth4.writeReg rFe (f32.widen _ nan)).modifyTop (·.advance))
    (Interp.setDest id0 f32 (.reg rFe none) nan (Step.enter id0 t4'))

/-- **The step at `fma.rn.f32 %e, %b, %z, %a`**, from the law of `fma` for a NaN: the
oracle's next answer is a NaN of the type, so the step has one outcome, with that answer
in `%e` and used up. -/
theorem fstep4 (out : Except Failure Exec) :
    Step.Behaves semantics fm id0 t4 out ↔ out = .ok t5 := by
  have hat : Step.At fm id0 t4 fst4 fd4 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 t4 = .ok fth4 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have ha : Interp.Reads fd4 id0 ff4.t ff4.a t4 (0x7f800000 : BitVec f32.width) :=
    Interp.reads_reg (r := rFb) (t := f32) (v := (0x7f800000 : BitVec rFb.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hb : Interp.Reads fd4 id0 ff4.t ff4.b t4 (0 : BitVec f32.width) :=
    Interp.reads_reg (r := rFz) (t := f32) (v := (0 : BitVec rFz.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hc : Interp.Reads fd4 id0 ff4.t ff4.c t4 one :=
    Interp.reads_reg (r := rFa) (t := f32) (v := (0x3f800000 : BitVec rFa.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hw : Interp.Writes fd4 id0 ff4.t ff4.dst t4 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : fst4.form = .fma ff4 := by decide +kernel
  have hv : PTX.Instructions.Fma.value ff4 (0x7f800000 : BitVec f32.width)
      (0 : BitVec f32.width) one = .nan := by decide +kernel
  have hask : Interp.ask (.bits f32.width) t4 = .ok (nan, t4') :=
    Interp.ask_cons (n := 0x7fffffff) (rest := [7]) (by decide +kernel) rfl
  have hnan : PTX.Instructions.isNaNBits ff4.t nan = true := by decide +kernel
  have hp : Interp.Behaves fd4 id0 (Step.program semantics fst4) (Step.enter id0 t4)
      (.ok (.next, Interp.setDest id0 ff4.t ff4.dst nan (Step.enter id0 t4'))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Fma.behaves_exec_nan ff4 (fmt := .binary32) rfl ha.enter hb.enter
      hc.enter hw.enter hv (Step.ask_enter hask) hnan
  have hth' : Interp.thread id0 (Step.enter id0 t4') = .ok fth4 := by
    rw [Step.thread_enter]; exact hth
  exact Step.behaves_next hat hp (Interp.thread_setDest_reg _ hth') out

example : (t5.machine.thread? id0).bind (·.readReg rFe) = some 0x7fffffff := by decide +kernel
example : t5.oracle = [7] := by decide +kernel
example : (Step.thread semantics fm id0 t4).toOption = some t5 := by decide +kernel

/-! ## `setp`, `bra` and `ret`: a loop

The kernel is the loop of `Tests/Instructions/Bra.lean`:

```
0  mov.u32 %i, 3
1  mov.u32 %acc, 0
L:
2  add.u32 %acc, %acc, %i
3  add.u32 %i, %i, -1
4  setp.ne.u32 %p, %i, 0
5  @%p bra L
6  bra.uni E
7  mov.u32 %acc, 99
E:
8  ret
```

The states the laws start from are reached with the step function; each law then gives the
next state, which is compared with what the step function computes. -/

def loop : List Stmt :=
  [reg u32 "%i", reg u32 "%acc", reg pred "%p",
   ins "mov" ["u32"] [r "%i", n 3], ins "mov" ["u32"] [r "%acc", n 0],
   L "L",
   ins "add" ["u32"] [r "%acc", r "%acc", r "%i"], ins "add" ["u32"] [r "%i", r "%i", neg 1],
   ins "setp" ["ne", "u32"] [r "%p", r "%i", n 0], ins "bra" [] [r "L"] (gd "%p"),
   ins "bra" ["uni"] [r "E"], ins "mov" ["u32"] [r "%acc", n 99],
   L "E", ret]

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel loop])).toOption).get (by decide +kernel)

def lM0 : Machine :=
  (Machine.init lm launch { shared := [[]], frames := [[[]]] }).get (by decide +kernel)

def lsteps : Nat → Exec → Option Exec
  | 0, s     => some s
  | k + 1, s => (Step.thread semantics lm id0 s).toOption.bind (lsteps k)

def rI : RegRef := ⟨0, ⟨u32, 1⟩⟩
def rP : RegRef := ⟨2, ⟨pred, 1⟩⟩

/-! ### `setp.ne.u32 %p, %i, 0`, the first time round: `%i` is 2 -/

def u4 : Exec := (lsteps 4 ⟨lM0, []⟩).get (by decide +kernel)
def ust4 : LStmt IForm := (Step.stmt? lm u4.machine id0).get (by decide +kernel)
def ud4 : Decls := (Interp.decls? lm u4.machine id0).get (by decide +kernel)
def uth4 : Thread := (u4.machine.thread? id0).get (by decide +kernel)
def fs4 : PTX.Instructions.Setp.Form :=
  { cmp := .ne, ftz := false, t := u32, p := .reg rP none, q := none, a := .reg rI none,
    b := .imm (.s64 0), comb := none }

/-- The state after the `setp`: `%p` is set. -/
def u5 : Exec :=
  Step.goNext id0 (Interp.setDest id0 pred (.reg rP none) (1 : BitVec pred.width)
    (Step.enter id0 u4))

theorem lstep4 (out : Except Failure Exec) :
    Step.Behaves semantics lm id0 u4 out ↔ out = .ok u5 := by
  have hat : Step.At lm id0 u4 ust4 ud4 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 u4 = .ok uth4 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have ha : Interp.Reads ud4 id0 fs4.t fs4.a u4 (2 : BitVec u32.width) :=
    Interp.reads_reg (r := rI) (t := u32) (v := (2 : BitVec rI.type.width)) (by decide)
      (by decide) (by decide +kernel) hth (by decide +kernel)
  have hb : Interp.Reads ud4 id0 fs4.t fs4.b u4 (0 : BitVec u32.width) :=
    Interp.reads_imm (by decide +kernel)
  have hw : Interp.Writes ud4 id0 pred fs4.p u4 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : ust4.form = .setp fs4 := by decide +kernel
  have hres : PTX.Instructions.Setp.after id0 fs4 (2 : BitVec u32.width) (0 : BitVec u32.width)
      false (Step.enter id0 u4) =
      Interp.setDest id0 pred (.reg rP none) (1 : BitVec pred.width) (Step.enter id0 u4) := rfl
  have hp : Interp.Behaves ud4 id0 (Step.program semantics ust4) (Step.enter id0 u4)
      (.ok (.next, Interp.setDest id0 pred (.reg rP none) (1 : BitVec pred.width)
        (Step.enter id0 u4))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform, ← hres]
    exact PTX.Instructions.Setp.behaves_exec fs4 ha.enter hb.enter trivial hw.enter
      (fun dq h => by cases h)
  exact Step.behaves_goNext_setDest hat hp out

example : (u5.machine.thread? id0).bind (·.readReg rP) = some 1 := by decide +kernel
example : (Step.thread semantics lm id0 u4).toOption = some u5 := by decide +kernel

/-! ### `@%p bra L` with `%p` set: the branch is taken -/

def ust5 : LStmt IForm := (Step.stmt? lm u5.machine id0).get (by decide +kernel)
def ud5 : Decls := (Interp.decls? lm u5.machine id0).get (by decide +kernel)
def uth5 : Thread := (u5.machine.thread? id0).get (by decide +kernel)
def fb5 : PTX.Instructions.Bra.Form := ⟨false, 2⟩

/-- The state after the branch: the thread is at 2. -/
def u6 : Exec := Step.goTo id0 2 (Step.enter id0 u5)

theorem lstep5 (out : Except Failure Exec) :
    Step.Behaves semantics lm id0 u5 out ↔ out = .ok u6 := by
  have hat : Step.At lm id0 u5 ust5 ud5 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 u5 = .ok uth5 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hguard : ust5.guard = some (.reg rP, false) := by decide +kernel
  have hg : Step.GuardHolds ud5 id0 ust5.guard u5 := by
    rw [hguard]
    exact .holds (Interp.reads_reg (r := rP) (t := pred) (v := (1 : BitVec rP.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)) (by decide)
  have hform : ust5.form = .bra fb5 := by decide +kernel
  have hp : Interp.Behaves ud5 id0 (Step.program semantics ust5) (Step.enter id0 u5)
      (.ok (.jump 2, Step.enter id0 u5)) := by
    refine (Step.behaves_program_iff (sem := semantics) (st := ust5) (hg.enter (id' := id0))
      _).mpr ?_
    rw [hform]
    exact PTX.Instructions.Bra.behaves_exec fb5 _
  exact Step.behaves_goTo hat hp (by rw [Step.thread_enter]; exact hth) (by decide +kernel) out

example : ((u6.machine.thread? id0).bind (·.top?)).map (·.pc) = some 2 := by decide +kernel
example : (Step.thread semantics lm id0 u5).toOption = some u6 := by decide +kernel

/-! ### `@%p bra L` with `%p` clear, the third time round: the statement is skipped -/

def u13 : Exec := (lsteps 13 ⟨lM0, []⟩).get (by decide +kernel)
def ust13 : LStmt IForm := (Step.stmt? lm u13.machine id0).get (by decide +kernel)
def ud13 : Decls := (Interp.decls? lm u13.machine id0).get (by decide +kernel)
def uth13 : Thread := (u13.machine.thread? id0).get (by decide +kernel)

/-- The state after the skipped branch: the thread is at 6. -/
def u14 : Exec := Step.goNext id0 (Step.enter id0 u13)

theorem lstep13 (out : Except Failure Exec) :
    Step.Behaves semantics lm id0 u13 out ↔ out = .ok u14 := by
  have hat : Step.At lm id0 u13 ust13 ud13 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 u13 = .ok uth13 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hguard : ust13.guard = some (.reg rP, false) := by decide +kernel
  have hg : Step.GuardFails ud13 id0 ust13.guard u13 := by
    rw [hguard]
    exact .fails (Interp.reads_reg (r := rP) (t := pred) (v := (0 : BitVec rP.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)) (by decide)
  exact Step.behaves_skipped (sem := semantics) hat hg out

example : ((u14.machine.thread? id0).bind (·.top?)).map (·.pc) = some 6 := by decide +kernel
example : (Step.thread semantics lm id0 u13).toOption = some u14 := by decide +kernel

/-! ### `bra.uni E`: a branch without a guard -/

def ust14 : LStmt IForm := (Step.stmt? lm u14.machine id0).get (by decide +kernel)
def ud14 : Decls := (Interp.decls? lm u14.machine id0).get (by decide +kernel)
def uth14 : Thread := (u14.machine.thread? id0).get (by decide +kernel)
def fb14 : PTX.Instructions.Bra.Form := ⟨true, 8⟩

/-- The state after the branch: the thread is at 8, and the `mov` at 7 was not executed. -/
def u15 : Exec := Step.goTo id0 8 (Step.enter id0 u14)

theorem lstep14 (out : Except Failure Exec) :
    Step.Behaves semantics lm id0 u14 out ↔ out = .ok u15 := by
  have hat : Step.At lm id0 u14 ust14 ud14 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 u14 = .ok uth14 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hguard : ust14.guard = none := by decide +kernel
  have hg : Step.GuardHolds ud14 id0 ust14.guard u14 := by rw [hguard]; exact .none _
  have hform : ust14.form = .bra fb14 := by decide +kernel
  have hp : Interp.Behaves ud14 id0 (Step.program semantics ust14) (Step.enter id0 u14)
      (.ok (.jump 8, Step.enter id0 u14)) := by
    refine (Step.behaves_program_iff (sem := semantics) (st := ust14) (hg.enter (id' := id0))
      _).mpr ?_
    rw [hform]
    exact PTX.Instructions.Bra.behaves_exec fb14 _
  exact Step.behaves_goTo hat hp (by rw [Step.thread_enter]; exact hth) (by decide +kernel) out

example : (Step.thread semantics lm id0 u14).toOption = some u15 := by decide +kernel

/-! ### `ret`: the thread ends -/

def ust15 : LStmt IForm := (Step.stmt? lm u15.machine id0).get (by decide +kernel)
def ud15 : Decls := (Interp.decls? lm u15.machine id0).get (by decide +kernel)
def uth15 : Thread := (u15.machine.thread? id0).get (by decide +kernel)
def ufr15 : Frame := uth15.top?.get (by decide +kernel)

/-- The state after the `ret`: the thread has ended. -/
def u16 : Exec := Step.halted id0 (Step.enter id0 u15)

theorem lstep15 (out : Except Failure Exec) :
    Step.Behaves semantics lm id0 u15 out ↔ out = .ok u16 := by
  have hat : Step.At lm id0 u15 ust15 ud15 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 u15 = .ok uth15 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hguard : ust15.guard = none := by decide +kernel
  have hg : Step.GuardHolds ud15 id0 ust15.guard u15 := by rw [hguard]; exact .none _
  have hform : ust15.form = .ret ⟨⟩ := by decide +kernel
  have hp : Interp.Behaves ud15 id0 (Step.program semantics ust15) (Step.enter id0 u15)
      (.ok (.ret, Step.enter id0 u15)) := by
    refine (Step.behaves_program_iff (sem := semantics) (st := ust15) (hg.enter (id' := id0))
      _).mpr ?_
    rw [hform]
    exact PTX.Instructions.Ret.behaves_exec ⟨⟩ _
  exact Step.behaves_halted hat hp (by rw [Step.thread_enter]; exact hth)
    (fr := ufr15) (by decide +kernel) out

example : (u16.machine.thread? id0).map (·.done) = some true := by decide +kernel
example : (u16.machine.thread? id0).bind (·.readReg ⟨1, ⟨u32, 1⟩⟩) = none := by decide +kernel
example : (Step.thread semantics lm id0 u15).toOption = some u16 := by decide +kernel

/-! ## `st` and `ld`: a local variable

```
.local .u32 buf[2];  .reg .u32 %a;  .reg .u32 %b;
0  mov.u32 %a, 7
1  st.local.u32 [buf+4], %a
2  ld.local.u32 %b, [buf+4]
3  ret
```

`buf` is a frame variable of the kernel, eight bytes of local memory at offset 0. -/

def mbody : List Stmt :=
  [.decl (var .local u32 "buf" [some 2]), reg u32 "%a", reg u32 "%b",
   ins "mov" ["u32"] [r "%a", n 7],
   ins "st" ["local", "u32"] [.brackets [.atom (.sum "buf" (.int 4))], r "%a"],
   ins "ld" ["local", "u32"] [r "%b", .brackets [.atom (.sum "buf" (.int 4))]], ret]

def mm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel mbody])).toOption).get (by decide +kernel)

def mlaunch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[none]], funcs := [0x80000000] },
    params := [none] }

def mM0 : Machine :=
  (Machine.init mm mlaunch { shared := [[]], frames := [[[some (Region.zeros 0 8)]]] }).get
    (by decide +kernel)

def msteps : Nat → Exec → Option Exec
  | 0, s     => some s
  | k + 1, s => (Step.thread semantics mm id0 s).toOption.bind (msteps k)

def vBuf : VarRef := ⟨.function, 0, .local⟩

/-- The access and the address `[buf+4]` evaluates to: local memory, offset 4. -/
def accL : Access := { space := some .local }

/-- An `Except` that is `ok` as an option is `ok`. -/
theorem ok_of_toOption {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  cases x <;> simp_all [Except.toOption]

/-! ### `st.local.u32 [buf+4], %a` -/

def v1 : Exec := (msteps 1 ⟨mM0, []⟩).get (by decide +kernel)
def vst1 : LStmt IForm := (Step.stmt? mm v1.machine id0).get (by decide +kernel)
def vd1 : Decls := (Interp.decls? mm v1.machine id0).get (by decide +kernel)
def vth1 : Thread := (v1.machine.thread? id0).get (by decide +kernel)
def vmem1 : Mem := (v1.machine.mem? id0 (Interp.locate accL 4 v1).1).get (by decide +kernel)
def vreg1 : Region := (vmem1.region? (Interp.locate accL 4 v1).2 (u32.width / 8)).get
  (by decide +kernel)
def fst1 : PTX.Instructions.St.Form :=
  { space := some .local, t := u32, addr := .var vBuf 4, src := .reg rA none, needs := [] }

/-- The state after the `st`: 7 is in `buf[1]`. -/
def v2 : Exec :=
  Step.goNext id0 (Interp.storeAt id0 accL u32 4 (7 : BitVec u32.width) (Step.enter id0 v1))

theorem mstep1 (out : Except Failure Exec) :
    Step.Behaves semantics mm id0 v1 out ↔ out = .ok v2 := by
  have hat : Step.At mm id0 v1 vst1 vd1 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 v1 = .ok vth1 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hr : Interp.Reads vd1 id0 fst1.t fst1.src v1 (7 : BitVec u32.width) .wide :=
    Interp.reads_reg (r := rA) (t := u32) (v := (7 : BitVec rA.type.width)) (by decide)
      (by decide) (by decide +kernel) hth (by decide +kernel)
  have he : PTX.Instructions.Addr.EvalsTo vd1 id0 fst1.space false fst1.addr v1 accL 4 :=
    PTX.Instructions.Addr.evalsTo_var (v := vBuf) (off := 4) (sp := .local) (base := 0)
      (by decide +kernel) hth (by decide +kernel) rfl (by decide +kernel)
  have hs : Interp.Stores vd1 id0 accL u32 4 v1 :=
    Interp.stores_of_mem (mem := vmem1) (r := vreg1) (Interp.home_of_space rfl rfl _ _) hth
      (Option.some_get _).symm
      (by decide +kernel) (by decide +kernel) (Option.some_get _).symm (by decide +kernel)
  have hform : vst1.form = .st fst1 := by decide +kernel
  have hguard : vst1.guard = none := by decide +kernel
  have hg : Step.GuardHolds vd1 id0 vst1.guard v1 := by rw [hguard]; exact .none _
  have hp : Interp.Behaves vd1 id0 (Step.program semantics vst1) (Step.enter id0 v1)
      (.ok (.next, Interp.storeAt id0 accL u32 4 (7 : BitVec u32.width) (Step.enter id0 v1))) := by
    refine (Step.behaves_program_iff (sem := semantics) (st := vst1)
      (Step.GuardHolds.enter (id' := id0) hg) _).mpr ?_
    rw [hform]
    exact PTX.Instructions.St.behaves_exec fst1 (Interp.Reads.enter hr)
      (PTX.Instructions.Addr.EvalsTo.enter he) (Interp.Stores.enter hs)
  exact Step.behaves_goNext_storeAt hat hp out

example : ((v2.machine.mem? id0 .local).bind fun m => (m.load 4 4).toOption) = some 7 := by
  decide +kernel
example : ((v2.machine.mem? id0 .local).bind fun m => (m.load 0 4).toOption) = some 0 := by
  decide +kernel
example : (Step.thread semantics mm id0 v1).toOption = some v2 := by decide +kernel

/-! ### `ld.local.u32 %b, [buf+4]` -/

def vst2 : LStmt IForm := (Step.stmt? mm v2.machine id0).get (by decide +kernel)
def vd2 : Decls := (Interp.decls? mm v2.machine id0).get (by decide +kernel)
def vth2 : Thread := (v2.machine.thread? id0).get (by decide +kernel)
def vmem2 : Mem := (v2.machine.mem? id0 (Interp.locate accL 4 v2).1).get (by decide +kernel)
def vbytes2 : BitVec (8 * (u32.width / 8)) :=
  ((vmem2.load (Interp.locate accL 4 v2).2 (u32.width / 8)).toOption).get (by decide +kernel)
def fld2 : PTX.Instructions.Ld.Form :=
  { space := some .local, entry := false, t := u32, dst := .reg rB none, addr := .var vBuf 4,
    needs := [] }

/-- The state after the `ld`: `%b` holds what was stored. -/
def v3 : Exec :=
  Step.goNext id0 (Interp.setDest id0 u32 (.reg rB none) (7 : BitVec u32.width)
    (Step.enter id0 v2))

theorem mstep2 (out : Except Failure Exec) :
    Step.Behaves semantics mm id0 v2 out ↔ out = .ok v3 := by
  have hat : Step.At mm id0 v2 vst2 vd2 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 v2 = .ok vth2 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have he : PTX.Instructions.Addr.EvalsTo vd2 id0 fld2.space fld2.entry fld2.addr v2 accL 4 :=
    PTX.Instructions.Addr.evalsTo_var (v := vBuf) (off := 4) (sp := .local) (base := 0)
      (by decide +kernel) hth (by decide +kernel) rfl (by decide +kernel)
  have hbytes : vbytes2.setWidth u32.width = (7 : BitVec u32.width) := by decide +kernel
  have hl : Interp.Loads vd2 id0 accL u32 4 v2 (7 : BitVec u32.width) := by
    rw [← hbytes]
    exact Interp.loads_of_mem (mem := vmem2) (Interp.home_of_space rfl rfl _ _) hth
      (Option.some_get _).symm (by decide +kernel)
      (ok_of_toOption (Option.some_get _).symm)
  have hw : Interp.Writes vd2 id0 fld2.t fld2.dst v2 .wide :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : vst2.form = .ld fld2 := by decide +kernel
  have hguard : vst2.guard = none := by decide +kernel
  have hg : Step.GuardHolds vd2 id0 vst2.guard v2 := by rw [hguard]; exact .none _
  have hp : Interp.Behaves vd2 id0 (Step.program semantics vst2) (Step.enter id0 v2)
      (.ok (.next, Interp.setDest id0 u32 (.reg rB none) (7 : BitVec u32.width)
        (Step.enter id0 v2))) := by
    refine (Step.behaves_program_iff (sem := semantics) (st := vst2)
      (Step.GuardHolds.enter (id' := id0) hg) _).mpr ?_
    rw [hform]
    exact PTX.Instructions.Ld.behaves_exec fld2 (PTX.Instructions.Addr.EvalsTo.enter he)
      (Interp.Loads.enter hl) (Interp.Writes.enter hw)
  exact Step.behaves_goNext_setDest hat hp out

example : (v3.machine.thread? id0).bind (·.readReg rB) = some 7 := by decide +kernel
example : (Step.thread semantics mm id0 v2).toOption = some v3 := by decide +kernel

/-! ## A store that leaves the variable it names

Two `.param` variables of a kernel body, `pa` and `pr`, four bytes each, side by side in
local memory at offsets 0 and 4. A store to `[pa+4]` names `pa` and lands in `pr`: the
handler stops (the behaviour is undefined), and `Interp.storeAt` leaves the state as it
is. The same bytes reached as `[pr]` are stored. -/

def pbody : List Stmt := [.decl (var .param u32 "pa"), .decl (var .param u32 "pr"), ret]

def pm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel pbody])).toOption).get (by decide +kernel)

def pM0 : Machine :=
  (Machine.init pm
    { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
      layout := { windows, vars := [], funcVars := [[none, none]], funcs := [0x80000000] },
      params := [none, none] }
    { shared := [[]], frames := [[[some (Region.zeros 0 4), some (Region.zeros 4 4)]]] }).get
    (by decide +kernel)

def p0 : Exec := ⟨pM0, []⟩
def pd : Decls := (Interp.decls? pm p0.machine id0).get (by decide +kernel)

/-- `[pa+4]` and `[pr]`: local memory, offset 4, said to be in `pa`, respectively `pr`. -/
def accPa : Access := { space := some .local, var := some ⟨.function, 0, .param⟩ }
def accPr : Access := { space := some .local, var := some ⟨.function, 1, .param⟩ }

def twentyOne : BitVec u32.width := 21

-- Through `pa` the handler stops, and `storeAt` changes nothing.
example : (Interp.run pd id0 (Sem.store accPa u32 4 twentyOne) p0).toOption = none := by
  decide +kernel
example : Interp.storeAt id0 accPa u32 4 twentyOne p0 = p0 := by decide +kernel
-- Through `pr` the store ends, in the state `storeAt` gives, and 21 is there.
example : (Interp.run pd id0 (Sem.store accPr u32 4 twentyOne) p0).toOption
    = some ((), Interp.storeAt id0 accPr u32 4 twentyOne p0) := by decide +kernel
example : (((Interp.storeAt id0 accPr u32 4 twentyOne p0).machine.mem? id0 .local).bind fun m =>
    (m.load 4 4).toOption) = some 21 := by decide +kernel

/-! ## `call` and the return from it

```
.func (.reg .u32 %res) twice (.reg .u32 %a)  { 0  add.u32 %res, %a, %a   1  ret }
.entry k {
  .reg .u32 %x, %y;
  0  mov.u32 %x, 21
  1  call (%y), twice, (%x)
  2  ret
}
```

The law of the `call` instruction says that it asks the kernel for the call; the law of
the step says what the kernel then does. Its conditions are the parts of the kernel's
call, each a fact about the state before the step: the call matches `twice`, the argument
reads as 21, `twice` has no frame variables for the oracle to place, and the parameter is
a register. The thread afterwards is written out, not computed by the step. -/

def twice : Item :=
  func "twice" [preg u32 "%a"] (some [ins "add" ["u32"] [r "%res", r "%a", r "%a"], ret])
    (ret := [preg u32 "%res"])

def caller : List Stmt :=
  [reg u32 "%x", reg u32 "%y", ins "mov" ["u32"] [r "%x", n 21],
   ins "call" [] [.parens [.ident "%y"], r "twice", .parens [.ident "%x"]], ret]

def cm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [twice, kernel caller])).toOption).get
    (by decide +kernel)

def cM0 : Machine :=
  (Machine.init cm
    { entry := 1, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
      layout := { windows, vars := [], funcVars := [[], []],
                  funcs := [0x80000000, 0x80000100] } }
    { shared := [[]], frames := [[[]]] }).get (by decide +kernel)

def csteps : Nat → Exec → Option Exec
  | 0, s     => some s
  | k + 1, s => (Step.thread semantics cm id0 s).toOption.bind (csteps k)

/-- `%x` and `%y` of the kernel; `%res` and `%a` of `twice`. -/
def kX : RegRef := ⟨0, ⟨u32, 1⟩⟩
def kY : RegRef := ⟨1, ⟨u32, 1⟩⟩
def wRes : RegRef := ⟨0, ⟨u32, 1⟩⟩
def wA : RegRef := ⟨1, ⟨u32, 1⟩⟩

/-! ### `call (%y), twice, (%x)` -/

def c1 : Exec := (csteps 1 ⟨cM0, []⟩).get (by decide +kernel)
def cst1 : LStmt IForm := (Step.stmt? cm c1.machine id0).get (by decide +kernel)
def cd1 : Decls := (Interp.decls? cm c1.machine id0).get (by decide +kernel)
def cth1 : Thread := (c1.machine.thread? id0).get (by decide +kernel)
def cfr1 : Frame := cth1.top?.get (by decide +kernel)
def fTwice : LFunction IForm := (cm.funcs[0]?).get (by decide +kernel)
def fc1 : PTX.Instructions.Call.Form :=
  { uni := false, callee := .direct 0, args := [.reg kX], rets := [.reg kY] }

/-- The thread with the frame of `twice` begun, before the parameter is written. -/
def cpushed : Thread :=
  ((cth1.modifyTop fun fr => { fr with rets := [.reg kY] }).push cm 0 windows []).get
    (by decide +kernel)

/-- The state after the call: the thread is in `twice`, and `%a` holds 21. -/
def c2 : Exec :=
  { Interp.setThread id0 (cpushed.writeReg wA (21 : BitVec 32)) (Step.enter id0 c1) with
    oracle := [] }

theorem ccall : Step.call cm windows cth1 (fc1.site 0) [] =
    .ok (cpushed.writeReg wA (21 : BitVec 32), []) :=
  Step.call_eq (m := cm) (fr := cfr1) (f := fTwice) (vals := [21]) (rs := []) (t1 := cpushed)
    (by decide +kernel) (Option.some_get _).symm (by decide +kernel) (by decide +kernel)
    (ok_of_toOption (by decide +kernel)) (ok_of_toOption (by decide +kernel))
    (by decide +kernel) (ok_of_toOption (by decide +kernel))

theorem cstep1 (out : Except Failure Exec) :
    Step.Behaves semantics cm id0 c1 out ↔ out = .ok c2 := by
  have hat : Step.At cm id0 c1 cst1 cd1 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 c1 = .ok cth1 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hform : cst1.form = .call fc1 := by decide +kernel
  have hp : Interp.Behaves cd1 id0 (Step.program semantics cst1) (Step.enter id0 c1)
      (.ok (.call (fc1.site 0), Step.enter id0 c1)) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Call.behaves_exec fc1 rfl _
  -- The windows and the answers of the oracle are named, so that nothing has to compute
  -- them from the state.
  have hw : (Step.enter id0 c1).machine.launch.layout.windows = windows := by decide +kernel
  have ho : (Step.enter id0 c1).oracle = [] := by decide +kernel
  have hc : Step.call cm (Step.enter id0 c1).machine.launch.layout.windows cth1 (fc1.site 0)
      (Step.enter id0 c1).oracle = .ok (cpushed.writeReg wA (21 : BitVec 32), []) := by
    rw [hw, ho]; exact ccall
  exact Step.behaves_call hat hp (by rw [Step.thread_enter]; exact hth) hc out

-- The state is the one the step function computes.
example : (Step.thread semantics cm id0 c1).toOption = some c2 := by decide +kernel
example : (c2.machine.thread? id0).bind (·.readReg wA) = some 21 := by decide +kernel

/-- After the call the thread is about to execute the first instruction of `twice`. -/
theorem cat2 : ∃ st d, Step.At cm id0 c2 st d := by
  have hth : Interp.thread id0 (Step.enter id0 c1) = .ok cth1 := by
    rw [Step.thread_enter]
    exact Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  exact ⟨_, _, Step.at_callee (m := cm) hth ccall (f := fTwice) (Option.some_get _).symm
    (body := (fTwice.body).get (by decide +kernel)) (Option.some_get _).symm
    (st0 := (((fTwice.body).get (by decide +kernel))[0]?).get (by decide +kernel))
    (Option.some_get _).symm⟩

/-- `%a` of `twice` holds after the call what `%x` of the kernel held before it. This is
the law about register parameters, and nothing here reads the register of the thread
after the call. -/
theorem ca21 : (cpushed.writeReg wA (21 : BitVec 32)).readReg wA = some 21 := by
  have hparams : fTwice.params = [.reg wA] := by decide +kernel
  exact (Step.call_readReg_reg (m := cm) ccall (f := fTwice) (fr := cfr1) (i := 0) (r := wA)
    (a := kX) (v := (21 : BitVec 32)) (Option.some_get _).symm (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun j r' hj h => by
      rw [hparams] at h
      cases j with
      | zero => omega
      | succ k => simp at h)
    (by decide)).trans (by decide +kernel)

/-! ### `ret` in `twice`: 42 comes back in `%y` -/

def c3 : Exec := (csteps 3 ⟨cM0, []⟩).get (by decide +kernel)
def cst3 : LStmt IForm := (Step.stmt? cm c3.machine id0).get (by decide +kernel)
def cd3 : Decls := (Interp.decls? cm c3.machine id0).get (by decide +kernel)
def cth3 : Thread := (c3.machine.thread? id0).get (by decide +kernel)
def calleeFr : Frame := (cth3.frames[0]?).get (by decide +kernel)
def callerFr : Frame := (cth3.frames[1]?).get (by decide +kernel)

/-- The thread after the return: the frame of `twice` is gone, `%y` of the kernel holds
42, and the kernel is after its `call`. -/
def cth4 : Thread :=
  Step.popped cth3 calleeFr
    { (callerFr.writeReg kY (42 : BitVec 32)).advance with rets := [] } []

def c4 : Exec := Interp.setThread id0 cth4 (Step.enter id0 c3)

theorem cret : Step.ret cm cth3 = .ok cth4 := by
  -- Which function the frame is of is named, so that nothing has to compute it.
  have hfn : calleeFr.func = 0 := by decide +kernel
  have hf : cm.funcs[calleeFr.func]? = some fTwice := by rw [hfn]; exact (Option.some_get _).symm
  exact (Step.ret_reg (m := cm) (f := fTwice) (p := wRes) (dst := kY) (v := (42 : BitVec 32))
    (callee := calleeFr) (caller := callerFr) (rest := [])
    (by decide +kernel) hf (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans (congrArg Except.ok (by decide +kernel))

theorem cstep3 (out : Except Failure Exec) :
    Step.Behaves semantics cm id0 c3 out ↔ out = .ok c4 := by
  have hat : Step.At cm id0 c3 cst3 cd3 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 c3 = .ok cth3 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hform : cst3.form = .ret ⟨⟩ := by decide +kernel
  have hp : Interp.Behaves cd3 id0 (Step.program semantics cst3) (Step.enter id0 c3)
      (.ok (.ret, Step.enter id0 c3)) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Ret.behaves_exec ⟨⟩ _
  exact Step.behaves_ret hat hp (by rw [Step.thread_enter]; exact hth) cret out

example : (Step.thread semantics cm id0 c3).toOption = some c4 := by decide +kernel
example : (c4.machine.thread? id0).bind (·.readReg kY) = some 42 := by decide +kernel
example : ((c4.machine.thread? id0).bind (·.top?)).map (·.pc) = some 2 := by decide +kernel
-- Local memory and the frames are as before the call.
example : (c4.machine.thread? id0).map (fun t => (t.frames.length, t.local)) =
    some (1, cth1.local) := by decide +kernel

/-! ## An indirect call, with two arguments and a variable in the frame of the callee

```
.func (.reg .u32 %res) pick (.reg .u32 %a, .reg .u32 %b)
    { .local .u32 tmp;  0  mov.u32 %res, %b   1  ret }
.entry k {
  .reg .u64 %f;  .reg .u32 %x, %y, %z;
  0  mov.u32 %x, 21
  1  mov.u32 %z, 42
  2  mov.u64 %f, pick
  T: .calltargets pick;
  3  call (%y), %f, (%x, %z), T
  4  ret
}
```

The oracle has the answers 16, 7 and 99. The call asks it where `tmp` is and what it
holds, which uses up the first two; 99 is left. The law of the indirect `call` takes that
`%f` holds the address of `pick` and that `pick` is in the list. That `%a` and `%b` hold
21 and 42 afterwards is the law about register parameters, for the first and for the
second of two. -/

def pick : Item :=
  func "pick" [preg u32 "%a", preg u32 "%b"]
    (some [.decl (var .local u32 "tmp"), ins "mov" ["u32"] [r "%res", r "%b"], ret])
    (ret := [preg u32 "%res"])

def icaller : List Stmt :=
  [reg u64 "%f", reg u32 "%x", reg u32 "%y", reg u32 "%z",
   ins "mov" ["u32"] [r "%x", n 21], ins "mov" ["u32"] [r "%z", n 42],
   ins "mov" ["u64"] [r "%f", r "pick"], .callTargets "T" ["pick"],
   ins "call" [] [.parens [.ident "%y"], r "%f", .parens [.ident "%x", .ident "%z"], r "T"],
   ret]

def im : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [pick, kernel icaller])).toOption).get
    (by decide +kernel)

def iM0 : Machine :=
  (Machine.init im
    { entry := 1, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
      layout := { windows, vars := [], funcVars := [[none], []],
                  funcs := [0x80000000, 0x80000100] } }
    { shared := [[]], frames := [[[]]] }).get (by decide +kernel)

def isteps : Nat → Exec → Option Exec
  | 0, s     => some s
  | k + 1, s => (Step.thread semantics im id0 s).toOption.bind (isteps k)

/-- `%f`, `%x`, `%y` and `%z` of the kernel; `%a` and `%b` of `pick`. -/
def iF : RegRef := ⟨0, ⟨u64, 1⟩⟩
def iX : RegRef := ⟨1, ⟨u32, 1⟩⟩
def iY : RegRef := ⟨2, ⟨u32, 1⟩⟩
def iZ : RegRef := ⟨3, ⟨u32, 1⟩⟩
def pA : RegRef := ⟨1, ⟨u32, 1⟩⟩
def pB : RegRef := ⟨2, ⟨u32, 1⟩⟩

def d3 : Exec := (isteps 3 ⟨iM0, [16, 7, 99]⟩).get (by decide +kernel)
def dst3 : LStmt IForm := (Step.stmt? im d3.machine id0).get (by decide +kernel)
def dd3 : Decls := (Interp.decls? im d3.machine id0).get (by decide +kernel)
def dth3 : Thread := (d3.machine.thread? id0).get (by decide +kernel)
def dfr3 : Frame := dth3.top?.get (by decide +kernel)
def fPick : LFunction IForm := (im.funcs[0]?).get (by decide +kernel)
def fi3 : PTX.Instructions.Call.Form :=
  { uni := false, callee := .indirect iF (.list [0]), args := [.reg iX, .reg iZ],
    rets := [.reg iY] }

/-- The thread with the frame of `pick` begun and `tmp` at offset 16, holding 7. -/
def dpushed : Thread :=
  ((dth3.modifyTop fun fr => { fr with rets := [.reg iY] }).push im 0 windows
    [some (Step.regionOf 16 4 7)]).get (by decide +kernel)

def dth4 : Thread := (dpushed.writeReg pA (21 : BitVec 32)).writeReg pB (42 : BitVec 32)

/-- The state after the call: the thread is in `pick`, and the oracle has 99 left. -/
def d4 : Exec := { Interp.setThread id0 dth4 (Step.enter id0 d3) with oracle := [99] }

theorem dcall : Step.call im windows dth3 (fi3.site 0) [16, 7, 99] = .ok (dth4, [99]) :=
  Step.call_eq (m := im) (fr := dfr3) (f := fPick) (vals := [21, 42])
    (rs := [some (Step.regionOf 16 4 7)]) (t1 := dpushed)
    (by decide +kernel) (Option.some_get _).symm (by decide +kernel) (by decide +kernel)
    (ok_of_toOption (by decide +kernel)) (ok_of_toOption (by decide +kernel))
    (by decide +kernel) (ok_of_toOption (by decide +kernel))

theorem dstep3 (out : Except Failure Exec) :
    Step.Behaves semantics im id0 d3 out ↔ out = .ok d4 := by
  have hat : Step.At im id0 d3 dst3 dd3 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 d3 = .ok dth3 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hform : dst3.form = .call fi3 := by decide +kernel
  -- `%f` holds the address the launch gives `pick`.
  have hf : Interp.Reads dd3 id0 iF.type.base (.reg iF) d3 (0x80000000 : BitVec 64) :=
    Interp.reads_reg (r := iF) (t := u64) (v := (0x80000000 : BitVec iF.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hp : Interp.Behaves dd3 id0 (Step.program semantics dst3) (Step.enter id0 d3)
      (.ok (.call (fi3.site 0), Step.enter id0 d3)) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Call.behaves_exec_indirect fi3 (r := iF) (among := .list [0]) rfl
      hf.enter (by decide +kernel) (by decide +kernel)
  have hw : (Step.enter id0 d3).machine.launch.layout.windows = windows := by decide +kernel
  have ho : (Step.enter id0 d3).oracle = [16, 7, 99] := by decide +kernel
  have hc : Step.call im (Step.enter id0 d3).machine.launch.layout.windows dth3 (fi3.site 0)
      (Step.enter id0 d3).oracle = .ok (dth4, [99]) := by
    rw [hw, ho]; exact dcall
  exact Step.behaves_call hat hp (by rw [Step.thread_enter]; exact hth) hc out

example : (Step.thread semantics im id0 d3).toOption = some d4 := by decide +kernel

/-- `%a` and `%b` of `pick` hold what `%x` and `%z` of the kernel held. For `%a` the law
asks that the later parameter, `%b`, is another register. -/
theorem da21 : dth4.readReg pA = some 21 ∧ dth4.readReg pB = some 42 := by
  have hparams : fPick.params = [.reg pA, .reg pB] := by decide +kernel
  have hfn : im.funcs[(fi3.site 0).func]? = some fPick := (Option.some_get _).symm
  have htop : dth3.top? = some dfr3 := by decide +kernel
  constructor
  · exact (Step.call_readReg_reg (m := im) dcall (i := 0) (r := pA) (a := iX)
      (v := (21 : BitVec 32)) hfn htop (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (fun j r' hj h => by
        rw [hparams] at h
        match j, hj, h with
        | 1, _, h => simp at h; subst h; decide
        | j + 2, _, h => simp at h)
      (by decide)).trans (by decide +kernel)
  · exact (Step.call_readReg_reg (m := im) dcall (i := 1) (r := pB) (a := iZ)
      (v := (42 : BitVec 32)) hfn htop (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (fun j r' hj h => by
        rw [hparams] at h
        match j, hj, h with
        | j + 2, _, h => simp at h)
      (by decide)).trans (by decide +kernel)

/-! ## A vector load

```
.global .align 16 .b8 g[16] = {0x80, 0x81, ..., 0x8f};
.entry k {
  .reg .v4 .u32 %V;  .reg .v4 .s32 %S;  .reg .u32 %a, %b;  .reg .pred %f;
  ...
}
```

The kernels of `scripts/probes/vector-load.ptx`, with what an RTX 5090 gave for them. A
vector load is one access to all its bytes; each element goes to its destination as in a
scalar load. -/

def gbytes : Item :=
  .var { var .global b8 "g" [some 16] with
           align := some 16,
           init := [.open] ++ (List.range 16).map (fun i => val (.int (0x80 + i))) ++ [.close] }

def wlayout : Layout :=
  { windows, vars := [some ⟨0x100000, 16⟩], funcVars := [[]], funcs := [0x80000000] }

def wmod (body : List Stmt) : Option (LModule IForm) :=
  (link PTX.Instructions.decoder (modOf [gbytes, kernel
    ([vreg 4 "%V", .decl { decl .reg s32 "%S" with type := .data ⟨s32, 4⟩ }, reg u32 "%a",
      reg u32 "%b", reg pred "%f"] ++ body ++ [ret])])).toOption

def wmachine (m : LModule IForm) : Option Machine :=
  Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩, layout := wlayout }
    { global := ((wlayout.image m).map (·.global)).getD {}, shared := [[]], frames := [[[]]] }

def wV : RegRef := ⟨0, ⟨u32, 4⟩⟩
def wS : RegRef := ⟨1, ⟨s32, 4⟩⟩
def wRa : RegRef := ⟨2, ⟨u32, 1⟩⟩
def wRb : RegRef := ⟨3, ⟨u32, 1⟩⟩

/-- The components of `%V` and of `%S` and the registers `%a` and `%b` after `k` steps,
each if it was written; or why a step stopped. -/
def wafter (body : List Stmt) (k : Nat) : Option (Stop ⊕ List (Option Nat)) :=
  (wmod body).bind fun m => (wmachine m).map fun M =>
    let rec go : Nat → Exec → Except Stop Exec
      | 0, s     => .ok s
      | k + 1, s => (Step.thread semantics m id0 s).bind (go k)
    match go k ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    =>
      match s.machine.thread? id0 with
      | none   => .inr []
      | some t =>
        .inr (((List.range 4).map fun i => (t.readComp wV i).map BitVec.toNat) ++
              ((List.range 4).map fun i => (t.readComp wS i).map BitVec.toNat) ++
              [(t.readReg wRa).map BitVec.toNat, (t.readReg wRb).map BitVec.toNat])

def gm : Operand := mem "g"
def unwritten (n : Nat) : List (Option Nat) := List.replicate n none

-- Each element is extended to its component on its own: with zeros for `.u8`.
example : wafter [ins "ld" ["global", "v4", "u8"] [r "%V", gm]] 1
    = some (.inr ([some 0x80, some 0x81, some 0x82, some 0x83] ++ unwritten 6)) := by
  decide +kernel
-- With the sign for `.s8`.
example : wafter [ins "ld" ["global", "v4", "s8"] [r "%S", gm]] 1
    = some (.inr (unwritten 4 ++ [some 0xffffff80, some 0xffffff81, some 0xffffff82,
        some 0xffffff83] ++ unwritten 2)) := by decide +kernel
-- A list in braces: the first register gets the element at the lowest address.
example : wafter [ins "ld" ["global", "v2", "s16"] [.braces [.ident "%a", .ident "%b"], gm]] 1
    = some (.inr (unwritten 8 ++ [some 0xffff8180, some 0xffff8382])) := by decide +kernel
-- Four elements of 32 bits: the sixteen bytes, four to a component.
example : wafter [ins "ld" ["global", "v4", "u32"] [r "%V", gm]] 1
    = some (.inr ([some 0x83828180, some 0x87868584, some 0x8b8a8988, some 0x8f8e8d8c] ++
        unwritten 6)) := by decide +kernel
-- An address that is a multiple of the size of an element and not of the whole vector:
-- undefined behaviour, and a fault on the device.
example : wafter [ins "ld" ["global", "v4", "u32"] [r "%V", .brackets [.atom (.sum "g" (.int 4))]]] 1
    = some (.inl (.failed (.undefined (.fault .global (.misaligned 0x100004 16))))) := by
  decide +kernel
-- Two elements at the same offset are aligned: eight bytes at a multiple of eight.
example : wafter [ins "ld" ["global", "v2", "u32"]
      [.braces [.ident "%a", .ident "%b"], .brackets [.atom (.sum "g" (.int 8))]]] 1
    = some (.inr (unwritten 8 ++ [some 0x8b8a8988, some 0x8f8e8d8c])) := by decide +kernel
-- The same register twice among the destinations: undefined behaviour (6.4.3).
example : wafter [ins "ld" ["global", "v2", "u32"] [.braces [.ident "%a", .ident "%a"], gm]] 1
    = some (.inl (.failed (.undefined
        (.violated "a vector destination with the same register twice")))) := by decide +kernel
-- Under a guard that is false nothing is written.
example : wafter [ins "setp" ["ne", "u32"] [r "%f", n 0, n 0],
      ins "ld" ["global", "v4", "u32"] [r "%V", gm] (gd "%f")] 2
    = some (.inr (unwritten 10)) := by decide +kernel

/-! ### The law of the vector load, applied

`ld.global.v4.u8 %V, [g]`: the address evaluates to the place of `g`, the four bytes
there are loaded as one vector, and each component of `%V` can be written. -/

def wm : LModule IForm :=
  (wmod [ins "ld" ["global", "v4", "u8"] [r "%V", gm]]).get (by decide +kernel)
def w0 : Exec := ⟨(wmachine wm).get (by decide +kernel), []⟩
def wst0 : LStmt IForm := (Step.stmt? wm w0.machine id0).get (by decide +kernel)
def wd0 : Decls := (Interp.decls? wm w0.machine id0).get (by decide +kernel)
def wth0 : Thread := (w0.machine.thread? id0).get (by decide +kernel)

def vG : VarRef := ⟨.module, 0, .global⟩
def accG : Access := { space := some .global }
def wmem0 : Mem := (w0.machine.mem? id0 (Interp.locate accG 0x100000 w0).1).get (by decide +kernel)
def wbytes0 : BitVec (8 * (4 * (u8.width / 8))) :=
  ((wmem0.load (Interp.locate accG 0x100000 w0).2 (4 * (u8.width / 8))).toOption).get
    (by decide +kernel)
def fv0 : PTX.Instructions.Ld.VecForm :=
  { space := some .global, entry := false, t := u8,
    dsts := [.reg wV (some 0), .reg wV (some 1), .reg wV (some 2), .reg wV (some 3)],
    addr := .var vG 0, needs := [] }
def wvals : List (BitVec u8.width) := [0x80, 0x81, 0x82, 0x83]

/-- The state after the load: the components of `%V` hold the four bytes. -/
def w1 : Exec := Step.goNext id0 (Interp.setDests id0 u8 fv0.dsts wvals (Step.enter id0 w0))

theorem wstep0 (out : Except Failure Exec) :
    Step.Behaves semantics wm id0 w0 out ↔ out = .ok w1 := by
  have hat : Step.At wm id0 w0 wst0 wd0 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 w0 = .ok wth0 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have he : PTX.Instructions.Addr.EvalsTo wd0 id0 fv0.space fv0.entry fv0.addr w0 accG 0x100000 :=
    PTX.Instructions.Addr.evalsTo_var (v := vG) (off := 0) (sp := .global) (base := 0x100000)
      (by decide +kernel) hth (by decide +kernel) rfl (by decide +kernel)
  have hvals : Sem.elems u8 4 wbytes0 = wvals := by decide +kernel
  have hl : Interp.LoadsVec wd0 id0 accG u8 4 0x100000 w0 wvals := by
    rw [← hvals]
    exact Interp.loadsVec_of_mem (mem := wmem0) (Interp.home_of_space rfl rfl _ _) hth
      (Option.some_get _).symm (by decide +kernel)
      (ok_of_toOption (Option.some_get _).symm)
  have hreg : wd0.hasReg wV = true := by decide +kernel
  have hw : ∀ dst ∈ fv0.dsts, Interp.Writes wd0 id0 fv0.t dst w0 .wide := by
    intro dst hdst
    simp only [fv0, List.mem_cons, List.not_mem_nil, or_false] at hdst
    rcases hdst with rfl | rfl | rfl | rfl <;>
      exact Interp.writes_comp (by decide) (by decide) hreg hth
  have hform : wst0.form = .ldVec fv0 := by decide +kernel
  have hp : Interp.Behaves wd0 id0 (Step.program semantics wst0) (Step.enter id0 w0)
      (.ok (.next, Interp.setDests id0 u8 fv0.dsts wvals (Step.enter id0 w0))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Ld.behaves_execVec fv0 (by decide)
      (PTX.Instructions.Addr.EvalsTo.enter he) (Interp.LoadsVec.enter hl)
      (fun dst hdst => Interp.Writes.enter (hw dst hdst))
  exact Step.behaves_goNext_setDests hat hp out

example : (Step.thread semantics wm id0 w0).toOption = some w1 := by decide +kernel
example : (w1.machine.thread? id0).bind (·.readReg wV)
    = some 0x00000083000000820000008100000080 := by decide +kernel

/-! ### One access, one region

```
.global .u32 x = 1;  .global .u32 y = 2;      // at 0x100000 and 0x100004
```

A scalar load of each ends. A vector load of both is one access to eight bytes, which lie
in no single region: a fault, and undefined behaviour. Here the model is stricter than
the spec's reading of a vector load as a scalar load for each element (8.2.4); a program
meets the difference only if it relies on `y` being placed right after `x`. -/

def xmod (body : List Stmt) : Option (LModule IForm) :=
  (link PTX.Instructions.decoder (modOf
    [.var { var .global u32 "x" with init := [val (.int 1)] },
     .var { var .global u32 "y" with init := [val (.int 2)] },
     kernel ([reg u32 "%a", reg u32 "%b"] ++ body ++ [ret])])).toOption

def xlayout : Layout :=
  { windows, vars := [some ⟨0x100000, 4⟩, some ⟨0x100004, 4⟩], funcVars := [[]],
    funcs := [0x80000000] }

/-- `%a` and `%b` after `k` steps, or why a step stopped. -/
def xafter (body : List Stmt) (k : Nat) : Option (Stop ⊕ List (Option Nat)) :=
  (xmod body).bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩, layout := xlayout }
      { global := ((xlayout.image m).map (·.global)).getD {}, shared := [[]],
        frames := [[[]]] }).map fun M =>
      let rec go : Nat → Exec → Except Stop Exec
        | 0, s     => .ok s
        | k + 1, s => (Step.thread semantics m id0 s).bind (go k)
      match go k ⟨M, []⟩ with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? id0 with
        | none   => .inr []
        | some t => .inr [(t.readReg ⟨0, ⟨u32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨1, ⟨u32, 1⟩⟩).map BitVec.toNat]

example : xafter [ins "ld" ["global", "u32"] [r "%a", mem "x"],
                  ins "ld" ["global", "u32"] [r "%b", mem "y"]] 2
    = some (.inr [some 1, some 2]) := by decide +kernel
example : xafter [ins "ld" ["global", "v2", "u32"] [.braces [.ident "%a", .ident "%b"], mem "x"]] 1
    = some (.inl (.failed (.undefined (.fault .global (.unmapped 0x100000 8))))) := by
  decide +kernel

/-! ## A vector store

The kernels of `scripts/probes/vector-store.ptx`, on the module of the vector loads, with
what an RTX 5090 gave for them. `%V` holds 11223344, 55667788, 99aabbcc, ddeeff00 and `%a`
holds aabbccdd; the array `g` holds the bytes 0x80 to 0x8f. A vector store is one access
to all its bytes; of each source the low bits are stored. -/

/-- The five instructions that give `%V` and `%a` their values. -/
def sinit : List Stmt :=
  [ins "mov" ["u32"] [sel "%V" 0, n 0x11223344], ins "mov" ["u32"] [sel "%V" 1, n 0x55667788],
   ins "mov" ["u32"] [sel "%V" 2, n 0x99aabbcc], ins "mov" ["u32"] [sel "%V" 3, n 0xddeeff00],
   ins "mov" ["u32"] [r "%a", n 0xaabbccdd]]

/-- The sixteen bytes of `g` as one number, the byte at the lowest address in the low
bits, after the five instructions and then `k` steps of `body`; or why a step stopped. -/
def gafter (body : List Stmt) (k : Nat) : Option (Stop ⊕ Option Nat) :=
  (wmod (sinit ++ body)).bind fun m => (wmachine m).map fun M =>
    let rec go : Nat → Exec → Except Stop Exec
      | 0, s     => .ok s
      | k + 1, s => (Step.thread semantics m id0 s).bind (go k)
    match go (5 + k) ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    =>
      .inr ((s.machine.mem? id0 .global).bind fun mem =>
        ((mem.load 0x100000 16).toOption).map BitVec.toNat)

def gAt (off : Nat) : Operand := .brackets [.atom (.sum "g" (.int off))]

example : gafter [] 0 = some (.inr (some 0x8f8e8d8c8b8a89888786858483828180)) := by
  decide +kernel
-- The low byte of each component of a vector register.
example : gafter [ins "st" ["global", "v4", "u8"] [gm, r "%V"]] 1
    = some (.inr (some 0x8f8e8d8c8b8a89888786858400cc8844)) := by decide +kernel
-- A list with a register and a constant: a constant is not an element of a source list
-- (unit 9.7.10.11, review round 2), so the module is not linked.
example : (gafter [ins "st" ["global", "v2", "u16"] [gAt 4, .braces [.ident "%a", .imm (.int 0x1234)]]] 1).isNone
    = true := by decide +kernel
-- A list with a component and a register.
example : gafter [ins "st" ["global", "v2", "u32"] [gAt 8, .braces [.ident "%V" (some 1), .ident "%a"]]] 1
    = some (.inr (some 0xaabbccdd556677888786858483828180)) := by decide +kernel
-- A whole vector register.
example : gafter [ins "st" ["global", "v4", "u32"] [gm, r "%V"]] 1
    = some (.inr (some 0xddeeff0099aabbcc5566778811223344)) := by decide +kernel
-- The same register twice.
example : gafter [ins "st" ["global", "v2", "u32"] [gm, .braces [.ident "%a", .ident "%a"]]] 1
    = some (.inr (some 0x8f8e8d8c8b8a8988aabbccddaabbccdd)) := by decide +kernel
-- An address that is not a multiple of the size of the whole vector: undefined behaviour,
-- and a fault on the device.
example : gafter [ins "st" ["global", "v4", "u32"] [gAt 4, r "%V"]] 1
    = some (.inl (.failed (.undefined (.fault .global (.misaligned 0x100004 16))))) := by
  decide +kernel
-- Under a guard that is false nothing is stored.
example : gafter [ins "setp" ["ne", "u32"] [r "%f", n 0, n 0],
      ins "st" ["global", "v4", "u32"] [gm, r "%V"] (gd "%f")] 2
    = some (.inr (some 0x8f8e8d8c8b8a89888786858483828180)) := by decide +kernel

/-! ### The law of the vector store, applied

`st.global.v2.u32 [g+8], {%V.y, %a}`: the two sources read as 55667788 and aabbccdd, the
address evaluates to the place of `g` plus 8, and a vector of eight bytes can be stored
there. -/

def sm : LModule IForm :=
  (wmod (sinit ++ [ins "st" ["global", "v2", "u32"]
    [gAt 8, .braces [.ident "%V" (some 1), .ident "%a"]]])).get (by decide +kernel)

def ssteps : Nat → Exec → Option Exec
  | 0, s     => some s
  | k + 1, s => (Step.thread semantics sm id0 s).toOption.bind (ssteps k)

def s5 : Exec := (ssteps 5 ⟨(wmachine sm).get (by decide +kernel), []⟩).get (by decide +kernel)
def sst5 : LStmt IForm := (Step.stmt? sm s5.machine id0).get (by decide +kernel)
def sd5 : Decls := (Interp.decls? sm s5.machine id0).get (by decide +kernel)
def sth5 : Thread := (s5.machine.thread? id0).get (by decide +kernel)
def smem5 : Mem := (s5.machine.mem? id0 (Interp.locate accG 0x100008 s5).1).get (by decide +kernel)
def sreg5 : Region :=
  (smem5.region? (Interp.locate accG 0x100008 s5).2 (2 * (u32.width / 8))).get (by decide +kernel)
def fs5 : PTX.Instructions.St.VecForm :=
  { space := some .global, t := u32, addr := .var vG 8,
    srcs := [.reg wV (some 1), .reg wRa none], needs := [] }
def svals : List (BitVec u32.width) := [0x55667788, 0xaabbccdd]

/-- The state after the store: the eight bytes from `g+8` on hold the two values. -/
def s6 : Exec := Step.goNext id0 (Interp.storeVecAt id0 accG u32 2 0x100008 svals (Step.enter id0 s5))

theorem sstep5 (out : Except Failure Exec) :
    Step.Behaves semantics sm id0 s5 out ↔ out = .ok s6 := by
  have hat : Step.At sm id0 s5 sst5 sd5 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 s5 = .ok sth5 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hV : sd5.hasReg wV = true := by decide +kernel
  have hA : sd5.hasReg wRa = true := by decide +kernel
  have hr : Interp.ReadsAll sd5 id0 fs5.t s5 .wide fs5.srcs svals :=
    .cons (Interp.reads_comp (r := wV) (i := 1) (t := u32)
        (v := (0x55667788 : BitVec wV.type.base.width)) (by decide) (by decide) hV hth
        (by decide +kernel))
      (.cons (Interp.reads_reg (r := wRa) (t := u32) (v := (0xaabbccdd : BitVec wRa.type.width))
        (by decide) (by decide) hA hth (by decide +kernel)) .nil)
  have he : PTX.Instructions.Addr.EvalsTo sd5 id0 fs5.space false fs5.addr s5 accG 0x100008 :=
    PTX.Instructions.Addr.evalsTo_var (v := vG) (off := 8) (sp := .global) (base := 0x100000)
      (by decide +kernel) hth (by decide +kernel) rfl (by decide +kernel)
  have hs : Interp.StoresVec sd5 id0 accG u32 2 0x100008 s5 :=
    Interp.storesVec_of_mem (mem := smem5) (r := sreg5) (Interp.home_of_space rfl rfl _ _) hth
      (Option.some_get _).symm
      (by decide +kernel) (by decide +kernel) (Option.some_get _).symm (by decide +kernel)
  have hform : sst5.form = .stVec fs5 := by decide +kernel
  have hp : Interp.Behaves sd5 id0 (Step.program semantics sst5) (Step.enter id0 s5)
      (.ok (.next, Interp.storeVecAt id0 accG u32 2 0x100008 svals (Step.enter id0 s5))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.St.behaves_execVec fs5 (Interp.ReadsAll.enter hr)
      (PTX.Instructions.Addr.EvalsTo.enter he) (Interp.StoresVec.enter hs)
  exact Step.behaves_goNext_storeVecAt hat hp out

example : (Step.thread semantics sm id0 s5).toOption = some s6 := by decide +kernel
example : ((s6.machine.mem? id0 .global).bind fun mem => (mem.load 0x100008 8).toOption)
    = some 0xaabbccdd55667788 := by decide +kernel

end PTX.Tests.Instructions.Laws
