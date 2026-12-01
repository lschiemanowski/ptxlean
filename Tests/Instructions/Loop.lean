module

public import PTXLean.Core
public import PTXLean.Instructions
public import Tests.Instructions.Common

/-!
# A loop, for any number of rounds

The laws of `Tests/Instructions/Laws.lean` are applied there to states that were reached
with the step function. Here they are applied to a state that is only described: thread
`id` is in a call of the kernel at the head of the loop, and three registers hold `n`,
`i` and `a`. Nothing else about the state is known, and `n` is any number. This is what
`Core/Logic/After.lean`, `Instructions/Steps.lean` and `Run.Reaches` are for, and the
file is a check of them: that a proof can go round a loop with what they give.

The kernel adds up the numbers below 1000:

```
      .reg .u32 %n;  .reg .u32 %i;  .reg .u32 %acc;  .reg .pred %p;
   0  mov.u32 %n, 1000
   1  mov.u32 %i, 0
   2  mov.u32 %acc, 0
head:
   3  setp.ge.u32 %p, %i, %n
   4  @%p bra done
   5  add.u32 %acc, %acc, %i
   6  add.u32 %i, %i, 1
   7  bra head
done:
   8  ret
```

* `round`: one round of the loop, five steps, from the head back to the head.
* `leave`: the two steps that leave the loop.
* `loop`: from the head with `i ≤ n`, `5 * (n - i) + 2` steps reach `done`, with `%acc`
  larger by the sum of the numbers from `i` to below `n`; memory, the launch and the
  oracle are as they were (`Step.Kept`). By induction on `n - i`.
* `launch_ends`: the launch of the kernel ends, after 5006 steps. No step of it is
  evaluated.

The sum is in 32 bits, as the registers are (`sumFrom`).
-/

@[expose] public section

namespace PTX.Tests.Instructions.Loop

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

def kernelBody : List Stmt :=
  [reg u32 "%n", reg u32 "%i", reg u32 "%acc", reg pred "%p",
   ins "mov" ["u32"] [r "%n", n 1000], ins "mov" ["u32"] [r "%i", n 0],
   ins "mov" ["u32"] [r "%acc", n 0],
   L "head",
   ins "setp" ["ge", "u32"] [r "%p", r "%i", r "%n"], ins "bra" [] [r "done"] (gd "%p"),
   ins "add" ["u32"] [r "%acc", r "%acc", r "%i"], ins "add" ["u32"] [r "%i", r "%i", n 1],
   ins "bra" [] [r "head"],
   L "done", ret]

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelBody])).toOption).get (by decide +kernel)

/-- The kernel has no instruction that threads execute together. -/
instance : Step.Plain semantics lm := ⟨by decide +kernel⟩

/-- The kernel, and its instructions. -/
def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)
def body : List (LStmt IForm) := fn.body.get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm
theorem hbody : fn.body = some body := (Option.some_get _).symm

/-- A frame of the kernel is in `fn`. -/
theorem hfn_of {fr : Frame} (h : fr.func = 0) : lm.funcs[fr.func]? = some fn :=
  (congrArg (fun k => lm.funcs[k]?) h).trans hfn

/-- The instruction at a position. -/
def stmtAt (k : Nat) (h : (fn.body.bind (·[k]?)).isSome = true) : LStmt IForm :=
  (fn.body.bind (·[k]?)).get h

def st0 : LStmt IForm := stmtAt 0 (by decide +kernel)
def st1 : LStmt IForm := stmtAt 1 (by decide +kernel)
def st2 : LStmt IForm := stmtAt 2 (by decide +kernel)
def st3 : LStmt IForm := stmtAt 3 (by decide +kernel)
def st4 : LStmt IForm := stmtAt 4 (by decide +kernel)
def st5 : LStmt IForm := stmtAt 5 (by decide +kernel)
def st6 : LStmt IForm := stmtAt 6 (by decide +kernel)
def st7 : LStmt IForm := stmtAt 7 (by decide +kernel)
def st8 : LStmt IForm := stmtAt 8 (by decide +kernel)

abbrev rN : RegRef := ⟨0, ⟨u32, 1⟩⟩
abbrev rI : RegRef := ⟨1, ⟨u32, 1⟩⟩
abbrev rAcc : RegRef := ⟨2, ⟨u32, 1⟩⟩
abbrev rP : RegRef := ⟨3, ⟨pred, 1⟩⟩

/-- The sum of `k` numbers from `i` on, in 32 bits. -/
def sumFrom (i : BitVec 32) : Nat → BitVec 32
  | 0     => 0
  | k + 1 => i + sumFrom (i + 1) k

/-- **What is known of the frame**: it is of the kernel, at position `pc`, in its first
phase, and the three registers hold `n`, `i` and `a`. -/
structure Inv (fr : Frame) (pc : Nat) (n i a : BitVec 32) : Prop where
  func  : fr.func = 0
  pc    : fr.pc = pc
  phase : fr.phase = 0
  n     : fr.readReg rN = some n
  i     : fr.readReg rI = some i
  acc   : fr.readReg rAcc = some a

/-- Where a frame is after a step that writes a register and goes on. -/
theorem pos_write {fr : Frame} {k : Nat} (hf : fr.func = 0) (hp : fr.pc = k) (r : RegRef)
    (v : BitVec r.type.width) :
    (fr.writeReg r v).advance.func = 0 ∧ (fr.writeReg r v).advance.pc = k + 1 :=
  ⟨(Frame.func_writeReg _ _ _).trans hf, congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans hp)⟩

/-- A thread whose frame is of the kernel is at the instruction at its position. -/
theorem at_ {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame}
    (h : Step.InCall s id fr rest) {k : Nat} (hf : fr.func = 0) (hp : fr.pc = k)
    (hph : fr.phase = 0) (hk : (fn.body.bind (·[k]?)).isSome = true) :
    Step.At lm id s (stmtAt k hk) (Decls.of lm fn (stmtAt k hk).config) := by
  refine h.at hph (hfn_of hf) ?_
  rw [hp]
  exact (Option.some_get _).symm

/-! ## What the frame has after a step -/

namespace Inv

variable {fr : Frame} {k : Nat} {n i a : BitVec 32}

/-- After a step that writes another register. -/
theorem other (inv : Inv fr k n i a) (r : RegRef) (v : BitVec r.type.width)
    (h0 : r.id ≠ 0) (h1 : r.id ≠ 1) (h2 : r.id ≠ 2) :
    Inv ((fr.writeReg r v).advance) (k + 1) n i a :=
  ⟨by simp [inv.func], by simp [inv.pc], by simp,
   by rw [Frame.readReg_advance, Frame.readReg_writeReg_of_ne _ _ _ _ h0]; exact inv.n,
   by rw [Frame.readReg_advance, Frame.readReg_writeReg_of_ne _ _ _ _ h1]; exact inv.i,
   by rw [Frame.readReg_advance, Frame.readReg_writeReg_of_ne _ _ _ _ h2]; exact inv.acc⟩

/-- After a step that writes `%acc`. -/
theorem setAcc (inv : Inv fr k n i a) (v : BitVec rAcc.type.width) :
    Inv ((fr.writeReg rAcc v).advance) (k + 1) n i v :=
  ⟨(Frame.func_writeReg _ _ _).trans inv.func,
   congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans inv.pc), rfl,
   (Frame.readReg_writeReg_of_ne fr rAcc rN v (by decide)).trans inv.n,
   (Frame.readReg_writeReg_of_ne fr rAcc rI v (by decide)).trans inv.i,
   Frame.readReg_writeReg_same fr rAcc v (by decide)⟩

/-- After a step that writes `%i`. -/
theorem setI (inv : Inv fr k n i a) (v : BitVec rI.type.width) :
    Inv ((fr.writeReg rI v).advance) (k + 1) n v a :=
  ⟨(Frame.func_writeReg _ _ _).trans inv.func,
   congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans inv.pc), rfl,
   (Frame.readReg_writeReg_of_ne fr rI rN v (by decide)).trans inv.n,
   Frame.readReg_writeReg_same fr rI v (by decide),
   (Frame.readReg_writeReg_of_ne fr rI rAcc v (by decide)).trans inv.acc⟩

/-- After a step that only goes on, and after a jump. -/
theorem next (inv : Inv fr k n i a) : Inv fr.advance (k + 1) n i a :=
  ⟨inv.func, congrArg (· + 1) inv.pc, rfl, inv.n, inv.i, inv.acc⟩

theorem jump (inv : Inv fr k n i a) (pc : Nat) : Inv (fr.jump pc) pc n i a :=
  ⟨inv.func, rfl, rfl, inv.n, inv.i, inv.acc⟩

end Inv

/-- `setp.ge.u32` compares the two numbers. -/
theorem holds_ge (x y : BitVec 32) :
    PTX.Instructions.Setp.holds .ge false u32 x y = decide (y.toNat ≤ x.toNat) := by
  show PTX.Instructions.Setp.Cmp.onInt .ge (x.toNat : Int) (y.toNat : Int) = _
  simp [PTX.Instructions.Setp.Cmp.onInt]

/-- A 32-bit register of the frame reads as what the frame has. -/
theorem reads32 {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame} {d : Decls}
    (h : Step.InCall s id fr rest) (r : RegRef) (hty : r.type = ⟨u32, 1⟩)
    (hr : d.hasReg r = true) {v : BitVec r.type.width} (hv : fr.readReg r = some v) :
    Interp.Reads d id u32 (.reg r none) s (u32.narrow v) :=
  h.reads_reg (by rw [hty]) (by rw [hty]; decide) hr hv

section Steps

variable {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame} {n i a : BitVec 32}

/-- The two steps at the head: the comparison, and the frame after it with `%p` set
accordingly. -/
theorem compare (h : Step.InCall s id fr rest) (inv : Inv fr 3 n i a) :
    ∃ s' fr', Run.Reaches semantics lm id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 4 n i a ∧ Step.Kept id s s' ∧
      fr'.readReg rP = some (BitVec.ofBool (decide (n.toNat ≤ i.toNat))) := by
  have hat : Step.At lm id s st3 (Decls.of lm fn st3.config) :=
    at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Setp.step
    { cmp := .ge, ftz := false, t := u32, p := .reg rP none, q := none, a := .reg rI none,
      b := .reg rN none, comb := none }
    (r := rP) (x := i) (y := n) h hat (Step.guardHolds_of_none (by decide +kernel) s)
    (by decide +kernel) rfl rfl rfl
    (reads32 h rI rfl (by decide +kernel) inv.i)
    (reads32 h rN rfl (by decide +kernel) inv.n)
    (h.writes_reg (r := rP) rfl (by decide) (by decide +kernel))
  refine ⟨s1, _, Run.Reaches.step h.running hb, h1, inv.other rP _ (by decide) (by decide)
    (by decide), k1, ?_⟩
  rw [Frame.readReg_advance, Frame.readReg_writeReg_same _ rP _ (by decide), holds_ge]
  rfl

/-- **One round of the loop**: with `i` below `n`, five steps lead from the head back to
the head, with `i` one larger and `%acc` larger by `i`. -/
theorem round (h : Step.InCall s id fr rest) (inv : Inv fr 3 n i a) (hlt : i.toNat < n.toNat) :
    ∃ s' fr', Run.Reaches semantics lm id 5 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 3 n (i + 1) (a + i) ∧ Step.Kept id s s' := by
  obtain ⟨s1, fr1, r1, h1, inv1, k1, hp1⟩ := compare h inv
  rw [decide_eq_false (Nat.not_le.mpr hlt)] at hp1
  -- 4: `@%p bra done`, skipped
  have hat4 : Step.At lm id s1 st4 (Decls.of lm fn st4.config) :=
    at_ h1 inv1.func inv1.pc inv1.phase _
  have hg4 : Step.GuardFails (Decls.of lm fn st4.config) id st4.guard s1 := by
    rw [show st4.guard = some (.reg rP, false) by decide +kernel]
    exact h1.guardFails_reg rfl (by decide) (by decide +kernel) hp1 (by decide)
  obtain ⟨s2, hb2, h2, k2⟩ := h1.step_skip (sem := semantics) hat4 hg4
  have inv2 := inv1.next
  -- 5: `add.u32 %acc, %acc, %i`
  have hat5 : Step.At lm id s2 st5 (Decls.of lm fn st5.config) :=
    at_ h2 inv2.func inv2.pc inv2.phase _
  obtain ⟨s3, hb3, h3, k3⟩ := PTX.Instructions.Add.step
    ⟨u32, false, .reg rAcc none, .reg rAcc none, .reg rI none⟩ (r := rAcc) (x := a) (y := i)
    h2 hat5 (Step.guardHolds_of_none (by decide +kernel) s2) (by decide +kernel) rfl
    (reads32 h2 rAcc rfl (by decide +kernel) inv2.acc)
    (reads32 h2 rI rfl (by decide +kernel) inv2.i)
    (h2.writes_reg (r := rAcc) rfl (by decide) (by decide +kernel))
  have inv3 : Inv _ 6 n i (a + i) := inv2.setAcc _
  -- 6: `add.u32 %i, %i, 1`
  have hat6 : Step.At lm id s3 st6 (Decls.of lm fn st6.config) :=
    at_ h3 inv3.func inv3.pc inv3.phase _
  obtain ⟨s4, hb4, h4, k4⟩ := PTX.Instructions.Add.step
    ⟨u32, false, .reg rI none, .reg rI none, .imm (.s64 1)⟩ (r := rI) (x := i) (y := 1)
    h3 hat6 (Step.guardHolds_of_none (by decide +kernel) s3) (by decide +kernel) rfl
    (reads32 h3 rI rfl (by decide +kernel) inv3.i)
    (Interp.reads_imm (by decide +kernel))
    (h3.writes_reg (r := rI) rfl (by decide) (by decide +kernel))
  have inv4 : Inv _ 7 n (i + 1) (a + i) := inv3.setI _
  -- 7: `bra head`
  have hat7 : Step.At lm id s4 st7 (Decls.of lm fn st7.config) :=
    at_ h4 inv4.func inv4.pc inv4.phase _
  obtain ⟨s5, hb5, h5, k5⟩ := PTX.Instructions.Bra.step ⟨false, 3⟩ h4 hat7
    (Step.guardHolds_of_none (by decide +kernel) s4) (by decide +kernel)
    (hfn_of inv4.func) hbody (by decide +kernel)
  exact ⟨s5, _, (((r1.trans (Run.Reaches.step h1.running hb2)).trans
      (Run.Reaches.step h2.running hb3)).trans (Run.Reaches.step h3.running hb4)).trans
      (Run.Reaches.step h4.running hb5),
    h5, inv4.jump 3, (((k1.trans k2).trans k3).trans k4).trans k5⟩

/-- **Leaving the loop**: with `i` not below `n`, two steps lead from the head to
`done`. -/
theorem leave (h : Step.InCall s id fr rest) (inv : Inv fr 3 n i a) (hge : n.toNat ≤ i.toNat) :
    ∃ s' fr', Run.Reaches semantics lm id 2 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 8 n i a ∧ Step.Kept id s s' := by
  obtain ⟨s1, fr1, r1, h1, inv1, k1, hp1⟩ := compare h inv
  rw [decide_eq_true hge] at hp1
  -- 4: `@%p bra done`, taken
  have hat4 : Step.At lm id s1 st4 (Decls.of lm fn st4.config) :=
    at_ h1 inv1.func inv1.pc inv1.phase _
  have hg4 : Step.GuardHolds (Decls.of lm fn st4.config) id st4.guard s1 := by
    rw [show st4.guard = some (.reg rP, false) by decide +kernel]
    exact h1.guardHolds_reg rfl (by decide) (by decide +kernel) hp1 (by decide)
  obtain ⟨s2, hb2, h2, k2⟩ := PTX.Instructions.Bra.step ⟨false, 8⟩ h1 hat4 hg4
    (by decide +kernel) (hfn_of inv1.func) hbody (by decide +kernel)
  exact ⟨s2, _, r1.trans (Run.Reaches.step h1.running hb2), h2, inv1.jump 8, k1.trans k2⟩

end Steps

/-- **The loop.** From the head with `k` numbers left before `n`, `5 * k + 2` steps reach
`done`, with `%acc` larger by the sum of those numbers, and everything but the thread as
it was. -/
theorem loop {id : ThreadId} {rest : List Frame} {n : BitVec 32} (k : Nat) :
    ∀ {s : Exec} {fr : Frame} {i a : BitVec 32}, Step.InCall s id fr rest → Inv fr 3 n i a →
      i.toNat + k = n.toNat →
      ∃ s' fr', Run.Reaches semantics lm id (5 * k + 2) s s' ∧ Step.InCall s' id fr' rest ∧
        Inv fr' 8 n n (a + sumFrom i k) ∧ Step.Kept id s s' := by
  induction k with
  | zero =>
    intro s fr i a h inv hk
    have e : i = n := BitVec.eq_of_toNat_eq (by omega)
    subst e
    obtain ⟨s', fr', r, h', inv', kept⟩ := leave h inv (Nat.le_refl _)
    exact ⟨s', fr', r, h', by simpa [sumFrom] using inv', kept⟩
  | succ k ih =>
    intro s fr i a h inv hk
    obtain ⟨s1, fr1, r1, h1, inv1, k1⟩ := round h inv (by omega)
    have hi : (i + 1).toNat + k = n.toNat := by
      have := n.isLt
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
      simp; omega
    obtain ⟨s2, fr2, r2, h2, inv2, k2⟩ := ih h1 inv1 hi
    refine ⟨s2, fr2, ?_, h2, ?_, k1.trans k2⟩
    · have r := r1.trans r2
      rwa [show 5 + (5 * k + 2) = 5 * (k + 1) + 2 by omega] at r
    · rw [sumFrom, ← BitVec.add_assoc]
      exact inv2

/-! ## The launch -/

section Launch

variable {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame}

/-- **Before the loop**: three steps from the first instruction to the head, with the
registers set. -/
theorem first (h : Step.InCall s id fr rest) (hf : fr.func = 0) (hp : fr.pc = 0)
    (hph : fr.phase = 0) :
    ∃ s' fr', Run.Reaches semantics lm id 3 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 3 1000 0 0 ∧ Step.Kept id s s' := by
  -- 0: `mov.u32 %n, 1000`
  have hat0 : Step.At lm id s st0 (Decls.of lm fn st0.config) := at_ h hf hp hph _
  obtain ⟨s1, hb1, h1, k1⟩ := PTX.Instructions.Mov.step ⟨u32, .reg rN none, .imm (.s64 1000)⟩
    (r := rN) (x := 1000) h hat0 (Step.guardHolds_of_none (by decide +kernel) s)
    (by decide +kernel) rfl (Interp.reads_imm (by decide +kernel)) (Interp.holds_imm _ _)
    (h.writes_reg (r := rN) rfl (by decide) (by decide +kernel))
  obtain ⟨hf1, hp1⟩ := pos_write hf hp rN (u32.widen _ 1000)
  have hN1 := Frame.readReg_writeReg_same fr rN (u32.widen _ 1000) (by decide)
  -- 1: `mov.u32 %i, 0`
  have hat1 : Step.At lm id s1 st1 (Decls.of lm fn st1.config) := at_ h1 hf1 hp1 rfl _
  obtain ⟨s2, hb2, h2, k2⟩ := PTX.Instructions.Mov.step ⟨u32, .reg rI none, .imm (.s64 0)⟩
    (r := rI) (x := 0) h1 hat1 (Step.guardHolds_of_none (by decide +kernel) s1)
    (by decide +kernel) rfl (Interp.reads_imm (by decide +kernel)) (Interp.holds_imm _ _)
    (h1.writes_reg (r := rI) rfl (by decide) (by decide +kernel))
  obtain ⟨hf2, hp2⟩ := pos_write hf1 hp1 rI (u32.widen _ 0)
  have hN2 := (Frame.readReg_writeReg_of_ne _ rI rN (u32.widen _ 0) (by decide)).trans hN1
  have hI2 := Frame.readReg_writeReg_same (fr.writeReg rN (u32.widen _ 1000)).advance rI
    (u32.widen _ 0) (by decide)
  -- 2: `mov.u32 %acc, 0`
  have hat2 : Step.At lm id s2 st2 (Decls.of lm fn st2.config) := at_ h2 hf2 hp2 rfl _
  obtain ⟨s3, hb3, h3, k3⟩ := PTX.Instructions.Mov.step ⟨u32, .reg rAcc none, .imm (.s64 0)⟩
    (r := rAcc) (x := 0) h2 hat2 (Step.guardHolds_of_none (by decide +kernel) s2)
    (by decide +kernel) rfl (Interp.reads_imm (by decide +kernel)) (Interp.holds_imm _ _)
    (h2.writes_reg (r := rAcc) rfl (by decide) (by decide +kernel))
  obtain ⟨hf3, hp3⟩ := pos_write hf2 hp2 rAcc (u32.widen _ 0)
  exact ⟨s3, _, ((Run.Reaches.step h.running hb1).trans (Run.Reaches.step h1.running hb2)).trans
      (Run.Reaches.step h2.running hb3), h3,
    ⟨hf3, hp3, rfl,
     (Frame.readReg_writeReg_of_ne _ rAcc rN (u32.widen _ 0) (by decide)).trans hN2,
     (Frame.readReg_writeReg_of_ne _ rAcc rI (u32.widen _ 0) (by decide)).trans hI2,
     Frame.readReg_writeReg_same _ rAcc (u32.widen _ 0) (by decide)⟩,
    (k1.trans k2).trans k3⟩

/-- **The return**: one step from `done`, and the thread has exited. -/
theorem last {n i a : BitVec 32} (h : Step.InCall s id fr []) (inv : Inv fr 8 n i a) :
    ∃ s', Run.Reaches semantics lm id 1 s s' ∧ s'.machine.running id = false ∧
      Step.Kept id s s' := by
  have hat8 : Step.At lm id s st8 (Decls.of lm fn st8.config) :=
    at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb1, hr1, k1⟩ := PTX.Instructions.Ret.step .ret h hat8
    (Step.guardHolds_of_none (by decide +kernel) s) (by decide +kernel)
  exact ⟨s1, Run.Reaches.step h.running hb1, hr1, k1⟩

end Launch

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def start : Start := { shared := [[]], frames := [[[]]] }

/-- One thread, at the first instruction, with no register written. -/
def M0 : Machine := (Machine.init lm launch start).get (by decide +kernel)

def id0 : ThreadId := ⟨0, 0⟩

theorem hinit : Machine.init lm launch start = some M0 := (Option.some_get _).symm

/-- At the start the thread is in a call of the kernel, at its first instruction. -/
theorem inCall_start (o : List Nat) : Step.InCall ⟨M0, o⟩ id0 (Frame.new 0 []) [] :=
  ⟨(M0.thread? id0).get (by decide +kernel), (Option.some_get _).symm, by decide +kernel⟩

/-- **Up to the return**: 5005 steps, and `%acc` holds the sum of the numbers below
1000. Under any oracle; memory, the launch and the oracle are as at the start. -/
theorem before_ret (o : List Nat) :
    ∃ s' fr', Run.Reaches semantics lm id0 5005 ⟨M0, o⟩ s' ∧ Step.InCall s' id0 fr' [] ∧
      Inv fr' 8 1000 1000 (sumFrom 0 1000) ∧ Step.Kept id0 ⟨M0, o⟩ s' := by
  obtain ⟨s1, fr1, r1, h1, inv1, k1⟩ := first (inCall_start o) rfl rfl rfl
  obtain ⟨s2, fr2, r2, h2, inv2, k2⟩ := loop (n := 1000) 1000 h1 inv1 (by decide)
  exact ⟨s2, fr2, r1.trans r2, h2, by simpa using inv2, k1.trans k2⟩

/-- **The launch ends**, after 5006 steps, and leaves memory and the oracle as they
were. -/
theorem launch_ends (o : List Nat) :
    ∃ s', Run.Ends semantics lm ⟨M0, o⟩ s' ∧ Step.Kept id0 ⟨M0, o⟩ s' := by
  obtain ⟨s1, fr1, r1, h1, inv1, k1⟩ := before_ret o
  obtain ⟨s2, r2, hr2, k2⟩ := last h1 inv1
  have kept := k1.trans k2
  exact ⟨s2, (r1.trans r2).ends (Run.done_of_sole (kept.sole (Run.sole_of_init hinit rfl rfl)) hr2),
    kept⟩

/-- The sum of the numbers below 1000. -/
theorem sum_value : sumFrom 0 1000 = 499500 := by decide +kernel

/-! ## The first rounds, by the step function

What `first` and `round` say of the frame is what the step function computes. -/

/-- The position and the registers `%n`, `%i`, `%acc` after `k` steps of the launch. -/
def after (k : Nat) : Option (Nat × Option (BitVec 32) × Option (BitVec 32) × Option (BitVec 32)) :=
  (Run.exec semantics lm (List.replicate k id0) ⟨M0, []⟩).toOption.bind fun s =>
    (s.machine.thread? id0).bind fun t => t.top?.map fun f =>
      (f.pc, f.readReg rN, f.readReg rI, f.readReg rAcc)

example : after 3 = some (3, some 1000, some 0, some 0) := by decide +kernel
example : after 8 = some (3, some 1000, some 1, some 0) := by decide +kernel
example : after 13 = some (3, some 1000, some 2, some 1) := by decide +kernel
example : after 18 = some (3, some 1000, some 3, some 3) := by decide +kernel

end PTX.Tests.Instructions.Loop
