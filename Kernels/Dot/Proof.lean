module

public import Kernels.Dot.Contract

/-!
# The dot product, one thread: the proof

`correct : Correct` (`Kernels/Dot/Contract.lean`), and `correct_all`: under the same
conditions every way the launch ends is that one, and no behaviour of it fails.

The proof follows the thread from the start of the launch to its return, with what
`Core/Logic/After.lean`, `Core/Logic/Launch.lean` and `Instructions/Steps.lean` give: what
is carried from step to step is the frame of the thread (`Step.InCall`), that global
memory lies outside the windows (`Step.GlobalApart`), and that the memories, the launch
record, the oracle and the other threads are as they were (`Step.Kept`).

* **The kernel, taken apart**: its function, its instructions by position, and the form
  each decodes to. These are facts about one closed term and are checked by evaluation.
* **What the launch gives** (`start`): the thread is in a call of the kernel at its first
  instruction; the four parameters have places in parameter memory, which holds the
  arguments there (`Params`).
* **Before the loop** (`first`): six steps load the arguments and clear the counter and
  the sum.
* **One round** (`round`): nine steps load an element of each array, add their product to
  the sum with one rounding, and move on. **Leaving** (`leave`): two steps.
* **The loop** (`loop`), by induction on the elements left: the sum in the register goes
  through `fold`, and global memory is not written.
* **After the loop** (`last`): the store and the return.

What the frame has is `Inv`: its position and the six registers that live across a round.

Nothing here evaluates a step of the kernel.
-/

@[expose] public section

namespace PTX.Kernels.Dot

open DataType
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

/-! ## The kernel, taken apart -/

theorem funcs_length : linked.funcs.length = 1 := by decide +kernel

/-- The kernel has no instruction that threads execute together: every step of a launch
of it is a step of one thread (`Step.Plain`). -/
instance plain : Step.Plain semantics linked := ⟨by decide +kernel⟩

/-- The kernel, and its instructions. -/
def fn : LFunction IForm := (linked.funcs[0]?).get (by decide +kernel)
def body : List (LStmt IForm) := fn.body.get (by decide +kernel)

theorem hfn : linked.funcs[0]? = some fn := (Option.some_get _).symm
theorem hbody : fn.body = some body := (Option.some_get _).symm

/-- A frame of the kernel is in `fn`. -/
theorem hfn_of {fr : Frame} (h : fr.func = 0) : linked.funcs[fr.func]? = some fn :=
  (congrArg (fun k => linked.funcs[k]?) h).trans hfn

theorem body_length : body.length = 17 := by decide +kernel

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
def st9 : LStmt IForm := stmtAt 9 (by decide +kernel)
def st10 : LStmt IForm := stmtAt 10 (by decide +kernel)
def st11 : LStmt IForm := stmtAt 11 (by decide +kernel)
def st12 : LStmt IForm := stmtAt 12 (by decide +kernel)
def st13 : LStmt IForm := stmtAt 13 (by decide +kernel)
def st14 : LStmt IForm := stmtAt 14 (by decide +kernel)
def st15 : LStmt IForm := stmtAt 15 (by decide +kernel)
def st16 : LStmt IForm := stmtAt 16 (by decide +kernel)

/-- The registers: `%px`, `%py`, `%po`, `%n`, `%i`, `%a`, `%b`, `%s`, `%p`. -/
abbrev rPx : RegRef := ⟨0, ⟨u64, 1⟩⟩
abbrev rPy : RegRef := ⟨1, ⟨u64, 1⟩⟩
abbrev rPo : RegRef := ⟨2, ⟨u64, 1⟩⟩
abbrev rN : RegRef := ⟨3, ⟨u32, 1⟩⟩
abbrev rI : RegRef := ⟨4, ⟨u32, 1⟩⟩
abbrev rA : RegRef := ⟨5, ⟨f32, 1⟩⟩
abbrev rB : RegRef := ⟨6, ⟨f32, 1⟩⟩
abbrev rS : RegRef := ⟨7, ⟨f32, 1⟩⟩
abbrev rP : RegRef := ⟨8, ⟨pred, 1⟩⟩

/-- The parameters: `x`, `y`, `out`, `n`. -/
abbrev vX : VarRef := ⟨.function, 0, .param⟩
abbrev vY : VarRef := ⟨.function, 1, .param⟩
abbrev vOut : VarRef := ⟨.function, 2, .param⟩
abbrev vN : VarRef := ⟨.function, 3, .param⟩

/-- The forms the instructions decode to. -/
def fLdX : PTX.Instructions.Ld.Form := ⟨some .param, false, u64, .reg rPx none, .var vX 0, []⟩
def fLdY : PTX.Instructions.Ld.Form := ⟨some .param, false, u64, .reg rPy none, .var vY 0, []⟩
def fLdOut : PTX.Instructions.Ld.Form := ⟨some .param, false, u64, .reg rPo none, .var vOut 0, []⟩
def fLdN : PTX.Instructions.Ld.Form := ⟨some .param, false, u32, .reg rN none, .var vN 0, []⟩
def fMovI : PTX.Instructions.Mov.Form := ⟨u32, .reg rI none, .imm (.s64 0)⟩
def fMovS : PTX.Instructions.Mov.Form := ⟨f32, .reg rS none, .imm (.f32 0)⟩
def fSetp : PTX.Instructions.Setp.Form :=
  { cmp := .ge, ftz := false, t := u32, p := .reg rP none, q := none, a := .reg rI none,
    b := .reg rN none, comb := none }
def fBraDone : PTX.Instructions.Bra.Form := ⟨false, 15⟩
def fLdA : PTX.Instructions.Ld.Form := ⟨some .global, false, f32, .reg rA none, .reg rPx 0, []⟩
def fLdB : PTX.Instructions.Ld.Form := ⟨some .global, false, f32, .reg rB none, .reg rPy 0, []⟩
def fFma : PTX.Instructions.Fma.Form :=
  { rnd := .rn, ftz := false, sat := false, t := f32, dst := .reg rS none, a := .reg rA none,
    b := .reg rB none, c := .reg rS none }
def fAddPx : PTX.Instructions.Add.Form := ⟨u64, false, .reg rPx none, .reg rPx none, .imm (.s64 4)⟩
def fAddPy : PTX.Instructions.Add.Form := ⟨u64, false, .reg rPy none, .reg rPy none, .imm (.s64 4)⟩
def fAddI : PTX.Instructions.Add.Form := ⟨u32, false, .reg rI none, .reg rI none, .imm (.s64 1)⟩
def fBraHead : PTX.Instructions.Bra.Form := ⟨false, 6⟩
def fSt : PTX.Instructions.St.Form := ⟨some .global, f32, .reg rPo 0, .reg rS none, []⟩

theorem form0 : st0.form = .ld fLdX := by decide +kernel
theorem form1 : st1.form = .ld fLdY := by decide +kernel
theorem form2 : st2.form = .ld fLdOut := by decide +kernel
theorem form3 : st3.form = .ld fLdN := by decide +kernel
theorem form4 : st4.form = .mov fMovI := by decide +kernel
theorem form5 : st5.form = .mov fMovS := by decide +kernel
theorem form6 : st6.form = .setp fSetp := by decide +kernel
theorem form7 : st7.form = .bra fBraDone := by decide +kernel
theorem form8 : st8.form = .ld fLdA := by decide +kernel
theorem form9 : st9.form = .ld fLdB := by decide +kernel
theorem form10 : st10.form = .fma fFma := by decide +kernel
theorem form11 : st11.form = .add fAddPx := by decide +kernel
theorem form12 : st12.form = .add fAddPy := by decide +kernel
theorem form13 : st13.form = .add fAddI := by decide +kernel
theorem form14 : st14.form = .bra fBraHead := by decide +kernel
theorem form15 : st15.form = .st fSt := by decide +kernel
theorem form16 : st16.form = .ret .ret := by decide +kernel

theorem guard0 : st0.guard = none := by decide +kernel
theorem guard1 : st1.guard = none := by decide +kernel
theorem guard2 : st2.guard = none := by decide +kernel
theorem guard3 : st3.guard = none := by decide +kernel
theorem guard4 : st4.guard = none := by decide +kernel
theorem guard5 : st5.guard = none := by decide +kernel
theorem guard6 : st6.guard = none := by decide +kernel
theorem guard7 : st7.guard = some (.reg rP, false) := by decide +kernel
theorem guard8 : st8.guard = none := by decide +kernel
theorem guard9 : st9.guard = none := by decide +kernel
theorem guard10 : st10.guard = none := by decide +kernel
theorem guard11 : st11.guard = none := by decide +kernel
theorem guard12 : st12.guard = none := by decide +kernel
theorem guard13 : st13.guard = none := by decide +kernel
theorem guard14 : st14.guard = none := by decide +kernel
theorem guard15 : st15.guard = none := by decide +kernel
theorem guard16 : st16.guard = none := by decide +kernel

/-- The registers of the kernel, by number. -/
theorem regs_eq : fn.regs = [⟨u64, 1⟩, ⟨u64, 1⟩, ⟨u64, 1⟩, ⟨u32, 1⟩, ⟨u32, 1⟩, ⟨f32, 1⟩,
    ⟨f32, 1⟩, ⟨f32, 1⟩, ⟨pred, 1⟩] := by decide +kernel

/-- The parameters of the kernel, and the variables they are. -/
theorem params_eq : fn.params = [.var vX, .var vY, .var vOut, .var vN] := by decide +kernel
theorem vars_length : fn.vars.length = 4 := by decide +kernel
theorem vars_space : fn.vars.map (·.space) = [.param, .param, .param, .param] := by
  decide +kernel
theorem vars_size : fn.vars.map (·.size?) = [some 8, some 8, some 8, some 4] := by
  decide +kernel
theorem vars_align : fn.vars.map (·.decl.alignment.getD 1) = [8, 8, 8, 4] := by decide +kernel
theorem vars_inFrame : fn.vars.zipIdx.map (fun (v, i) => fn.inFrame i v) =
    [false, false, false, false] := by decide +kernel
theorem address_bits : linked.config.addressSize.bits = 64 := by decide +kernel

/-- Of each parameter: that it does not live in the frame, its size and its alignment. -/
theorem var0 : fn.vars[0]?.map (fun v => (fn.inFrame 0 v, v.size?, v.decl.alignment.getD 1))
    = some (false, some 8, 8) := by decide +kernel
theorem var1 : fn.vars[1]?.map (fun v => (fn.inFrame 1 v, v.size?, v.decl.alignment.getD 1))
    = some (false, some 8, 8) := by decide +kernel
theorem var2 : fn.vars[2]?.map (fun v => (fn.inFrame 2 v, v.size?, v.decl.alignment.getD 1))
    = some (false, some 8, 8) := by decide +kernel
theorem var3 : fn.vars[3]?.map (fun v => (fn.inFrame 3 v, v.size?, v.decl.alignment.getD 1))
    = some (false, some 4, 4) := by decide +kernel

/-- The parameters are declared where they are loaded. -/
theorem hasVar0 : (Decls.of linked fn st0.config).hasVar vX = true := by decide +kernel
theorem hasVar1 : (Decls.of linked fn st1.config).hasVar vY = true := by decide +kernel
theorem hasVar2 : (Decls.of linked fn st2.config).hasVar vOut = true := by decide +kernel
theorem hasVar3 : (Decls.of linked fn st3.config).hasVar vN = true := by decide +kernel

/-- The declarations at an instruction of the kernel. -/
abbrev declsAt (st : LStmt IForm) : Decls := Decls.of linked fn st.config

/-- A register of the kernel is declared, wherever the instruction stands. -/
theorem hasReg (cfg : Config) (r : RegRef) (h : (fn.regs[r.id]? == some r.type) = true) :
    (Decls.of linked fn cfg).hasReg r = true := h

/-- A thread whose frame is of the kernel is at the instruction at its position. -/
theorem at_ {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame}
    (h : Step.InCall s id fr rest) {k : Nat} (hf : fr.func = 0) (hp : fr.pc = k)
    (hph : fr.phase = 0) (hk : (fn.body.bind (·[k]?)).isSome = true) :
    Step.At linked id s (stmtAt k hk) (declsAt (stmtAt k hk)) := by
  refine h.at hph (hfn_of hf) ?_
  rw [hp]
  exact (Option.some_get _).symm

/-! ## What the frame has -/

/-- **What is known of the frame**: it is of the kernel, at position `pc`, in its first
phase, and the registers `%px`, `%py`, `%po`, `%n`, `%i` and `%s` hold these values. -/
structure Inv (fr : Frame) (pc : Nat) (px py po : BitVec 64) (n i acc : BitVec 32) : Prop where
  func  : fr.func = 0
  pc    : fr.pc = pc
  phase : fr.phase = 0
  px    : fr.readReg rPx = some px
  py    : fr.readReg rPy = some py
  po    : fr.readReg rPo = some po
  n     : fr.readReg rN = some n
  i     : fr.readReg rI = some i
  acc   : fr.readReg rS = some acc

namespace Inv

variable {fr : Frame} {k : Nat} {px py po : BitVec 64} {n i acc : BitVec 32}

/-- After a step that writes one of `%a`, `%b`, `%p`. -/
theorem other (inv : Inv fr k px py po n i acc) (r : RegRef) (v : BitVec r.type.width)
    (h0 : r.id ≠ 0) (h1 : r.id ≠ 1) (h2 : r.id ≠ 2) (h3 : r.id ≠ 3) (h4 : r.id ≠ 4)
    (h7 : r.id ≠ 7) : Inv ((fr.writeReg r v).advance) (k + 1) px py po n i acc :=
  ⟨(Frame.func_writeReg _ _ _).trans inv.func,
   congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans inv.pc), rfl,
   (Frame.readReg_writeReg_of_ne fr r rPx v h0).trans inv.px,
   (Frame.readReg_writeReg_of_ne fr r rPy v h1).trans inv.py,
   (Frame.readReg_writeReg_of_ne fr r rPo v h2).trans inv.po,
   (Frame.readReg_writeReg_of_ne fr r rN v h3).trans inv.n,
   (Frame.readReg_writeReg_of_ne fr r rI v h4).trans inv.i,
   (Frame.readReg_writeReg_of_ne fr r rS v h7).trans inv.acc⟩

theorem setPx (inv : Inv fr k px py po n i acc) (v : BitVec rPx.type.width) :
    Inv ((fr.writeReg rPx v).advance) (k + 1) v py po n i acc :=
  ⟨(Frame.func_writeReg _ _ _).trans inv.func,
   congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans inv.pc), rfl,
   Frame.readReg_writeReg_same fr rPx v (by decide),
   (Frame.readReg_writeReg_of_ne fr rPx rPy v (by decide)).trans inv.py,
   (Frame.readReg_writeReg_of_ne fr rPx rPo v (by decide)).trans inv.po,
   (Frame.readReg_writeReg_of_ne fr rPx rN v (by decide)).trans inv.n,
   (Frame.readReg_writeReg_of_ne fr rPx rI v (by decide)).trans inv.i,
   (Frame.readReg_writeReg_of_ne fr rPx rS v (by decide)).trans inv.acc⟩

theorem setPy (inv : Inv fr k px py po n i acc) (v : BitVec rPy.type.width) :
    Inv ((fr.writeReg rPy v).advance) (k + 1) px v po n i acc :=
  ⟨(Frame.func_writeReg _ _ _).trans inv.func,
   congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans inv.pc), rfl,
   (Frame.readReg_writeReg_of_ne fr rPy rPx v (by decide)).trans inv.px,
   Frame.readReg_writeReg_same fr rPy v (by decide),
   (Frame.readReg_writeReg_of_ne fr rPy rPo v (by decide)).trans inv.po,
   (Frame.readReg_writeReg_of_ne fr rPy rN v (by decide)).trans inv.n,
   (Frame.readReg_writeReg_of_ne fr rPy rI v (by decide)).trans inv.i,
   (Frame.readReg_writeReg_of_ne fr rPy rS v (by decide)).trans inv.acc⟩

theorem setI (inv : Inv fr k px py po n i acc) (v : BitVec rI.type.width) :
    Inv ((fr.writeReg rI v).advance) (k + 1) px py po n v acc :=
  ⟨(Frame.func_writeReg _ _ _).trans inv.func,
   congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans inv.pc), rfl,
   (Frame.readReg_writeReg_of_ne fr rI rPx v (by decide)).trans inv.px,
   (Frame.readReg_writeReg_of_ne fr rI rPy v (by decide)).trans inv.py,
   (Frame.readReg_writeReg_of_ne fr rI rPo v (by decide)).trans inv.po,
   (Frame.readReg_writeReg_of_ne fr rI rN v (by decide)).trans inv.n,
   Frame.readReg_writeReg_same fr rI v (by decide),
   (Frame.readReg_writeReg_of_ne fr rI rS v (by decide)).trans inv.acc⟩

theorem setS (inv : Inv fr k px py po n i acc) (v : BitVec rS.type.width) :
    Inv ((fr.writeReg rS v).advance) (k + 1) px py po n i v :=
  ⟨(Frame.func_writeReg _ _ _).trans inv.func,
   congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans inv.pc), rfl,
   (Frame.readReg_writeReg_of_ne fr rS rPx v (by decide)).trans inv.px,
   (Frame.readReg_writeReg_of_ne fr rS rPy v (by decide)).trans inv.py,
   (Frame.readReg_writeReg_of_ne fr rS rPo v (by decide)).trans inv.po,
   (Frame.readReg_writeReg_of_ne fr rS rN v (by decide)).trans inv.n,
   (Frame.readReg_writeReg_of_ne fr rS rI v (by decide)).trans inv.i,
   Frame.readReg_writeReg_same fr rS v (by decide)⟩

/-- After a step that only goes on, and after a jump. -/
theorem next (inv : Inv fr k px py po n i acc) : Inv fr.advance (k + 1) px py po n i acc :=
  ⟨inv.func, congrArg (· + 1) inv.pc, rfl, inv.px, inv.py, inv.po, inv.n, inv.i, inv.acc⟩

theorem jump (inv : Inv fr k px py po n i acc) (pc : Nat) :
    Inv (fr.jump pc) pc px py po n i acc :=
  ⟨inv.func, rfl, rfl, inv.px, inv.py, inv.po, inv.n, inv.i, inv.acc⟩

end Inv

/-- `setp.ge.u32` compares the two numbers. -/
theorem holds_ge (x y : BitVec 32) :
    PTX.Instructions.Setp.holds .ge false u32 x y = decide (y.toNat ≤ x.toNat) := by
  show PTX.Instructions.Setp.Cmp.onInt .ge (x.toNat : Int) (y.toNat : Int) = _
  simp [PTX.Instructions.Setp.Cmp.onInt]

/-! ## The steps of the loop -/

section Steps

variable {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame}
  {px py po : BitVec 64} {n i acc : BitVec 32}

/-- 6: `setp.ge.u32 %p, %i, %n`. -/
theorem compare (h : Step.InCall s id fr rest) (inv : Inv fr 6 px py po n i acc) :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 7 px py po n i acc ∧ Step.Kept id s s' ∧
      fr'.readReg rP = some (BitVec.ofBool (decide (n.toNat ≤ i.toNat))) := by
  have hat : Step.At linked id s st6 (declsAt st6) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Setp.step fSetp (r := rP) (x := i) (y := n) h hat
    (Step.guardHolds_of_none guard6 s) form6 rfl rfl rfl
    (h.reads_reg (t := u32) (r := rI) rfl (by decide) (hasReg _ _ (by decide +kernel)) inv.i)
    (h.reads_reg (t := u32) (r := rN) rfl (by decide) (hasReg _ _ (by decide +kernel)) inv.n)
    (h.writes_reg (r := rP) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  refine ⟨s1, _, Run.Reaches.step h.running hb, h1,
    inv.other rP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k1, ?_⟩
  rw [Frame.readReg_advance, Frame.readReg_writeReg_same _ rP _ (by decide)]
  show some (pred.widen rP.type.width (BitVec.ofBool (PTX.Instructions.Setp.holds .ge false u32 i n)))
    = _
  rw [holds_ge]
  rfl

/-- 6, 7 with `n ≤ i`: the branch to `done` is taken. -/
theorem leave (h : Step.InCall s id fr rest) (inv : Inv fr 6 px py po n i acc)
    (hge : n.toNat ≤ i.toNat) :
    ∃ s' fr', Run.Reaches semantics linked id 2 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 15 px py po n i acc ∧ Step.Kept id s s' := by
  obtain ⟨s1, fr1, r1, h1, inv1, k1, hp1⟩ := compare h inv
  rw [decide_eq_true hge] at hp1
  have hat : Step.At linked id s1 st7 (declsAt st7) := at_ h1 inv1.func inv1.pc inv1.phase _
  have hg : Step.GuardHolds (declsAt st7) id st7.guard s1 := by
    rw [guard7]
    exact h1.guardHolds_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hp1 (by decide)
  obtain ⟨s2, hb2, h2, k2⟩ := PTX.Instructions.Bra.step fBraDone h1 hat hg form7
    (hfn_of inv1.func) hbody (by rw [body_length]; decide)
  exact ⟨s2, _, r1.trans (Run.Reaches.step h1.running hb2), h2, inv1.jump 15, k1.trans k2⟩

/-- 6, 7 with `i < n`: the branch is skipped. -/
theorem enter (h : Step.InCall s id fr rest) (inv : Inv fr 6 px py po n i acc)
    (hlt : i.toNat < n.toNat) :
    ∃ s' fr', Run.Reaches semantics linked id 2 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 8 px py po n i acc ∧ Step.Kept id s s' := by
  obtain ⟨s1, fr1, r1, h1, inv1, k1, hp1⟩ := compare h inv
  rw [decide_eq_false (Nat.not_le.mpr hlt)] at hp1
  have hat : Step.At linked id s1 st7 (declsAt st7) := at_ h1 inv1.func inv1.pc inv1.phase _
  have hg : Step.GuardFails (declsAt st7) id st7.guard s1 := by
    rw [guard7]
    exact h1.guardFails_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hp1 (by decide)
  obtain ⟨s2, hb2, h2, k2⟩ := h1.step_skip (sem := semantics) hat hg
  exact ⟨s2, _, r1.trans (Run.Reaches.step h1.running hb2), h2, inv1.next, k1.trans k2⟩

/-- The address a pointer register gives, with no offset. -/
theorem addr_eq (p : BitVec 64) :
    ((b64.narrow p).toNat + (0 : BitVec 64).toNat) % 2 ^ 64 = p.toNat := by
  rw [DataType.toNat_narrow_of_width_eq b64 p rfl]
  have := p.isLt
  simp
  omega

/-- A pointer register evaluates to the address it holds, in global memory. -/
theorem evalsTo_ptr (h : Step.InCall s id fr rest) {d : Decls} (rid : Nat)
    (hr : d.hasReg ⟨rid, ⟨u64, 1⟩⟩ = true) {p : BitVec 64}
    (hv : fr.readReg ⟨rid, ⟨u64, 1⟩⟩ = some p) :
    PTX.Instructions.Addr.EvalsTo d id (some .global) false (.reg ⟨rid, ⟨u64, 1⟩⟩ 0) s
      { space := some .global } p.toNat := by
  have hread := h.reads_reg (d := d) (t := b64) (r := ⟨rid, ⟨u64, 1⟩⟩) (fit := .exact) rfl
    rfl hr hv
  have he := PTX.Instructions.Addr.evalsTo_reg (space := some .global) (entry := false)
    (off := 0) hread
  exact (congrArg (fun a => PTX.Instructions.Addr.EvalsTo d id (some .global) false
    (.reg ⟨rid, ⟨u64, 1⟩⟩ 0) s { space := some .global } a) (addr_eq p)).mp he

/-- 8: `ld.global.f32 %a, [%px]`. -/
theorem loadA (h : Step.InCall s id fr rest) (ha : Step.GlobalApart s)
    (inv : Inv fr 8 px py po n i acc) {a : BitVec 32}
    (hl : s.machine.global.load px.toNat 4 = .ok a) :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 9 px py po n i acc ∧ Step.Kept id s s' ∧ fr'.readReg rA = some a := by
  have hat : Step.At linked id s st8 (declsAt st8) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step fLdA (r := rA) h hat
    (Step.guardHolds_of_none guard8 s) form8 rfl
    (evalsTo_ptr h 0 (hasReg _ _ (by decide +kernel)) inv.px)
    (h.loads_global ha (t := f32) (a := px.toNat) (v := a) (by decide) hl)
    (h.writes_reg (fit := .wide) (r := rA) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1,
    inv.other rA _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k1,
    Frame.readReg_writeReg_same _ rA _ (by decide)⟩

/-- 9: `ld.global.f32 %b, [%py]`. -/
theorem loadB (h : Step.InCall s id fr rest) (ha : Step.GlobalApart s)
    (inv : Inv fr 9 px py po n i acc) {a b : BitVec 32} (hA : fr.readReg rA = some a)
    (hl : s.machine.global.load py.toNat 4 = .ok b) :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 10 px py po n i acc ∧ Step.Kept id s s' ∧ fr'.readReg rA = some a ∧
      fr'.readReg rB = some b := by
  have hat : Step.At linked id s st9 (declsAt st9) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step fLdB (r := rB) h hat
    (Step.guardHolds_of_none guard9 s) form9 rfl
    (evalsTo_ptr h 1 (hasReg _ _ (by decide +kernel)) inv.py)
    (h.loads_global ha (t := f32) (a := py.toNat) (v := b) (by decide) hl)
    (h.writes_reg (fit := .wide) (r := rB) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1,
    inv.other rB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k1,
    (Frame.readReg_writeReg_of_ne _ rB rA _ (by decide)).trans hA,
    Frame.readReg_writeReg_same _ rB _ (by decide)⟩

/-- 10: `fma.rn.f32 %s, %a, %b, %s`, where the new sum is not a NaN. -/
theorem mulAdd (h : Step.InCall s id fr rest) (inv : Inv fr 10 px py po n i acc)
    {a b acc' : BitVec 32} (hA : fr.readReg rA = some a) (hB : fr.readReg rB = some b)
    (hs : step acc a b = some acc') :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 11 px py po n i acc' ∧ Step.Kept id s s' := by
  have hat : Step.At linked id s st10 (declsAt st10) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hs
  have hval : PTX.Instructions.Fma.value fFma a b acc =
      PTX.Instructions.Fma.valueOf .binary32 .rn false false (FloatFormat.binary32.decode a)
        (FloatFormat.binary32.decode b) (FloatFormat.binary32.decode acc) := rfl
  have hv : PTX.Instructions.Fma.value fFma a b acc ≠ .nan := by
    intro e
    rw [hval] at e
    rw [e] at hk
    cases hk
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Fma.step fFma (fmt := .binary32) (r := rS)
    (x := a) (y := b) (z := acc) (n := k) h hat (Step.guardHolds_of_none guard10 s) form10 rfl
    rfl
    (h.reads_reg (t := f32) (r := rA) rfl (by decide) (hasReg _ _ (by decide +kernel)) hA)
    (h.reads_reg (t := f32) (r := rB) rfl (by decide) (hasReg _ _ (by decide +kernel)) hB)
    (h.reads_reg (t := f32) (r := rS) rfl (by decide) (hasReg _ _ (by decide +kernel)) inv.acc)
    (h.writes_reg (r := rS) rfl (by decide) (hasReg _ _ (by decide +kernel)))
    hv (hval ▸ hk)
  have inv1 : Inv _ 11 px py po n i (BitVec.ofNat 32 k) := inv.setS _
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, inv1, k1⟩

/-- 11: `add.u64 %px, %px, 4`. -/
theorem addPx (h : Step.InCall s id fr rest) (inv : Inv fr 11 px py po n i acc) :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 12 (px + 4) py po n i acc ∧ Step.Kept id s s' := by
  have hat : Step.At linked id s st11 (declsAt st11) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Add.step fAddPx (r := rPx) (x := px) (y := 4)
    h hat (Step.guardHolds_of_none guard11 s) form11 rfl
    (h.reads_reg (t := u64) (r := rPx) rfl (by decide) (hasReg _ _ (by decide +kernel)) inv.px)
    (Interp.reads_imm (by decide +kernel))
    (h.writes_reg (r := rPx) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  have inv1 : Inv _ 12 (px + 4) py po n i acc := inv.setPx _
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, inv1, k1⟩

/-- 12: `add.u64 %py, %py, 4`. -/
theorem addPy (h : Step.InCall s id fr rest) (inv : Inv fr 12 px py po n i acc) :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 13 px (py + 4) po n i acc ∧ Step.Kept id s s' := by
  have hat : Step.At linked id s st12 (declsAt st12) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Add.step fAddPy (r := rPy) (x := py) (y := 4)
    h hat (Step.guardHolds_of_none guard12 s) form12 rfl
    (h.reads_reg (t := u64) (r := rPy) rfl (by decide) (hasReg _ _ (by decide +kernel)) inv.py)
    (Interp.reads_imm (by decide +kernel))
    (h.writes_reg (r := rPy) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  have inv1 : Inv _ 13 px (py + 4) po n i acc := inv.setPy _
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, inv1, k1⟩

/-- 13: `add.u32 %i, %i, 1`. -/
theorem addI (h : Step.InCall s id fr rest) (inv : Inv fr 13 px py po n i acc) :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 14 px py po n (i + 1) acc ∧ Step.Kept id s s' := by
  have hat : Step.At linked id s st13 (declsAt st13) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Add.step fAddI (r := rI) (x := i) (y := 1)
    h hat (Step.guardHolds_of_none guard13 s) form13 rfl
    (h.reads_reg (t := u32) (r := rI) rfl (by decide) (hasReg _ _ (by decide +kernel)) inv.i)
    (Interp.reads_imm (by decide +kernel))
    (h.writes_reg (r := rI) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  have inv1 : Inv _ 14 px py po n (i + 1) acc := inv.setI _
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, inv1, k1⟩

/-- 14: `bra head`. -/
theorem back (h : Step.InCall s id fr rest) (inv : Inv fr 14 px py po n i acc) :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 6 px py po n i acc ∧ Step.Kept id s s' := by
  have hat : Step.At linked id s st14 (declsAt st14) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Bra.step fBraHead h hat
    (Step.guardHolds_of_none guard14 s) form14 (hfn_of inv.func) hbody
    (by rw [body_length]; decide)
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, inv.jump 6, k1⟩

/-- **One round of the loop.** With `i` below `n`, the elements `a` and `b` where the two
pointers point, and a new sum that is not a NaN: nine steps lead from the head back to
the head, with the pointers and the counter moved on and the new sum in `%s`. Nothing but
the thread changes. -/
theorem round (h : Step.InCall s id fr rest) (ha : Step.GlobalApart s)
    (inv : Inv fr 6 px py po n i acc) (hlt : i.toNat < n.toNat) {a b acc' : BitVec 32}
    (hla : s.machine.global.load px.toNat 4 = .ok a)
    (hlb : s.machine.global.load py.toNat 4 = .ok b) (hs : step acc a b = some acc') :
    ∃ s' fr', Run.Reaches semantics linked id 9 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 6 (px + 4) (py + 4) po n (i + 1) acc' ∧ Step.Kept id s s' := by
  obtain ⟨s1, fr1, r1, h1, inv1, k1⟩ := enter h inv hlt
  obtain ⟨s2, fr2, r2, h2, inv2, k2, hA2⟩ := loadA h1 (ha.kept k1) inv1
    (by rw [k1.global]; exact hla)
  have k12 := k1.trans k2
  obtain ⟨s3, fr3, r3, h3, inv3, k3, hA3, hB3⟩ := loadB h2 (ha.kept k12) inv2 hA2
    (by rw [k12.global]; exact hlb)
  obtain ⟨s4, fr4, r4, h4, inv4, k4⟩ := mulAdd h3 inv3 hA3 hB3 hs
  obtain ⟨s5, fr5, r5, h5, inv5, k5⟩ := addPx h4 inv4
  obtain ⟨s6, fr6, r6, h6, inv6, k6⟩ := addPy h5 inv5
  obtain ⟨s7, fr7, r7, h7, inv7, k7⟩ := addI h6 inv6
  obtain ⟨s8, fr8, r8, h8, inv8, k8⟩ := back h7 inv7
  exact ⟨s8, fr8, ((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8,
    h8, inv8, ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8⟩

end Steps

/-! ## What the launch gives -/

theorem arg_toList (k : Nat) (v : BitVec (8 * k)) : (arg k v).toList = Mem.toBytes k v := by
  simp [arg]

theorem arg_size (k : Nat) (v : BitVec (8 * k)) : (arg k v).size = k := by simp [arg]

/-- The value a 64-bit register has after the argument `x` was loaded into it. -/
theorem value64 (x : BitVec 64) :
    u64.widen rPx.type.width
      ((Mem.ofBytes (u64.width / 8) (arg 8 x).toList).setWidth u64.width) = x := by
  have e : Mem.ofBytes 8 (arg 8 x).toList = x := by
    rw [arg_toList]; exact Mem.ofBytes_toBytes 8 x
  show BitVec.setWidth 64 (BitVec.setWidth 64 (Mem.ofBytes 8 (arg 8 x).toList)) = x
  rw [e]; simp

/-- The same for the 32-bit count. -/
theorem value32 (n : BitVec 32) :
    u32.widen rN.type.width
      ((Mem.ofBytes (u32.width / 8) (arg 4 n).toList).setWidth u32.width) = n := by
  have e : Mem.ofBytes 4 (arg 4 n).toList = n := by
    rw [arg_toList]; exact Mem.ofBytes_toBytes 4 n
  show BitVec.setWidth 32 (BitVec.setWidth 32 (Mem.ofBytes 4 (arg 4 n).toList)) = n
  rw [e]; simp

/-- **What the launch gave the kernel**: the function it entered is the kernel; its four
parameters have places in the parameter window, each at a multiple of its size; and
parameter memory is four regions at those places, with the arguments. -/
structure Params (s : Exec) (p0 p1 p2 p3 : Placement) (x y out : BitVec 64) (n : BitVec 32) :
    Prop where
  entry   : s.machine.launch.entry = 0
  place0  : s.machine.launch.params[0]? = some (some p0)
  place1  : s.machine.launch.params[1]? = some (some p1)
  place2  : s.machine.launch.params[2]? = some (some p2)
  place3  : s.machine.launch.params[3]? = some (some p3)
  regions : s.machine.param.regions =
    [{ base := p0.offset, bytes := arg 8 x, writable := false },
     { base := p1.offset, bytes := arg 8 y, writable := false },
     { base := p2.offset, bytes := arg 8 out, writable := false },
     { base := p3.offset, bytes := arg 4 n, writable := false }]
  wf      : s.machine.param.WellFormed
  al0     : p0.offset % 8 = 0
  al1     : p1.offset % 8 = 0
  al2     : p2.offset % 8 = 0
  al3     : p3.offset % 4 = 0
  lt0     : p0.offset < 2 ^ s.machine.launch.layout.windows.spaceBits
  lt1     : p1.offset < 2 ^ s.machine.launch.layout.windows.spaceBits
  lt2     : p2.offset < 2 ^ s.machine.launch.layout.windows.spaceBits
  lt3     : p3.offset < 2 ^ s.machine.launch.layout.windows.spaceBits
  b0      : p0.offset < 2 ^ 64
  b1      : p1.offset < 2 ^ 64
  b2      : p2.offset < 2 ^ 64
  b3      : p3.offset < 2 ^ 64

namespace Params

variable {s s' : Exec} {id : ThreadId} {p0 p1 p2 p3 : Placement} {x y out : BitVec 64}
  {n : BitVec 32}

/-- Steps that keep parameter memory and the launch keep it. -/
theorem kept (P : Params s p0 p1 p2 p3 x y out n) (k : Step.Kept id s s') :
    Params s' p0 p1 p2 p3 x y out n := by
  obtain ⟨e, q0, q1, q2, q3, r, w, a0, a1, a2, a3, l0, l1, l2, l3, c0, c1, c2, c3⟩ := P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, a0, a1, a2, a3, ?_, ?_, ?_, ?_, c0, c1, c2, c3⟩ <;>
    first
    | (rw [k.launch]; assumption)
    | (rw [k.param]; assumption)

/-- No region of parameter memory is empty. -/
theorem pos (P : Params s p0 p1 p2 p3 x y out n) : ∀ r ∈ s.machine.param.regions, 0 < r.size := by
  intro r hr
  rw [P.regions] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [Region.size, arg_size]

end Params

/-- **The start of the launch.** The one thread is in a call of the kernel at its first
instruction, none of the parameters has a region in the frame, and the launch gave the
kernel its arguments. -/
theorem start {l : Launch} {st : Start} {M : Machine} (hinit : Machine.init linked l st = some M)
    (hg : l.grid.count = 1) (hb : l.block.count = 1) {x y out : BitVec 64} {n : BitVec 32}
    (hargs : st.args = [arg 8 x, arg 8 y, arg 8 out, arg 4 n]) (o : List Nat) :
    ∃ fr p0 p1 p2 p3, Step.InCall ⟨M, o⟩ ⟨0, 0⟩ fr [] ∧ fr.func = 0 ∧ fr.pc = 0 ∧
      fr.phase = 0 ∧ (∀ j, j < 4 → fr.addr? j = none) ∧ Params ⟨M, o⟩ p0 p1 p2 p3 x y out n := by
  have hhas : l.has ⟨0, 0⟩ = true := by simp [Launch.has, hg, hb]
  obtain ⟨f, rs, hf, hfit, hin⟩ := Step.inCall_init hinit hhas o
  have hentry : l.entry = 0 := by
    have := (List.getElem?_eq_some_iff.mp hf).1
    rw [funcs_length] at this
    omega
  rw [hentry, hfn] at hf
  cases hf
  rw [hentry] at hin
  have hl : M.launch = l := Machine.launch_init hinit
  -- The variables: none lives in the frame, and what the declarations say of them.
  obtain ⟨v0, hv0, e0⟩ := Option.map_eq_some_iff.mp var0
  obtain ⟨v1, hv1, e1⟩ := Option.map_eq_some_iff.mp var1
  obtain ⟨v2, hv2, e2⟩ := Option.map_eq_some_iff.mp var2
  obtain ⟨v3, hv3, e3⟩ := Option.map_eq_some_iff.mp var3
  simp only [Prod.mk.injEq] at e0 e1 e2 e3
  have hnone : ∀ j, j < 4 → (Frame.new 0 rs).addr? j = none := by
    intro j hj
    apply Frame.addr?_new_none
    match j, hj with
    | 0, _ => exact Frame.none_of_fits hfit hv0 e0.1
    | 1, _ => exact Frame.none_of_fits hfit hv1 e1.1
    | 2, _ => exact Frame.none_of_fits hfit hv2 e2.1
    | 3, _ => exact Frame.none_of_fits hfit hv3 e3.1
  -- Parameter memory.
  obtain ⟨f', rsp, hf', hpr, hregs⟩ := Machine.param_init hinit
  rw [hentry, hfn] at hf'
  cases hf'
  have hlen : rsp.length = 4 := by
    rw [Start.paramRegions_length hpr, params_eq]; rfl
  obtain ⟨q0, b0, hq0, ha0, hs0, hr0⟩ :=
    Start.paramRegions_get hpr (j := 0) (v := vX) (by rw [params_eq]; rfl)
  obtain ⟨q1, b1, hq1, ha1, hs1, hr1⟩ :=
    Start.paramRegions_get hpr (j := 1) (v := vY) (by rw [params_eq]; rfl)
  obtain ⟨q2, b2, hq2, ha2, hs2, hr2⟩ :=
    Start.paramRegions_get hpr (j := 2) (v := vOut) (by rw [params_eq]; rfl)
  obtain ⟨q3, b3, hq3, ha3, hs3, hr3⟩ :=
    Start.paramRegions_get hpr (j := 3) (v := vN) (by rw [params_eq]; rfl)
  rw [hargs] at ha0 ha1 ha2 ha3
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at ha0 ha1 ha2 ha3
  subst ha0 ha1 ha2 ha3
  have hrsp : rsp =
      [{ base := q0.offset, bytes := arg 8 x, writable := false },
       { base := q1.offset, bytes := arg 8 y, writable := false },
       { base := q2.offset, bytes := arg 8 out, writable := false },
       { base := q3.offset, bytes := arg 4 n, writable := false }] := by
    match rsp, hlen, hr0, hr1, hr2, hr3 with
    | [a, b, c, d], _, h0, h1, h2, h3 =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
        at h0 h1 h2 h3
      rw [h0, h1, h2, h3]
  -- The places.
  have hadm := Machine.admissible_of_init hinit
  have hok := Launch.paramsOk_of_admissible hadm (by rw [hentry]; exact hfn)
  obtain ⟨_, hz0, hal0, hbd0⟩ := Launch.paramsOk_get hok hv0 hq0
  obtain ⟨_, hz1, hal1, hbd1⟩ := Launch.paramsOk_get hok hv1 hq1
  obtain ⟨_, hz2, hal2, hbd2⟩ := Launch.paramsOk_get hok hv2 hq2
  obtain ⟨_, hz3, hal3, hbd3⟩ := Launch.paramsOk_get hok hv3 hq3
  rw [e0.2.1] at hz0; rw [e1.2.1] at hz1; rw [e2.2.1] at hz2; rw [e3.2.1] at hz3
  rw [e0.2.2] at hal0; rw [e1.2.2] at hal1; rw [e2.2.2] at hal2; rw [e3.2.2] at hal3
  simp only [Option.some.injEq] at hz0 hz1 hz2 hz3
  have hwin := Launch.wellFormed_of_admissible hadm
  rw [address_bits] at hwin
  have hsz := (Windows.size_le_of_wellFormed _ _ hwin).2.2.2
  have hend := Windows.param_end_le_of_wellFormed _ _ hwin
  have hwf := (Machine.wellFormed_init hinit).2.2.1
  refine ⟨Frame.new 0 rs, q0, q1, q2, q3, hin, rfl, rfl, rfl, hnone, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hwf, hal0, hal1, hal2, hal3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show M.launch.entry = 0
    rw [hl]; exact hentry
  · show M.launch.params[0]? = _
    rw [hl]; exact hq0
  · show M.launch.params[1]? = _
    rw [hl]; exact hq1
  · show M.launch.params[2]? = _
    rw [hl]; exact hq2
  · show M.launch.params[3]? = _
    rw [hl]; exact hq3
  · show M.param.regions = _
    rw [hregs, hrsp]
  all_goals first
    | (show _ < 2 ^ M.launch.layout.windows.spaceBits; rw [hl]; omega)
    | omega

/-! ## Before the loop -/

/-- What is known of the frame before the loop: it is of the kernel, at position `k`, and
no parameter has a region in it. -/
structure Pre (fr : Frame) (k : Nat) : Prop where
  func   : fr.func = 0
  pc     : fr.pc = k
  phase  : fr.phase = 0
  noAddr : ∀ j, j < 4 → fr.addr? j = none

theorem Pre.write {fr : Frame} {k : Nat} (p : Pre fr k) (r : RegRef) (v : BitVec r.type.width) :
    Pre ((fr.writeReg r v).advance) (k + 1) :=
  ⟨(Frame.func_writeReg _ _ _).trans p.func,
   congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans p.pc), rfl,
   fun j hj => by rw [Frame.addr?_advance, Frame.addr?_writeReg]; exact p.noAddr j hj⟩

/-- A register that is not the one written holds what it held. -/
theorem keep {fr : Frame} {r q : RegRef} {w : BitVec r.type.width} {v : BitVec q.type.width}
    (h : fr.readReg q = some v) (hne : r.id ≠ q.id) :
    ((fr.writeReg r w).advance).readReg q = some v :=
  (Frame.readReg_writeReg_of_ne fr r q w hne).trans h

section First

variable {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame} {p0 p1 p2 p3 : Placement}
  {x y out : BitVec 64} {n : BitVec 32}

/-- 0: `ld.param.u64 %px, [x]`. -/
theorem ldX (h : Step.InCall s id fr rest) (pre : Pre fr 0)
    (P : Params s p0 p1 p2 p3 x y out n) :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Pre fr' 1 ∧ Step.Kept id s s' ∧ fr'.readReg rPx = some x := by
  have hat : Step.At linked id s st0 (declsAt st0) := at_ h pre.func pre.pc pre.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step_param fLdX (r := rPx) (v := vX)
    (place := p0) (bytes := arg 8 x) h hat (Step.guardHolds_of_none guard0 s) form0 rfl rfl rfl
    hasVar0 rfl rfl (pre.func.trans P.entry.symm) (pre.noAddr 0 (by decide)) P.place0
    (by rw [P.regions]; simp) P.wf P.pos (arg_size 8 x) P.al0 P.lt0 P.b0
    (h.writes_reg (fit := .wide) (r := rPx) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, pre.write rPx _, k1,
    (Frame.readReg_writeReg_same fr rPx _ (by decide)).trans (congrArg some (value64 x))⟩

/-- 1: `ld.param.u64 %py, [y]`. -/
theorem ldY (h : Step.InCall s id fr rest) (pre : Pre fr 1)
    (P : Params s p0 p1 p2 p3 x y out n) {x' : BitVec 64} (hX : fr.readReg rPx = some x') :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Pre fr' 2 ∧ Step.Kept id s s' ∧ fr'.readReg rPx = some x' ∧ fr'.readReg rPy = some y := by
  have hat : Step.At linked id s st1 (declsAt st1) := at_ h pre.func pre.pc pre.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step_param fLdY (r := rPy) (v := vY)
    (place := p1) (bytes := arg 8 y) h hat (Step.guardHolds_of_none guard1 s) form1 rfl rfl rfl
    hasVar1 rfl rfl (pre.func.trans P.entry.symm) (pre.noAddr 1 (by decide)) P.place1
    (by rw [P.regions]; simp) P.wf P.pos (arg_size 8 y) P.al1 P.lt1 P.b1
    (h.writes_reg (fit := .wide) (r := rPy) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, pre.write rPy _, k1, keep hX (by decide),
    (Frame.readReg_writeReg_same fr rPy _ (by decide)).trans (congrArg some (value64 y))⟩

/-- 2: `ld.param.u64 %po, [out]`. -/
theorem ldOut (h : Step.InCall s id fr rest) (pre : Pre fr 2)
    (P : Params s p0 p1 p2 p3 x y out n) {x' y' : BitVec 64} (hX : fr.readReg rPx = some x')
    (hY : fr.readReg rPy = some y') :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Pre fr' 3 ∧ Step.Kept id s s' ∧ fr'.readReg rPx = some x' ∧ fr'.readReg rPy = some y' ∧
      fr'.readReg rPo = some out := by
  have hat : Step.At linked id s st2 (declsAt st2) := at_ h pre.func pre.pc pre.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step_param fLdOut (r := rPo) (v := vOut)
    (place := p2) (bytes := arg 8 out) h hat (Step.guardHolds_of_none guard2 s) form2 rfl rfl rfl
    hasVar2 rfl rfl (pre.func.trans P.entry.symm) (pre.noAddr 2 (by decide)) P.place2
    (by rw [P.regions]; simp) P.wf P.pos (arg_size 8 out) P.al2 P.lt2 P.b2
    (h.writes_reg (fit := .wide) (r := rPo) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, pre.write rPo _, k1, keep hX (by decide),
    keep hY (by decide),
    (Frame.readReg_writeReg_same fr rPo _ (by decide)).trans (congrArg some (value64 out))⟩

/-- 3: `ld.param.u32 %n, [n]`. -/
theorem ldN (h : Step.InCall s id fr rest) (pre : Pre fr 3)
    (P : Params s p0 p1 p2 p3 x y out n) {x' y' o' : BitVec 64} (hX : fr.readReg rPx = some x')
    (hY : fr.readReg rPy = some y') (hO : fr.readReg rPo = some o') :
    ∃ s' fr', Run.Reaches semantics linked id 1 s s' ∧ Step.InCall s' id fr' rest ∧
      Pre fr' 4 ∧ Step.Kept id s s' ∧ fr'.readReg rPx = some x' ∧ fr'.readReg rPy = some y' ∧
      fr'.readReg rPo = some o' ∧ fr'.readReg rN = some n := by
  have hat : Step.At linked id s st3 (declsAt st3) := at_ h pre.func pre.pc pre.phase _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step_param fLdN (r := rN) (v := vN)
    (place := p3) (bytes := arg 4 n) h hat (Step.guardHolds_of_none guard3 s) form3 rfl rfl rfl
    hasVar3 rfl rfl (pre.func.trans P.entry.symm) (pre.noAddr 3 (by decide)) P.place3
    (by rw [P.regions]; simp) P.wf P.pos (arg_size 4 n) P.al3 P.lt3 P.b3
    (h.writes_reg (fit := .wide) (r := rN) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  exact ⟨s1, _, Run.Reaches.step h.running hb, h1, pre.write rN _, k1, keep hX (by decide),
    keep hY (by decide), keep hO (by decide),
    (Frame.readReg_writeReg_same fr rN _ (by decide)).trans (congrArg some (value32 n))⟩

/-- 4, 5: `mov.u32 %i, 0` and `mov.f32 %s, 0f00000000`. -/
theorem clear (h : Step.InCall s id fr rest) (pre : Pre fr 4) {x' y' o' : BitVec 64}
    {n' : BitVec 32} (hX : fr.readReg rPx = some x') (hY : fr.readReg rPy = some y')
    (hO : fr.readReg rPo = some o') (hN : fr.readReg rN = some n') :
    ∃ s' fr', Run.Reaches semantics linked id 2 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 6 x' y' o' n' 0 0 ∧ Step.Kept id s s' := by
  have hat4 : Step.At linked id s st4 (declsAt st4) := at_ h pre.func pre.pc pre.phase _
  obtain ⟨s1, hb1, h1, k1⟩ := PTX.Instructions.Mov.step fMovI (r := rI) (x := 0) h hat4
    (Step.guardHolds_of_none guard4 s) form4 rfl (Interp.reads_imm (by decide +kernel))
    (Interp.holds_imm _ _)
    (h.writes_reg (r := rI) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  have pre1 := pre.write rI (fMovI.t.widen _ 0)
  have hX1 := keep (r := rI) (w := fMovI.t.widen _ 0) hX (by decide)
  have hY1 := keep (r := rI) (w := fMovI.t.widen _ 0) hY (by decide)
  have hO1 := keep (r := rI) (w := fMovI.t.widen _ 0) hO (by decide)
  have hN1 := keep (r := rI) (w := fMovI.t.widen _ 0) hN (by decide)
  have hI1 : ((fr.writeReg rI (fMovI.t.widen _ 0)).advance).readReg rI = some 0 :=
    Frame.readReg_writeReg_same fr rI _ (by decide)
  have hat5 : Step.At linked id s1 st5 (declsAt st5) := at_ h1 pre1.func pre1.pc pre1.phase _
  obtain ⟨s2, hb2, h2, k2⟩ := PTX.Instructions.Mov.step fMovS (r := rS) (x := 0) h1 hat5
    (Step.guardHolds_of_none guard5 s1) form5 rfl (Interp.reads_imm (by decide +kernel))
    (Interp.holds_imm _ _)
    (h1.writes_reg (r := rS) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  have pre2 := pre1.write rS (fMovS.t.widen _ 0)
  exact ⟨s2, _, (Run.Reaches.step h.running hb1).trans (Run.Reaches.step h1.running hb2), h2,
    ⟨pre2.func, pre2.pc, pre2.phase, keep hX1 (by decide), keep hY1 (by decide),
     keep hO1 (by decide), keep hN1 (by decide), keep hI1 (by decide),
     Frame.readReg_writeReg_same _ rS _ (by decide)⟩, k1.trans k2⟩

/-- **Before the loop**: six steps from the first instruction to the head, with the
arguments in their registers and the counter and the sum at zero. -/
theorem first (h : Step.InCall s id fr rest) (pre : Pre fr 0)
    (P : Params s p0 p1 p2 p3 x y out n) :
    ∃ s' fr', Run.Reaches semantics linked id 6 s s' ∧ Step.InCall s' id fr' rest ∧
      Inv fr' 6 x y out n 0 0 ∧ Step.Kept id s s' := by
  obtain ⟨s1, fr1, r1, h1, pre1, k1, hX1⟩ := ldX h pre P
  obtain ⟨s2, fr2, r2, h2, pre2, k2, hX2, hY2⟩ := ldY h1 pre1 (P.kept k1) hX1
  have k12 := k1.trans k2
  obtain ⟨s3, fr3, r3, h3, pre3, k3, hX3, hY3, hO3⟩ := ldOut h2 pre2 (P.kept k12) hX2 hY2
  have k13 := k12.trans k3
  obtain ⟨s4, fr4, r4, h4, pre4, k4, hX4, hY4, hO4, hN4⟩ :=
    ldN h3 pre3 (P.kept k13) hX3 hY3 hO3
  obtain ⟨s5, fr5, r5, h5, inv5, k5⟩ := clear h4 pre4 hX4 hY4 hO4 hN4
  exact ⟨s5, fr5, (((r1.trans r2).trans r3).trans r4).trans r5, h5, inv5, (k13.trans k4).trans k5⟩

end First

/-! ## The loop -/

/-- **Memory holds these words one after the other from the address `p`**, each where a
load can read it. -/
def ArrayAt (g : Mem) (p : BitVec 64) : List (BitVec 32) → Prop
  | []      => True
  | w :: ws => g.load p.toNat 4 = .ok w ∧ ArrayAt g (p + 4) ws

/-- **The loop.** From the head, with the arrays `as` and `bs` at the two pointers and the
counter that many below `n`: `9 * as.length + 2` steps reach `done`, the sum in `%s` has
gone through `fold`, and nothing but the thread has changed. -/
theorem loop {id : ThreadId} {rest : List Frame} {po : BitVec 64} {n : BitVec 32} (g : Mem) :
    ∀ (as bs : List (BitVec 32)) {s : Exec} {fr : Frame} {px py : BitVec 64}
      {i acc sum : BitVec 32},
      Step.InCall s id fr rest → Step.GlobalApart s → s.machine.global = g →
      Inv fr 6 px py po n i acc → as.length = bs.length → i.toNat + as.length = n.toNat →
      ArrayAt g px as → ArrayAt g py bs → fold acc (as.zip bs) = some sum →
      ∃ s' fr' px' py', Run.Reaches semantics linked id (9 * as.length + 2) s s' ∧
        Step.InCall s' id fr' rest ∧ Inv fr' 15 px' py' po n n sum ∧ Step.Kept id s s' := by
  intro as
  induction as with
  | nil =>
    intro bs s fr px py i acc sum h ha hg inv hlen hk hax hay hfold
    have e : i = n := BitVec.eq_of_toNat_eq (by simpa using hk)
    subst e
    have hs : acc = sum := by simpa [fold] using hfold
    subst hs
    obtain ⟨s', fr', r, h', inv', kept⟩ := leave h inv (Nat.le_refl _)
    exact ⟨s', fr', px, py, r, h', inv', kept⟩
  | cons a as ih =>
    intro bs s fr px py i acc sum h ha hg inv hlen hk hax hay hfold
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨hla, hax'⟩ := hax
      obtain ⟨hlb, hay'⟩ := hay
      simp only [List.zip_cons_cons, fold_cons, Option.bind_eq_some_iff] at hfold
      obtain ⟨acc', hstep, hfold'⟩ := hfold
      simp only [List.length_cons] at hlen hk
      obtain ⟨s1, fr1, r1, h1, inv1, k1⟩ := round h ha inv (by omega)
        (by rw [hg]; exact hla) (by rw [hg]; exact hlb) hstep
      have hi : (i + 1).toNat + as.length = n.toNat := by
        have := n.isLt
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
        simp; omega
      obtain ⟨s2, fr2, px', py', r2, h2, inv2, k2⟩ := ih bs h1 (ha.kept k1)
        (k1.global.trans hg) inv1 (by omega) hi hax' hay' hfold'
      refine ⟨s2, fr2, px', py', ?_, h2, inv2, k1.trans k2⟩
      have r := r1.trans r2
      rwa [show 9 + (9 * as.length + 2) = 9 * (as.length + 1) + 2 by omega] at r

/-! ## After the loop -/

/-- **The store and the return**: two steps from `done`. The sum is stored where `%po`
points, the thread has exited, and the rest of what `Step.Kept` lists is as it was. -/
theorem last {s : Exec} {id : ThreadId} {fr : Frame} {px py po : BitVec 64} {n i acc : BitVec 32}
    {g' : Mem} (h : Step.InCall s id fr []) (ha : Step.GlobalApart s)
    (inv : Inv fr 15 px py po n i acc) (hst : s.machine.global.store po.toNat 4 acc = .ok g') :
    ∃ s', Run.Reaches semantics linked id 2 s s' ∧ s'.machine.running id = false ∧
      Step.Kept id { s with machine := { s.machine with global := g' } } s' := by
  have hat : Step.At linked id s st15 (declsAt st15) := at_ h inv.func inv.pc inv.phase _
  obtain ⟨s1, hb1, h1, _, k1⟩ := PTX.Instructions.St.step_global fSt (a := po.toNat) (v := acc)
    h ha hat (Step.guardHolds_of_none guard15 s) form15
    (h.reads_reg (t := f32) (r := rS) (fit := .wide) rfl (by decide)
      (hasReg _ _ (by decide +kernel)) inv.acc)
    (evalsTo_ptr h 2 (hasReg _ _ (by decide +kernel)) inv.po) (by decide) hst
  have inv1 := inv.next
  have hat16 : Step.At linked id s1 st16 (declsAt st16) :=
    at_ h1 inv1.func inv1.pc inv1.phase _
  obtain ⟨s2, hb2, hr2, k2⟩ := PTX.Instructions.Ret.step .ret h1 hat16
    (Step.guardHolds_of_none guard16 s1) form16
  exact ⟨s2, (Run.Reaches.step h.running hb1).trans (Run.Reaches.step h1.running hb2), hr2,
    k1.trans k2⟩

/-! ## The arrays in memory -/

/-- The words `words?` reads are each where a load can read them. -/
theorem load_of_words {g : Mem} {a k : Nat} {ws : List (BitVec 32)} (h : words? g a k = some ws) :
    ws.length = k ∧ ∀ i (hi : i < ws.length), g.load (a + 4 * i) 4 = .ok ws[i] := by
  obtain ⟨hlen, hget⟩ := Machine.getElem?_of_mapM _ _ _ h
  rw [List.length_range] at hlen
  refine ⟨hlen, fun i hi => ?_⟩
  have := hget i
  rw [List.getElem?_eq_getElem hi, List.getElem?_range (by omega)] at this
  simp only [Option.bind_some] at this
  cases hl : g.load (a + 4 * i) 4 with
  | error e => simp [hl, Except.toOption] at this
  | ok v =>
    simp only [hl, Except.toOption, Option.some.injEq] at this
    rw [this]

/-- Words that loads read one after the other from `p`, in memory that lies below `2^64`,
are an array at `p`. -/
theorem arrayAt_of_loads {g : Mem} (hbound : ∀ r ∈ g.regions, r.base + r.size ≤ 2 ^ 64) :
    ∀ (ws : List (BitVec 32)) (p : BitVec 64),
      (∀ i (hi : i < ws.length), g.load (p.toNat + 4 * i) 4 = .ok ws[i]) → ArrayAt g p ws
  | [], _, _ => trivial
  | w :: ws, p, h => by
    have h0 := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h0
    refine ⟨h0, arrayAt_of_loads hbound ws (p + 4) fun i hi => ?_⟩
    -- The next element is loaded, so its address is below `2^64` and `p + 4` does not wrap.
    have h1 := h 1 (by simp only [List.length_cons]; omega)
    obtain ⟨_, r, hr, hc, _⟩ := Mem.load_inv h1
    have hb := hbound r hr
    simp only [Region.covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hp : (p + 4).toNat = p.toNat + 4 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
      simp
    have hi1 := h (i + 1) (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_succ] at hi1
    rw [hp, show p.toNat + 4 + 4 * i = p.toNat + 4 * (i + 1) by omega]
    exact hi1

/-! ## The theorem -/

/-- **The kernel computes the dot product.** -/
theorem correct : Correct := by
  intro l st M oracle x y out n xs ys sum g' hinit hg hb hargs hxs hys href hstore
  obtain ⟨fr0, p0, p1, p2, p3, h0, hf0, hpc0, hph0, hfr0, P⟩ := start hinit hg hb hargs oracle
  have ha0 : Step.GlobalApart ⟨M, oracle⟩ := Step.globalApart_init hinit oracle
  have hglob : M.global = st.global := (Machine.global_init hinit).1
  -- Before the loop.
  obtain ⟨s1, fr1, r1, h1, inv1, k1⟩ := first h0 ⟨hf0, hpc0, hph0, hfr0⟩ P
  -- The arrays.
  have hbound : ∀ r ∈ st.global.regions, r.base + r.size ≤ 2 ^ 64 := by
    have := Step.global_below_init hinit
    rw [address_bits, hglob] at this
    exact this
  obtain ⟨hlx, hgx⟩ := load_of_words hxs
  obtain ⟨hly, hgy⟩ := load_of_words hys
  have hax := arrayAt_of_loads hbound xs x hgx
  have hay := arrayAt_of_loads hbound ys y hgy
  -- The loop.
  obtain ⟨s2, fr2, px', py', r2, h2, inv2, k2⟩ := loop st.global xs ys h1 (ha0.kept k1)
    (k1.global.trans hglob) inv1 (hlx.trans hly.symm) (by simpa using hlx) hax hay href
  have k12 := k1.trans k2
  -- The store and the return.
  obtain ⟨s3, r3, hrun, k3⟩ := last h2 (ha0.kept k12) inv2
    (by rw [k12.global, hglob]; exact hstore)
  have hsole : Run.Sole s3.machine ⟨0, 0⟩ :=
    k3.sole (show Run.Sole s2.machine ⟨0, 0⟩ from k12.sole (Run.sole_of_init hinit hg hb))
  refine ⟨s3, ((r1.trans r2).trans r3).ends (Run.done_of_sole hsole hrun), k3.global, ?_, ?_⟩
  · rw [k3.const]
    show s2.machine.const = st.const
    rw [k12.const]
    exact (Machine.global_init hinit).2
  · rw [k3.oracle]
    exact k12.oracle

/-- **That is all the launch can do.** Under what `Correct` asks for, every way the
launch ends leaves the sum at `out` and global memory otherwise as it was, and no
behaviour of the launch fails: there is one thread, so there is one run. -/
theorem correct_all {l : Launch} {st : Start} {M : Machine} {oracle : List Nat}
    {x y out : BitVec 64} {n : BitVec 32} {xs ys : List (BitVec 32)} {sum : BitVec 32}
    {g' : Mem} (hinit : Machine.init linked l st = some M) (hg : l.grid.count = 1)
    (hb : l.block.count = 1) (hargs : st.args = [arg 8 x, arg 8 y, arg 8 out, arg 4 n])
    (hxs : words? st.global x.toNat n.toNat = some xs)
    (hys : words? st.global y.toNat n.toNat = some ys) (href : ref xs ys = some sum)
    (hstore : st.global.store out.toNat 4 sum = .ok g') :
    (∀ s', Run.Ends semantics linked ⟨M, oracle⟩ s' →
      s'.machine.global = g' ∧ s'.machine.const = st.const ∧ s'.oracle = oracle) ∧
    ∀ f, ¬ Run.Fails semantics linked ⟨M, oracle⟩ f := by
  obtain ⟨s0, hends, h1, h2, h3⟩ :=
    correct l st M oracle x y out n xs ys sum g' hinit hg hb hargs hxs hys href hstore
  have hsole : Run.Sole (⟨M, oracle⟩ : Exec).machine ⟨0, 0⟩ := Run.sole_of_init hinit hg hb
  refine ⟨fun s' h' => ?_, Run.not_fails_of_ends hsole hends⟩
  rw [Run.ends_unique hsole h' hends]
  exact ⟨h1, h2, h3⟩

end PTX.Kernels.Dot
