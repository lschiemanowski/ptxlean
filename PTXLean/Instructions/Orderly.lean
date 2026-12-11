module

public import PTXLean.Instructions.Set
public import PTXLean.Core.Logic.Orderly

/-!
# The instruction set is orderly

`Step.Orderly` (`Core/Logic/Complete.lean`) is the condition on an instruction set under
which a barrier that is complete has a thread whose step completes it, or reports the
undefined behaviour of the barrier. Here it is proved
of the instruction set of PTX, from its programs (`Step.orderly_of_parks`,
`Core/Logic/Orderly.lean`):

* the program of every form but the barriers performs no arrival at a barrier of a CTA
  or of the cluster (`Interp.Calm`; an arrive-on at an `mbarrier` object is not one): one
  theorem for each, proved by the tactic `calm` from the programs it is made of;
* the programs of `bar.sync`, `bar.arrive` and `bar.red` end with one arrival at a barrier
  of the CTA, after which the thread stays at the instruction, and `bar.arrive`, which
  does not wait for the other warps, names a count; the program of `barrier.cluster`
  ends with the arrival at the barrier of the cluster (`Step.Parks`);
* a thread waits at every form that arrives (`waits_of_arrives`);
* what a thread does in a group step (`Collective.accept`) performs no arrival.

To add an instruction: a theorem for its program, and a case in `parks_exec`; for a
program its file defines and others use, a theorem and a rule for `calm_leaf`; for an
instruction a group executes, a theorem for its `accept` and a case in `calm_accept`.
-/

@[expose] public section

namespace PTX

namespace Instructions

open Interp Step

/-! ## The programs instructions are made of -/

theorem calm_addr (space : Option StateSpace) (entry : Bool) (a : Addr) :
    Calm (Addr.eval space entry a) := by
  unfold Addr.eval; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_addr _ _ _)

theorem calm_writeFloat (t : DataType) (dst : LAtom) (v : FVal) : Calm (writeFloat t dst v) := by
  unfold writeFloat; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_writeFloat _ _ _)

theorem calm_writeFloats (t : DataType) (dst : LAtom) (vs : List FVal) :
    Calm (writeFloats t dst vs) := by
  unfold writeFloats; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_writeFloats _ _ _)

theorem calm_writeAmong (t : DataType) (dst : LAtom) (ok : FVal → Bool) :
    Calm (writeAmong t dst ok) := by
  unfold writeAmong; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_writeAmong _ _ _)

theorem calm_chunks (src dst : Access) : ∀ a d k, Calm (CpAsync.chunks src dst a d k)
  | _, _, 0 => by unfold CpAsync.chunks; exact .pure _
  | a, d, k + 1 => by
    unfold CpAsync.chunks
    exact Calm.bind (Calm.perform _ rfl) fun _ =>
      Calm.bind (Calm.perform _ rfl) fun _ => calm_chunks src dst _ _ k

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_chunks _ _ _ _ _)

theorem calm_mov_source (f : Mov.Form) : Calm (Mov.source f) := by unfold Mov.source; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_mov_source _)

theorem calm_addFloat_result (f : AddFloat.Form) (a b : BitVec f.t.width) :
    Calm (AddFloat.result f a b) := by
  unfold AddFloat.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_addFloat_result _ _ _)

theorem calm_addFloat_pairResult (f : AddFloat.Pair) (a b : BitVec DataType.f32x2.width) :
    Calm (AddFloat.pairResult f a b) := by
  unfold AddFloat.pairResult; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_addFloat_pairResult _ _ _)

theorem calm_addMixed_result (f : AddMixed.Form) (a : BitVec f.n.width)
    (c : BitVec DataType.f32.width) : Calm (AddMixed.result f a c) := by
  unfold AddMixed.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_addMixed_result _ _ _)

theorem calm_addMixed_packedResult (f : AddMixed.Packed) (a : BitVec f.ta.width)
    (c : BitVec DataType.f32x2.width) : Calm (AddMixed.packedResult f a c) := by
  unfold AddMixed.packedResult; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_addMixed_packedResult _ _ _)

theorem calm_subFloat_result (f : SubFloat.Form) (a b : BitVec f.t.width) :
    Calm (SubFloat.result f a b) := by
  unfold SubFloat.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_subFloat_result _ _ _)

theorem calm_subFloat_pairResult (f : SubFloat.Pair) (a b : BitVec DataType.f32x2.width) :
    Calm (SubFloat.pairResult f a b) := by
  unfold SubFloat.pairResult; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_subFloat_pairResult _ _ _)

theorem calm_addHalf_result (f : AddHalf.Form) (a b : BitVec f.t.width) :
    Calm (AddHalf.result f a b) := by
  unfold AddHalf.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_addHalf_result _ _ _)

theorem calm_subHalf_result (f : SubHalf.Form) (a b : BitVec f.t.width) :
    Calm (SubHalf.result f a b) := by
  unfold SubHalf.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_subHalf_result _ _ _)

theorem calm_subMixed_result (f : SubMixed.Form) (a : BitVec f.n.width)
    (c : BitVec DataType.f32.width) : Calm (SubMixed.result f a c) := by
  unfold SubMixed.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_subMixed_result _ _ _)

theorem calm_subMixed_packedResult (f : SubMixed.Packed) (a : BitVec f.ta.width)
    (c : BitVec DataType.f32x2.width) : Calm (SubMixed.packedResult f a c) := by
  unfold SubMixed.packedResult; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_subMixed_packedResult _ _ _)

theorem calm_minMaxFloat_result (f : MinMaxFloat.Form) (v : FVal) :
    Calm (MinMaxFloat.result f v) := by
  unfold MinMaxFloat.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_minMaxFloat_result _ _)

theorem calm_cvt_writeValue (f : Cvt.FloatForm) (v : FVal) : Calm (Cvt.writeValue f v) := by
  unfold Cvt.writeValue; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_cvt_writeValue _ _)

theorem calm_cvt_resultFloat (f : Cvt.FloatForm) (x : BitVec f.a.width) :
    Calm (Cvt.resultFloat f x) := by
  unfold Cvt.resultFloat; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_cvt_resultFloat _ _)

theorem calm_rcp_result (f : Rcp.Form) (a : BitVec f.t.width) : Calm (Rcp.result f a) := by
  unfold Rcp.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_rcp_result _ _)

theorem calm_rcpApproxF64_result (f : RcpApproxFtzF64.Form) (a : BitVec DataType.f64.width) :
    Calm (RcpApproxFtzF64.result f a) := by
  unfold RcpApproxFtzF64.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_rcpApproxF64_result _ _)

theorem calm_divFloat_result (f : DivFloat.Form) (a b : BitVec f.t.width) :
    Calm (DivFloat.result f a b) := by
  unfold DivFloat.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_divFloat_result _ _ _)

theorem calm_absFloat_result (f : AbsFloat.Form) (a : BitVec f.t.width) :
    Calm (AbsFloat.result f a) := by
  unfold AbsFloat.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_absFloat_result _ _)

theorem calm_absHalf_result (f : AbsHalf.Form) (a : BitVec f.t.width) :
    Calm (AbsHalf.result f a) := by
  unfold AbsHalf.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_absHalf_result _ _)

theorem calm_sqrt_result (f : Sqrt.Form) (a : BitVec f.t.width) : Calm (Sqrt.result f a) := by
  unfold Sqrt.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_sqrt_result _ _)

theorem calm_rsqrt_result (f : Rsqrt.Form) (a : BitVec f.t.width) : Calm (Rsqrt.result f a) := by
  unfold Rsqrt.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_rsqrt_result _ _)

theorem calm_rsqrtApproxF64_result (f : RsqrtApproxFtzF64.Form) (a : BitVec DataType.f64.width) :
    Calm (RsqrtApproxFtzF64.result f a) := by
  unfold RsqrtApproxFtzF64.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_rsqrtApproxF64_result _ _)

theorem calm_sin_result (f : Sin.Form) (a : BitVec f.t.width) : Calm (Sin.result f a) := by
  unfold Sin.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_sin_result _ _)

theorem calm_cos_result (f : Cos.Form) (a : BitVec f.t.width) : Calm (Cos.result f a) := by
  unfold Cos.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_cos_result _ _)

theorem calm_lg2_result (f : Lg2.Form) (a : BitVec f.t.width) : Calm (Lg2.result f a) := by
  unfold Lg2.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_lg2_result _ _)

theorem calm_ex2_result (f : Ex2.Form) (a : BitVec f.t.width) : Calm (Ex2.result f a) := by
  unfold Ex2.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_ex2_result _ _)

theorem calm_ex2Half_result (f : Ex2Half.Form) (a : BitVec f.t.width) :
    Calm (Ex2Half.result f a) := by
  unfold Ex2Half.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_ex2Half_result _ _)

theorem calm_tanh_result (f : Tanh.Form) (a : BitVec f.t.width) : Calm (Tanh.result f a) := by
  unfold Tanh.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_tanh_result _ _)

theorem calm_tanhHalf_result (f : TanhHalf.Form) (a : BitVec f.t.width) :
    Calm (TanhHalf.result f a) := by
  unfold TanhHalf.result; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_tanhHalf_result _ _)

theorem calm_call_target (f : Call.Form) : Calm (Call.target f) := by unfold Call.target; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_call_target _)

theorem calm_shfl_taken (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat))
    (j : Nat) : Calm (Shfl.taken lane own table j) := by
  unfold Shfl.taken; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_shfl_taken _ _ _ _)

/-! ## The programs of the instructions -/

theorem calm_mov : ∀ f, Calm (Mov.exec f) := by
  intro f; unfold Mov.exec; calm

theorem calm_add : ∀ f, Calm (Add.exec f) := by
  intro f; unfold Add.exec; calm

theorem calm_addFloat : ∀ f, Calm (AddFloat.exec f) := by
  intro f; unfold AddFloat.exec; calm

theorem calm_addFloatPair : ∀ f, Calm (AddFloat.execPair f) := by
  intro f; unfold AddFloat.execPair; calm

theorem calm_subFloat : ∀ f, Calm (SubFloat.exec f) := by
  intro f; unfold SubFloat.exec; calm

theorem calm_subFloatPair : ∀ f, Calm (SubFloat.execPair f) := by
  intro f; unfold SubFloat.execPair; calm

theorem calm_addHalf : ∀ f, Calm (AddHalf.exec f) := by
  intro f; unfold AddHalf.exec; calm

theorem calm_subHalf : ∀ f, Calm (SubHalf.exec f) := by
  intro f; unfold SubHalf.exec; calm

theorem calm_subMixed : ∀ f, Calm (SubMixed.exec f) := by
  intro f; unfold SubMixed.exec; calm

theorem calm_subMixedPacked : ∀ f, Calm (SubMixed.execPacked f) := by
  intro f; unfold SubMixed.execPacked; calm

theorem calm_addMixed : ∀ f, Calm (AddMixed.exec f) := by
  intro f; unfold AddMixed.exec; calm

theorem calm_addMixedPacked : ∀ f, Calm (AddMixed.execPacked f) := by
  intro f; unfold AddMixed.execPacked; calm

theorem calm_addc : ∀ f, Calm (Addc.exec f) := by
  intro f; unfold Addc.exec; calm

theorem calm_subc : ∀ f, Calm (Subc.exec f) := by
  intro f; unfold Subc.exec; calm

theorem calm_madc : ∀ f, Calm (Madc.exec f) := by
  intro f; unfold Madc.exec; calm

theorem calm_sub : ∀ f, Calm (Sub.exec f) := by
  intro f; unfold Sub.exec; calm

theorem calm_mulInt : ∀ f, Calm (MulInt.exec f) := by
  intro f; unfold MulInt.exec; calm

theorem calm_madInt : ∀ f, Calm (MadInt.exec f) := by
  intro f; unfold MadInt.exec; calm

theorem calm_clmad : ∀ f, Calm (Clmad.exec f) := by
  intro f; unfold Clmad.exec; calm

theorem calm_mul24 : ∀ f, Calm (Mul24.exec f) := by
  intro f; unfold Mul24.exec; calm

theorem calm_mad24 : ∀ f, Calm (Mad24.exec f) := by
  intro f; unfold Mad24.exec; calm

theorem calm_sad : ∀ f, Calm (Sad.exec f) := by
  intro f; unfold Sad.exec; calm

theorem calm_divInt : ∀ f, Calm (DivInt.exec f) := by
  intro f; unfold DivInt.exec DivRem.execEither DivRem.resultEither; calm

theorem calm_remInt : ∀ f, Calm (RemInt.exec f) := by
  intro f; unfold RemInt.exec DivRem.execEither DivRem.resultEither; calm
theorem calm_absInt : ∀ f, Calm (AbsInt.exec f) := by
  intro f; unfold AbsInt.exec LogicShift.Unary.exec; calm

theorem calm_neg : ∀ f, Calm (Neg.exec f) := by
  intro f; unfold Neg.exec LogicShift.Unary.exec; calm

theorem calm_negFloat : ∀ f, Calm (NegFloat.exec f) := by
  intro f; unfold NegFloat.exec; calm

theorem calm_negHalf : ∀ f, Calm (NegHalf.exec f) := by
  intro f; unfold NegHalf.exec; calm

theorem calm_minInt : ∀ f, Calm (MinInt.exec f) := by
  intro f; unfold MinInt.exec MinMax.exec LogicShift.Binary.exec; calm

theorem calm_maxInt : ∀ f, Calm (MaxInt.exec f) := by
  intro f; unfold MaxInt.exec MinMax.exec LogicShift.Binary.exec; calm

theorem calm_minFloat : ∀ f, Calm (MinFloat.exec f) := by
  intro f; unfold MinFloat.exec MinMaxFloat.exec; calm

theorem calm_maxFloat : ∀ f, Calm (MaxFloat.exec f) := by
  intro f; unfold MaxFloat.exec MinMaxFloat.exec; calm

theorem calm_minHalf : ∀ f, Calm (MinHalf.exec f) := by
  intro f; unfold MinHalf.exec MinMaxHalf.exec; calm

theorem calm_maxHalf : ∀ f, Calm (MaxHalf.exec f) := by
  intro f; unfold MaxHalf.exec MinMaxHalf.exec; calm

theorem calm_copysign : ∀ f, Calm (CopySign.exec f) := by
  intro f; unfold CopySign.exec LogicShift.Binary.exec; calm

theorem calm_popc : ∀ f, Calm (Popc.exec f) := by
  intro f; unfold Popc.exec; calm

theorem calm_clz : ∀ f, Calm (Clz.exec f) := by
  intro f; unfold Clz.exec; calm

theorem calm_bfind : ∀ f, Calm (Bfind.exec f) := by
  intro f; unfold Bfind.exec; calm

theorem calm_brev : ∀ f, Calm (Brev.exec f) := by
  intro f; unfold Brev.exec LogicShift.Unary.exec; calm

theorem calm_fns : ∀ f, Calm (Fns.exec f) := by
  intro f; unfold Fns.exec; calm

theorem calm_bfe : ∀ f, Calm (Bfe.exec f) := by
  intro f; unfold Bfe.exec; calm

theorem calm_bfi : ∀ f, Calm (Bfi.exec f) := by
  intro f; unfold Bfi.exec; calm

theorem calm_and : ∀ f, Calm (And.exec f) := by
  intro f; unfold And.exec LogicShift.Binary.exec; calm

theorem calm_or : ∀ f, Calm (Or.exec f) := by
  intro f; unfold Or.exec LogicShift.Binary.exec; calm

theorem calm_xor : ∀ f, Calm (Xor.exec f) := by
  intro f; unfold Xor.exec LogicShift.Binary.exec; calm

theorem calm_not : ∀ f, Calm (Not.exec f) := by
  intro f; unfold Not.exec LogicShift.Unary.exec; calm

theorem calm_cnot : ∀ f, Calm (Cnot.exec f) := by
  intro f; unfold Cnot.exec LogicShift.Unary.exec; calm
theorem calm_lop3 : ∀ f, Calm (Lop3.exec f) := by
  intro f; unfold Lop3.exec; calm

theorem calm_shf : ∀ f, Calm (Shf.exec f) := by
  intro f; unfold Shf.exec; calm

theorem calm_shl : ∀ f, Calm (Shl.exec f) := by
  intro f; unfold Shl.exec LogicShift.Shift.exec; calm

theorem calm_shr : ∀ f, Calm (Shr.exec f) := by
  intro f; unfold Shr.exec LogicShift.Shift.exec; calm

theorem calm_cvt : ∀ f, Calm (Cvt.exec f) := by
  intro f; unfold Cvt.exec; calm

theorem calm_cvta_inParam : ∀ l x, Calm (Cvta.inParam l x) := by
  intro l x
  induction l with
  | nil => unfold Cvta.inParam; calm
  | cons e rest ih => obtain ⟨v, n⟩ := e; unfold Cvta.inParam; calm <;> exact ih

theorem calm_isspacep : ∀ f, Calm (Isspacep.exec f) := by
  intro f; unfold Isspacep.exec Isspacep.source Cvta.place; calm

theorem calm_cvta : ∀ f, Calm (Cvta.exec f) := by
  intro f; unfold Cvta.exec Cvta.source Cvta.place Cvta.refuse Cvta.admits; calm
  all_goals exact calm_cvta_inParam _ _

theorem calm_cvtFloat : ∀ f, Calm (Cvt.execFloat f) := by
  intro f; unfold Cvt.execFloat; calm

theorem calm_cvtPack : ∀ f, Calm (CvtPack.exec f) := by
  intro f; unfold CvtPack.exec; calm

theorem calm_szext : ∀ f, Calm (Szext.exec f) := by
  intro f; unfold Szext.exec; calm

theorem calm_bmsk : ∀ f, Calm (Bmsk.exec f) := by
  intro f; unfold Bmsk.exec; calm

theorem calm_dp4a : ∀ f, Calm (Dp4a.exec f) := by
  intro f; unfold Dp4a.exec; calm

theorem calm_dp2a : ∀ f, Calm (Dp2a.exec f) := by
  intro f; unfold Dp2a.exec; calm

theorem calm_cp : ∀ f, Calm (CpAsync.exec f) := by
  intro f; unfold CpAsync.exec; calm

theorem calm_mbar : ∀ f, Calm (Mbarrier.exec f) := by
  intro f; unfold Mbarrier.exec; calm

theorem calm_fence : ∀ f, Calm (Fence.exec f) := by
  intro f; unfold Fence.exec; calm

theorem calm_trap : ∀ f, Calm (Trap.exec f) := by
  intro f; unfold Trap.exec; calm

theorem calm_nanosleep : ∀ f, Calm (Nanosleep.exec f) := by
  intro f; unfold Nanosleep.exec; calm

theorem calm_pmevent : ∀ f, Calm (Pmevent.exec f) := by
  intro f; unfold Pmevent.exec; calm

theorem calm_exit : ∀ f, Calm (Exit.exec f) := by
  intro f; unfold Exit.exec; calm

theorem calm_traceMark : ∀ f, Calm (TraceMark.exec f) := by
  intro f; unfold TraceMark.exec; calm

theorem calm_discard : ∀ f, Calm (Discard.exec f) := by
  intro f; unfold Discard.exec; calm

theorem calm_createpolicy : ∀ f, Calm (Createpolicy.exec f) := by
  intro f; unfold Createpolicy.exec Createpolicy.policy; calm

theorem calm_stack : ∀ f, Calm (Stack.exec f) := by
  intro f; unfold Stack.exec; calm

theorem calm_vadd : ∀ f, Calm (Vadd.exec f) := by
  intro f; unfold Vadd.exec Vadd.readC; calm

theorem calm_activemask : ∀ f, Calm (Activemask.exec f) := by
  intro f; unfold Activemask.exec; calm

theorem calm_griddepcontrol : ∀ f, Calm (Griddepcontrol.exec f) := by
  intro f; unfold Griddepcontrol.exec; calm

theorem calm_atom : ∀ f, Calm (Atom.exec f) := by
  intro f; unfold Atom.exec; calm

theorem calm_ld : ∀ f, Calm (Ld.exec f) := by
  intro f; unfold Ld.exec; calm

theorem calm_ldVec : ∀ f, Calm (Ld.execVec f) := by
  intro f; unfold Ld.execVec; calm

theorem calm_ownSlice (a : Addr) (n : Nat) : Calm (Ld.ownSlice a n) := by
  cases a <;> (unfold Ld.ownSlice; calm)

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_ownSlice _ _)

theorem calm_ldCluster : ∀ f, Calm (Ld.execCluster f) := by
  intro f; unfold Ld.execCluster; calm

theorem calm_stOwnSlice (a : Addr) (n : Nat) : Calm (St.ownSlice a n) := by
  cases a <;> (unfold St.ownSlice; calm)

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_stOwnSlice _ _)

theorem calm_st : ∀ f, Calm (St.exec f) := by
  intro f; unfold St.exec; calm

theorem calm_stVec : ∀ f, Calm (St.execVec f) := by
  intro f; unfold St.execVec; calm

theorem calm_stCluster : ∀ f, Calm (St.execCluster f) := by
  intro f; unfold St.execCluster; calm

theorem calm_ret : ∀ f, Calm (Ret.exec f) := by
  intro f; unfold Ret.exec; calm

theorem calm_bra : ∀ f, Calm (Bra.exec f) := by
  intro f; unfold Bra.exec; calm

theorem calm_setCmp : ∀ f, Calm (SetCompare.exec f) := by
  intro f; unfold SetCompare.exec; calm

theorem calm_setPacked : ∀ f, Calm (SetCompare.execPacked f) := by
  intro f; unfold SetCompare.execPacked SetCompare.readPacked; calm

theorem calm_setp : ∀ f, Calm (Setp.exec f) := by
  intro f; unfold Setp.exec; calm

theorem calm_setHalf : ∀ f, Calm (SetHalf.exec f) := by
  intro f; unfold SetHalf.exec; calm

theorem calm_setpHalf : ∀ f, Calm (SetpHalf.exec f) := by
  intro f; unfold SetpHalf.exec SetpHalf.third; calm

theorem calm_selp : ∀ f, Calm (Selp.exec f) := by
  intro f; unfold Selp.exec CompareSelect.Select.exec; calm

theorem calm_slct : ∀ f, Calm (Slct.exec f) := by
  intro f; unfold Slct.exec CompareSelect.Select.exec; calm

theorem calm_call : ∀ f, Calm (Call.exec f) := by
  intro f; unfold Call.exec; calm

theorem calm_fma : ∀ f, Calm (Fma.exec f) := by
  intro f; unfold Fma.exec; calm

theorem calm_fmaPair : ∀ f, Calm (Fma.execPair f) := by
  intro f; unfold Fma.execPair; calm

theorem calm_fmaHalf : ∀ f, Calm (FmaHalf.exec f) := by
  intro f; unfold FmaHalf.exec; calm

theorem calm_fmaMixed : ∀ f, Calm (FmaMixed.exec f) := by
  intro f; unfold FmaMixed.exec; calm

theorem calm_madFloat : ∀ f, Calm (MadFloat.exec f) := fun f => calm_fma f.toFma

theorem calm_rcp : ∀ f, Calm (Rcp.exec f) := by
  intro f; unfold Rcp.exec; calm

theorem calm_rcpApproxF64 : ∀ f, Calm (RcpApproxFtzF64.exec f) := by
  intro f; unfold RcpApproxFtzF64.exec; calm

theorem calm_divFloat : ∀ f, Calm (DivFloat.exec f) := by
  intro f; unfold DivFloat.exec; calm

theorem calm_absFloat : ∀ f, Calm (AbsFloat.exec f) := by
  intro f; unfold AbsFloat.exec; calm

theorem calm_absHalf : ∀ f, Calm (AbsHalf.exec f) := by
  intro f; unfold AbsHalf.exec; calm

theorem calm_sqrt : ∀ f, Calm (Sqrt.exec f) := by
  intro f; unfold Sqrt.exec; calm

theorem calm_testp : ∀ f, Calm (Testp.exec f) := by
  intro f; unfold Testp.exec; calm

theorem calm_rsqrt : ∀ f, Calm (Rsqrt.exec f) := by
  intro f; unfold Rsqrt.exec; calm

theorem calm_rsqrtApproxF64 : ∀ f, Calm (RsqrtApproxFtzF64.exec f) := by
  intro f; unfold RsqrtApproxFtzF64.exec; calm

theorem calm_sin : ∀ f, Calm (Sin.exec f) := by
  intro f; unfold Sin.exec; calm

theorem calm_cos : ∀ f, Calm (Cos.exec f) := by
  intro f; unfold Cos.exec; calm

theorem calm_lg2 : ∀ f, Calm (Lg2.exec f) := by
  intro f; unfold Lg2.exec; calm

theorem calm_ex2 : ∀ f, Calm (Ex2.exec f) := by
  intro f; unfold Ex2.exec; calm

theorem calm_ex2Half : ∀ f, Calm (Ex2Half.exec f) := by
  intro f; unfold Ex2Half.exec; calm

theorem calm_tanh : ∀ f, Calm (Tanh.exec f) := by
  intro f; unfold Tanh.exec; calm

theorem calm_tanhHalf : ∀ f, Calm (TanhHalf.exec f) := by
  intro f; unfold TanhHalf.exec; calm

theorem calm_mul : ∀ f, Calm (Mul.exec f) := by
  intro f; unfold Mul.exec; calm

theorem calm_mulPair : ∀ f, Calm (Mul.execPair f) := by
  intro f; unfold Mul.execPair; calm

theorem calm_mulHalf : ∀ f, Calm (MulHalf.exec f) := by
  intro f; unfold MulHalf.exec; calm

theorem calm_mulMixed : ∀ f, Calm (MulMixed.exec f) := by
  intro f; unfold MulMixed.exec; calm

theorem calm_shfl : ∀ f, Calm (Shfl.exec f) := by
  intro f; unfold Shfl.exec; calm

theorem calm_shflOld : ∀ f, Calm (Shfl.execLegacy f) := by
  intro f; unfold Shfl.execLegacy; calm

theorem calm_prmt : ∀ f, Calm (Prmt.exec f) := by
  intro f; unfold Prmt.exec; calm

theorem calm_vote : ∀ f, Calm (Vote.exec f) := by
  intro f; unfold Vote.exec; calm

theorem calm_mma : ∀ f, Calm (Mma.exec f) := by
  intro f; unfold Mma.exec; calm

theorem calm_mmaFloat : ∀ f, Calm (MmaFloat.exec f) := by
  intro f; unfold MmaFloat.exec; calm

/-! ## What a thread does in a group step -/

theorem calm_shfl_accept (f : Shfl.Form) (lane : Nat) (d : List Nat)
    (table : Nat → Option (List Nat)) : Calm (Shfl.accept f lane d table) := by
  unfold Shfl.accept; calm

theorem calm_vote_accept (f : Vote.Form) (lane : Nat) (d : List Nat)
    (table : Nat → Option (List Nat)) : Calm (Vote.accept f lane d table) := by
  unfold Vote.accept; calm

theorem calm_mma_accept (f : Mma.Form) (lane : Nat) (d : List Nat)
    (table : Nat → Option (List Nat)) : Calm (Mma.accept f lane d table) := by
  unfold Mma.accept; calm

theorem calm_mmaFloat_accept (f : MmaFloat.Form) (lane : Nat) (d : List Nat)
    (table : Nat → Option (List Nat)) : Calm (MmaFloat.accept f lane d table) := by
  unfold MmaFloat.accept; calm

/-- **What a thread does in a group step performs no arrival.** -/
theorem calm_accept (f : Form) (c : Collective) (h : collective f = some c) (lane : Nat)
    (d : List Nat) (table : Nat → Option (List Nat)) : Calm (c.accept lane d table) := by
  cases f <;> simp only [collective, reduceCtorEq] at h
  case shfl f => cases h; exact calm_shfl_accept f lane d table
  case vote f =>
    unfold Vote.collective? at h
    split at h
    · cases h; exact calm_vote_accept f lane d table
    · cases h
  case mma f => cases h; exact calm_mma_accept f lane d table
  case mmaFloat f => cases h; exact calm_mmaFloat_accept f lane d table

/-! ## The barriers -/

/-- `bar.sync`: the operands are read, the thread arrives to wait, and stays. -/
theorem parks_bar (f : Bar.Form) : Parks true (Bar.exec f) := by
  unfold Bar.exec
  refine Parks.bind (calm_read _ _ _) fun a => Parks.bind (by calm) fun count => ?_
  exact Parks.arrive _ _ _ _ _ 1 rfl (fun h => nomatch h) (by decide) fun _ => rfl

/-- `bar.arrive`, which names a count, and `bar.red`: one arrival at a barrier of the CTA.
`barrier.cluster`: the arrival at the barrier of the cluster. -/
theorem parks_barMore (f : Bar.More) : Parks f.arrives (Bar.execMore f) := by
  cases f with
  | arrive a b aligned needs =>
    unfold Bar.execMore
    exact Parks.bind (calm_read _ _ _) fun x => Parks.bind (calm_read _ _ _) fun n =>
      Parks.arrive _ _ _ _ _ 1 rfl (fun _ => rfl) (by decide) fun _ => rfl
  | red op dst a b c aligned needs =>
    unfold Bar.execMore
    refine Parks.bind (calm_read _ _ _) fun x => Parks.bind (by calm) fun count =>
      Parks.bind (calm_read _ _ _) fun v => ?_
    exact Parks.bring _ _ _ _ _ 1 rfl (by decide) fun _ => rfl
  | cluster wait aligned sync needs =>
    unfold Bar.execMore
    exact Parks.cluster _ _ _ _ 1 rfl (by decide) fun _ => rfl

/-! ## The instruction set -/

/-- **The program of every form parks**: it performs no arrival, or it is a barrier and
ends with its one arrival. -/
theorem parks_exec : ∀ f : Form, Parks (arrives f) (exec f)
  | .bar f => parks_bar f
  | .barMore f => parks_barMore f
  | .mov f => .of_calm (calm_mov f)
  | .add f => .of_calm (calm_add f)
  | .addFloat f => .of_calm (calm_addFloat f)
  | .addFloatPair f => .of_calm (calm_addFloatPair f)
  | .addHalf f => .of_calm (calm_addHalf f)
  | .addMixed f => .of_calm (calm_addMixed f)
  | .addMixedPacked f => .of_calm (calm_addMixedPacked f)
  | .addc f => .of_calm (calm_addc f)
  | .subc f => .of_calm (calm_subc f)
  | .madc f => .of_calm (calm_madc f)
  | .subFloat f => .of_calm (calm_subFloat f)
  | .subFloatPair f => .of_calm (calm_subFloatPair f)
  | .subHalf f => .of_calm (calm_subHalf f)
  | .subMixed f => .of_calm (calm_subMixed f)
  | .subMixedPacked f => .of_calm (calm_subMixedPacked f)
  | .sub f => .of_calm (calm_sub f)
  | .mulInt f => .of_calm (calm_mulInt f)
  | .madInt f => .of_calm (calm_madInt f)
  | .clmad f => .of_calm (calm_clmad f)
  | .madFloat f => .of_calm (calm_madFloat f)
  | .mul24 f => .of_calm (calm_mul24 f)
  | .mad24 f => .of_calm (calm_mad24 f)
  | .sad f => .of_calm (calm_sad f)
  | .divInt f => .of_calm (calm_divInt f)
  | .remInt f => .of_calm (calm_remInt f)
  | .absInt f => .of_calm (calm_absInt f)
  | .neg f => .of_calm (calm_neg f)
  | .negFloat f => .of_calm (calm_negFloat f)
  | .negHalf f => .of_calm (calm_negHalf f)
  | .minInt f => .of_calm (calm_minInt f)
  | .maxInt f => .of_calm (calm_maxInt f)
  | .minFloat f => .of_calm (calm_minFloat f)
  | .maxFloat f => .of_calm (calm_maxFloat f)
  | .minHalf f => .of_calm (calm_minHalf f)
  | .maxHalf f => .of_calm (calm_maxHalf f)
  | .popc f => .of_calm (calm_popc f)
  | .clz f => .of_calm (calm_clz f)
  | .bfind f => .of_calm (calm_bfind f)
  | .brev f => .of_calm (calm_brev f)
  | .fns f => .of_calm (calm_fns f)
  | .bfe f => .of_calm (calm_bfe f)
  | .bfi f => .of_calm (calm_bfi f)
  | .cvt f => .of_calm (calm_cvt f)
  | .isspacep f => .of_calm (calm_isspacep f)
  | .cvta f => .of_calm (calm_cvta f)
  | .cvtFloat f => .of_calm (calm_cvtFloat f)
  | .cvtPack f => .of_calm (calm_cvtPack f)
  | .szext f => .of_calm (calm_szext f)
  | .bmsk f => .of_calm (calm_bmsk f)
  | .dp4a f => .of_calm (calm_dp4a f)
  | .dp2a f => .of_calm (calm_dp2a f)
  | .copysign f => .of_calm (calm_copysign f)
  | .cp f => .of_calm (calm_cp f)
  | .mbar f => .of_calm (calm_mbar f)
  | .fence f => .of_calm (calm_fence f)
  | .trap f => .of_calm (calm_trap f)
  | .nanosleep f => .of_calm (calm_nanosleep f)
  | .pmevent f => .of_calm (calm_pmevent f)
  | .exit f => .of_calm (calm_exit f)
  | .traceMark f => .of_calm (calm_traceMark f)
  | .discard f => .of_calm (calm_discard f)
  | .createpolicy f => .of_calm (calm_createpolicy f)
  | .stack f => .of_calm (calm_stack f)
  | .vadd f => .of_calm (calm_vadd f)
  | .activemask f => .of_calm (calm_activemask f)
  | .griddepcontrol f => .of_calm (calm_griddepcontrol f)
  | .atom f => .of_calm (calm_atom f)
  | .ld f => .of_calm (calm_ld f)
  | .ldVec f => .of_calm (calm_ldVec f)
  | .ldCluster f => .of_calm (calm_ldCluster f)
  | .st f => .of_calm (calm_st f)
  | .stVec f => .of_calm (calm_stVec f)
  | .stCluster f => .of_calm (calm_stCluster f)
  | .ret f => .of_calm (calm_ret f)
  | .bra f => .of_calm (calm_bra f)
  | .setCmp f => .of_calm (calm_setCmp f)
  | .setPacked f => .of_calm (calm_setPacked f)
  | .setHalf f => .of_calm (calm_setHalf f)
  | .setp f => .of_calm (calm_setp f)
  | .setpHalf f => .of_calm (calm_setpHalf f)
  | .selp f => .of_calm (calm_selp f)
  | .slct f => .of_calm (calm_slct f)
  | .and f => .of_calm (calm_and f)
  | .or f => .of_calm (calm_or f)
  | .xor f => .of_calm (calm_xor f)
  | .not f => .of_calm (calm_not f)
  | .cnot f => .of_calm (calm_cnot f)
  | .lop3 f => .of_calm (calm_lop3 f)
  | .shf f => .of_calm (calm_shf f)
  | .shl f => .of_calm (calm_shl f)
  | .shr f => .of_calm (calm_shr f)
  | .call f => .of_calm (calm_call f)
  | .fma f => .of_calm (calm_fma f)
  | .fmaPair f => .of_calm (calm_fmaPair f)
  | .fmaHalf f => .of_calm (calm_fmaHalf f)
  | .fmaMixed f => .of_calm (calm_fmaMixed f)
  | .rcp f => .of_calm (calm_rcp f)
  | .rcpApproxF64 f => .of_calm (calm_rcpApproxF64 f)
  | .divFloat f => .of_calm (calm_divFloat f)
  | .absFloat f => .of_calm (calm_absFloat f)
  | .absHalf f => .of_calm (calm_absHalf f)
  | .sqrt f => .of_calm (calm_sqrt f)
  | .testp f => .of_calm (calm_testp f)
  | .rsqrt f => .of_calm (calm_rsqrt f)
  | .rsqrtApproxF64 f => .of_calm (calm_rsqrtApproxF64 f)
  | .sin f => .of_calm (calm_sin f)
  | .cos f => .of_calm (calm_cos f)
  | .lg2 f => .of_calm (calm_lg2 f)
  | .ex2 f => .of_calm (calm_ex2 f)
  | .ex2Half f => .of_calm (calm_ex2Half f)
  | .tanh f => .of_calm (calm_tanh f)
  | .tanhHalf f => .of_calm (calm_tanhHalf f)
  | .mul f => .of_calm (calm_mul f)
  | .mulPair f => .of_calm (calm_mulPair f)
  | .mulHalf f => .of_calm (calm_mulHalf f)
  | .mulMixed f => .of_calm (calm_mulMixed f)
  | .shfl f => .of_calm (calm_shfl f)
  | .shflOld f => .of_calm (calm_shflOld f)
  | .prmt f => .of_calm (calm_prmt f)
  | .vote f => .of_calm (calm_vote f)
  | .mma f => .of_calm (calm_mma f)
  | .mmaFloat f => .of_calm (calm_mmaFloat f)

/-- A thread waits at every form that records an arrival. -/
theorem waits_of_arrives (f : Form) (h : arrives f = true) : waits f = true := by
  cases f with
  | bar f => rfl
  | barMore f => cases f <;> rfl
  | _ => cases h

/-- **The instruction set of PTX is orderly**, for every module. -/
theorem orderly (m : LModule Form) : Step.Orderly semantics m arrives :=
  Step.orderly_of_parks parks_exec waits_of_arrives calm_accept

/-- **In every state a run of a module of PTX reaches from the start of a launch, a
barrier that is complete has a thread that is parked and can step, and that is the one
named to complete it** (`Step.Sound.ready`). Its step completes the barrier, or reports
the undefined behaviour of the barrier: an aligned barrier that a thread exited without
coming to, or a reduction among arrivals of other kinds (`Step.step_of_completer`). A run
is the steps of a schedule, none of which stops. -/
theorem complete_has_step {m : LModule Form} {l : Launch} {st : Start} {ids : Run.Schedule}
    {s s' : Exec} (hi : Machine.init m l st = some s.machine)
    (hr : Run.exec semantics m ids s = .ok s') {c a : Nat} {ps : List (Nat × Arrival)}
    (hp : Step.participants s'.machine c a = some ps) :
    ∃ t, Step.parked semantics m s'.machine ⟨c, t⟩ = true ∧
      Step.ready semantics m ⟨c, t⟩ s' = true ∧
      (Step.completes? s'.machine ⟨c, t⟩ = some (a, ps) ∨
        Step.passes? s'.machine ⟨c, t⟩ = some (a, some ps)) :=
  (Step.Sound.exec (orderly m) (Step.Sound.init hi) hr).ready hp

end Instructions

end PTX
