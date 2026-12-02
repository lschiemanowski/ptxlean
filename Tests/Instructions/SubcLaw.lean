module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# The laws of `sub.cc` and `subc`, applied: a difference of 64 bits in two halves

```
.reg .u32 %xl, %xh, %yl, %yh, %lo, %hi;
0  sub.cc.u32 %lo, %xl, %yl
1  subc.u32   %hi, %xh, %yh
2  ret
```

A thread is at instruction 0 with any numbers in `%xl`, `%xh`, `%yl` and `%yh`. `sub64`
says, from `Subc.step_cc` and `Subc.step` (`PTXLean/Instructions/Steps.lean`): two steps
lead to instruction 2, and then `%hi` and `%lo` together are the number `%xh:%xl` less
the number `%yh:%yl`, in 64 bits. The borrow goes from the first instruction to the
second through the state of the thread, as the flag of a subtraction
(`Step.Carry s id .borrow`). The state is not computed.
-/

namespace PTX.Tests.Instructions.SubcLaw

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form
abbrev Subc := PTX.Instructions.Subc.Form

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [reg u32 "%xl", reg u32 "%xh", reg u32 "%yl", reg u32 "%yh", reg u32 "%lo", reg u32 "%hi",
     ins "sub" ["cc", "u32"] [r "%lo", r "%xl", r "%yl"],
     ins "subc" ["u32"] [r "%hi", r "%xh", r "%yh"],
     ret]])).toOption).get (by decide +kernel)

instance : Step.Plain semantics lm := ⟨by decide +kernel⟩

def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm

def st0 : LStmt IForm := (fn.body.bind (·[0]?)).get (by decide +kernel)
def st1 : LStmt IForm := (fn.body.bind (·[1]?)).get (by decide +kernel)

theorem hst0 : fn.body.bind (·[0]?) = some st0 := (Option.some_get _).symm
theorem hst1 : fn.body.bind (·[1]?) = some st1 := (Option.some_get _).symm

abbrev rXl : RegRef := ⟨0, ⟨u32, 1⟩⟩
abbrev rXh : RegRef := ⟨1, ⟨u32, 1⟩⟩
abbrev rYl : RegRef := ⟨2, ⟨u32, 1⟩⟩
abbrev rYh : RegRef := ⟨3, ⟨u32, 1⟩⟩
abbrev rLo : RegRef := ⟨4, ⟨u32, 1⟩⟩
abbrev rHi : RegRef := ⟨5, ⟨u32, 1⟩⟩

/-- `sub.cc.u32 %lo, %xl, %yl` and `subc.u32 %hi, %xh, %yh`. -/
def f0 : Subc := ⟨u32, false, true, .reg rLo none, .reg rXl none, .reg rYl none⟩
def f1 : Subc := ⟨u32, true, false, .reg rHi none, .reg rXh none, .reg rYh none⟩

theorem hform0 : st0.form = .subc f0 := by decide +kernel
theorem hform1 : st1.form = .subc f1 := by decide +kernel
theorem hguard0 : st0.guard = none := by decide +kernel
theorem hguard1 : st1.guard = none := by decide +kernel
theorem hdecl0 : [rXl, rXh, rYl, rYh, rLo, rHi].all (Decls.of lm fn st0.config).hasReg = true := by
  decide +kernel
theorem hdecl1 : [rXl, rXh, rYl, rYh, rLo, rHi].all (Decls.of lm fn st1.config).hasReg = true := by
  decide +kernel

/-- A 32-bit register of the frame reads as what the frame has. -/
theorem reads32 {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame} {d : Decls}
    (h : Step.InCall s id fr rest) (r : RegRef) (hty : r.type = ⟨u32, 1⟩)
    (hr : d.hasReg r = true) {v : BitVec r.type.width} (hv : fr.readReg r = some v) :
    Interp.Reads d id u32 (.reg r none) s (u32.narrow v) :=
  h.reads_reg (by rw [hty]) (by rw [hty]; decide) hr hv

/-- What `subc` computes, as a number: the first source and two times `2^32`, less the
second source and the borrow, in 32 bits. -/
theorem sub_toNat (x y : BitVec 32) (b : Bool) :
    (x - (y + BitVec.ofNat 32 b.toNat)).toNat = (x.toNat + 2 ^ 33 - y.toNat - b.toNat) % 2 ^ 32 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  have := y.isLt
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- **A difference of 64 bits.** From any state in which the thread is in the kernel at
instruction 0, with `xl`, `xh`, `yl` and `yh` in the four source registers, two steps
lead to instruction 2, and there `%lo` and `%hi` hold the low and the high 32 bits of
`(xh:xl) - (yh:yl)`, taken in 64 bits. -/
theorem sub64 (s : Exec) (id : ThreadId) (fr : Frame) (rest : List Frame) (xl xh yl yh : BitVec 32)
    (h : Step.InCall s id fr rest) (hfunc : fr.func = 0) (hpc : fr.pc = 0)
    (hphase : fr.phase = 0)
    (hxl : fr.readReg rXl = some xl) (hxh : fr.readReg rXh = some xh)
    (hyl : fr.readReg rYl = some yl) (hyh : fr.readReg rYh = some yh) :
    ∃ s' fr', Run.Reaches semantics lm id 2 s s' ∧ Step.InCall s' id fr' rest ∧ fr'.pc = 2 ∧
      ∃ lo hi : BitVec 32, fr'.readReg rLo = some lo ∧ fr'.readReg rHi = some hi ∧
        lo.toNat + 2 ^ 32 * hi.toNat =
          (xl.toNat + 2 ^ 32 * xh.toNat + 2 ^ 64 - (yl.toNat + 2 ^ 32 * yh.toNat)) % 2 ^ 64 := by
  have d0 : ∀ r ∈ [rXl, rXh, rYl, rYh, rLo, rHi], (Decls.of lm fn st0.config).hasReg r = true :=
    List.all_eq_true.mp hdecl0
  have d1 : ∀ r ∈ [rXl, rXh, rYl, rYh, rLo, rHi], (Decls.of lm fn st1.config).hasReg r = true :=
    List.all_eq_true.mp hdecl1
  -- 0: `sub.cc.u32 %lo, %xl, %yl`
  have hat0 : Step.At lm id s st0 (Decls.of lm fn st0.config) := by
    refine h.at hphase ?_ ?_
    · rw [hfunc]; exact hfn
    · rw [hpc]; exact hst0
  obtain ⟨s1, hb1, h1, hc1, _⟩ := PTX.Instructions.Subc.step_cc f0 (r := rLo)
    (x := u32.narrow xl) (y := u32.narrow yl) (bin := false) h hat0
    (Step.guardHolds_of_none hguard0 s) hform0 rfl rfl
    (reads32 h rXl rfl (d0 _ (by simp)) hxl) (reads32 h rYl rfl (d0 _ (by simp)) hyl)
    (by unfold PTX.Instructions.Subc.BorrowIn; rfl)
    (h.writes_reg (r := rLo) rfl (by decide) (d0 _ (by simp)))
  -- 1: `subc.u32 %hi, %xh, %yh`
  have hat1 : Step.At lm id s1 st1 (Decls.of lm fn st1.config) := by
    refine h1.at rfl ?_ ?_
    · rw [show ((fr.writeReg rLo _).advance).func = 0 by simp [hfunc]]; exact hfn
    · rw [show ((fr.writeReg rLo _).advance).pc = 1 by simp [hpc]]; exact hst1
  have hxh1 : ((fr.writeReg rLo
      (u32.widen _ (PTX.Instructions.Subc.value f0 (u32.narrow xl) (u32.narrow yl) false))).advance).readReg
        rXh = some xh := by
    rw [Frame.readReg_advance, Frame.readReg_writeReg_of_ne _ _ _ _ (by decide)]; exact hxh
  have hyh1 : ((fr.writeReg rLo
      (u32.widen _ (PTX.Instructions.Subc.value f0 (u32.narrow xl) (u32.narrow yl) false))).advance).readReg
        rYh = some yh := by
    rw [Frame.readReg_advance, Frame.readReg_writeReg_of_ne _ _ _ _ (by decide)]; exact hyh
  obtain ⟨s2, hb2, h2, _⟩ := PTX.Instructions.Subc.step f1 (r := rHi)
    (x := u32.narrow xh) (y := u32.narrow yh)
    (bin := PTX.Instructions.Subc.borrow f0 (u32.narrow xl) (u32.narrow yl) false) h1 hat1
    (Step.guardHolds_of_none hguard1 s1) hform1 rfl rfl
    (reads32 h1 rXh rfl (d1 _ (by simp)) hxh1) (reads32 h1 rYh rfl (d1 _ (by simp)) hyh1)
    ((if_pos (show f1.borrowIn = true from rfl)).mpr hc1)
    (h1.writes_reg (r := rHi) rfl (by decide) (d1 _ (by simp)))
  refine ⟨s2, _, (Run.Reaches.step h.running hb1).trans (Run.Reaches.step h1.running hb2), h2,
    by simp [hpc],
    u32.widen rLo.type.width
      (PTX.Instructions.Subc.value f0 (u32.narrow xl) (u32.narrow yl) false),
    u32.widen rHi.type.width (PTX.Instructions.Subc.value f1 (u32.narrow xh) (u32.narrow yh)
      (PTX.Instructions.Subc.borrow f0 (u32.narrow xl) (u32.narrow yl) false)), ?_, ?_, ?_⟩
  · rw [Frame.readReg_advance, Frame.readReg_writeReg_of_ne _ _ _ _ (by decide),
      Frame.readReg_advance, Frame.readReg_writeReg_same _ _ _ (by decide)]
    rfl
  · rw [Frame.readReg_advance, Frame.readReg_writeReg_same _ _ _ (by decide)]
    rfl
  · -- the arithmetic
    have nx : ∀ v : BitVec 32, @BitVec.toNat 32 (u32.narrow v) = v.toNat :=
      fun v => DataType.toNat_narrow_of_width_eq u32 v rfl
    have e0 : (u32.widen rLo.type.width
        (PTX.Instructions.Subc.value f0 (u32.narrow xl) (u32.narrow yl) false)).toNat =
        (xl.toNat + 2 ^ 33 - yl.toNat - false.toNat) % 2 ^ 32 :=
      (DataType.toNat_widen_of_width_eq u32 (m := rLo.type.width) _ rfl).trans
        ((sub_toNat (u32.narrow xl) (u32.narrow yl) false).trans (by rw [nx, nx]))
    have e1 : (u32.widen rHi.type.width (PTX.Instructions.Subc.value f1 (u32.narrow xh) (u32.narrow yh)
        (PTX.Instructions.Subc.borrow f0 (u32.narrow xl) (u32.narrow yl) false))).toNat =
        (xh.toNat + 2 ^ 33 - yh.toNat - (decide (xl.toNat < yl.toNat + false.toNat)).toNat) % 2 ^ 32 :=
      (DataType.toNat_widen_of_width_eq u32 (m := rHi.type.width) _ rfl).trans
        ((sub_toNat (u32.narrow xh) (u32.narrow yh) _).trans (by
          show (_ + 2 ^ 33 - _ - (decide (@BitVec.toNat 32 (u32.narrow xl) <
            @BitVec.toNat 32 (u32.narrow yl) + false.toNat)).toNat) % 2 ^ 32 = _
          rw [nx, nx, nx, nx]))
    have both : ∀ {a a' b b' : Nat}, a = a' → b = b' → a + 2 ^ 32 * b = a' + 2 ^ 32 * b' :=
      fun h1 h2 => by rw [h1, h2]
    refine (both e0 e1).trans ?_
    have b1 := xl.isLt; have b2 := xh.isLt; have b3 := yl.isLt; have b4 := yh.isLt
    by_cases hc : xl.toNat < yl.toNat + false.toNat
    · rw [decide_eq_true hc]
      simp only [Bool.toNat_false, Bool.toNat_true] at hc ⊢
      omega
    · rw [decide_eq_false hc]
      simp only [Bool.toNat_false] at hc ⊢
      omega

end PTX.Tests.Instructions.SubcLaw
