module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# The law of a step of a warp, applied: `D = A B + C` in place

```
.reg .u32 %a0, %a1, %b, %c0, %c1, %c2, %c3;
0  mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%c0, %c1, %c2, %c3}, {%a0, %a1}, {%b},
                                                    {%c0, %c1, %c2, %c3}
1  ret
```

The 32 threads of a warp are at instruction 0. Their registers hold the fragments of a
16x16 matrix `A` and of 16x8 matrices `B` and `C` of integers, laid out as the spec says
(9.7.16.5.9), for any such matrices. The accumulators are the destinations, so the step
is right only if every register is read before any is written.

`matmul_in_place` says what the step does, from `Mma.step_group`
(`PTXLean/Instructions/Steps.lean`): named by any of the 32 threads it has exactly one
outcome; in it the registers `%c0` to `%c3` of every lane hold the fragment of
`A B + C`, each element wrapped to 32 bits, and every lane is at instruction 1; and the
oracle is as it was. The state is not computed: it is any state in which the 32 threads
are in that call.
-/

namespace PTX.Tests.Instructions.MmaLaw

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form
abbrev Mma := PTX.Instructions.Mma.Form

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [reg u32 "%a0", reg u32 "%a1", reg u32 "%b", reg u32 "%c0", reg u32 "%c1", reg u32 "%c2",
     reg u32 "%c3",
     ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"]
       [.braces [.ident "%c0", .ident "%c1", .ident "%c2", .ident "%c3"],
        .braces [.ident "%a0", .ident "%a1"], .braces [.ident "%b"],
        .braces [.ident "%c0", .ident "%c1", .ident "%c2", .ident "%c3"]],
     ret]])).toOption).get (by decide +kernel)

def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm

/-- The instruction at position 0, and what is declared there. -/
def stmt0 : LStmt IForm := (fn.body.bind (·[0]?)).get (by decide +kernel)
def decls0 : Decls := Decls.of lm fn stmt0.config

theorem hstmt0 : fn.body.bind (·[0]?) = some stmt0 := (Option.some_get _).symm

/-- `%a0`, `%a1`, `%b`, and `%c0` to `%c3`. -/
abbrev rA0 : RegRef := ⟨0, ⟨u32, 1⟩⟩
abbrev rA1 : RegRef := ⟨1, ⟨u32, 1⟩⟩
abbrev rB : RegRef := ⟨2, ⟨u32, 1⟩⟩
abbrev rC (k : Nat) : RegRef := ⟨3 + k, ⟨u32, 1⟩⟩

/-- The form of the instruction. -/
def form0 : Mma :=
  match stmt0.form with
  | .mma f => f
  | _      => ⟨false, false, false, [], [], .bucket, []⟩

theorem hform0 : stmt0.form = .mma form0 := by decide +kernel
theorem hguard0 : stmt0.guard = none := by decide +kernel
theorem hsat0 : form0.sat = false := by decide +kernel
theorem hsignedA : form0.aSigned = true := by decide +kernel
theorem hsignedB : form0.bSigned = true := by decide +kernel
theorem hdst0 : form0.d = [rC 0, rC 1, rC 2, rC 3].map (.reg · none) := by decide +kernel
theorem hsrcs0 : form0.a ++ [form0.b] ++ form0.c =
    [.reg rA0 none, .reg rA1 none, .reg rB none, .reg (rC 0) none, .reg (rC 1) none,
     .reg (rC 2) none, .reg (rC 3) none] := by decide +kernel
theorem hdecl0 : [rA0, rA1, rB, rC 0, rC 1, rC 2, rC 3].all decls0.hasReg = true := by
  decide +kernel

theorem hdecl {r : RegRef} (h : r ∈ [rA0, rA1, rB, rC 0, rC 1, rC 2, rC 3]) :
    decls0.hasReg r = true := List.all_eq_true.mp hdecl0 r h

theorem lane_eq {i : Nat} (h : i < 32) : Launch.lane i = i := Nat.mod_eq_of_lt h

/-- The threads of the warp of any of its threads. -/
theorem mem_warp {i0 : Nat} (h0 : i0 < 32) {j : ThreadId} :
    j ∈ Step.warpOf ⟨0, i0⟩ ↔ ∃ i, i < 32 ∧ j = ⟨0, i⟩ := by
  have hw : Launch.warp i0 * warpSize = 0 := by
    show i0 / warpSize * warpSize = 0
    simp only [warpSize]
    omega
  unfold Step.warpOf
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by simpa [warpSize] using List.mem_range.mp hi, ?_⟩
    show (⟨0, Launch.warp i0 * warpSize + i⟩ : ThreadId) = ⟨0, i⟩
    rw [hw, Nat.zero_add]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, List.mem_range.mpr (by simpa [warpSize] using hi), ?_⟩
    show (⟨0, Launch.warp i0 * warpSize + i⟩ : ThreadId) = ⟨0, i⟩
    rw [hw, Nat.zero_add]

/-- Element `[r][j]` of `A B + C`, as the `.s32` accumulator holds it. -/
def prod (A B C : Nat → Nat → Int) (r j : Nat) : BitVec 32 :=
  BitVec.ofInt 32 ((List.range 16).foldl (fun acc k => acc + A r k * B k j) 0 + C r j)

/-- **`D = A B + C`, in place.** In any state in which the 32 threads of the warp are in
the kernel at instruction 0, having passed it equally often, and the registers of lane `l` hold its fragments of `A`, `B`
and `C` (9.7.16.5.9; `%a0` four elements of row `l / 4` of `A`, `%a1` four of row
`l / 4 + 8`, `%b` four of column `l / 4` of `B`, `%c0` to `%c3` four of `C`): the step of
the warp, named by any thread `i0`, has exactly one outcome `s'`. In it every lane is at
instruction 1 with its fragment of `A B + C` in `%c0` to `%c3`, and the oracle is as it
was. -/
theorem matmul_in_place (s : Exec) (fr : Nat → Frame) (a0 a1 b : Nat → BitVec 32)
    (c : Nat → Nat → BitVec 32) (A B C : Nat → Nat → Int)
    (hin : ∀ l < 32, Step.InCall s ⟨0, l⟩ (fr l) [])
    (hfunc : ∀ l < 32, (fr l).func = 0) (hpc : ∀ l < 32, (fr l).pc = 0)
    (hphase : ∀ l < 32, (fr l).phase = 0)
    (hpass : ∀ l < 32, Step.passes s.machine ⟨0, l⟩ (0, 0) = Step.passes s.machine ⟨0, 0⟩ (0, 0))
    (ha0 : ∀ l < 32, (fr l).readReg rA0 = some (a0 l))
    (ha1 : ∀ l < 32, (fr l).readReg rA1 = some (a1 l))
    (hb : ∀ l < 32, (fr l).readReg rB = some (b l))
    (hc : ∀ l < 32, ∀ k < 4, (fr l).readReg (rC k) = some (c k l))
    (hA0 : ∀ l < 32, ∀ i < 4, PTX.Instructions.Mma.byte true (a0 l).toNat i =
      A (l / 4) (4 * (l % 4) + i))
    (hA1 : ∀ l < 32, ∀ i < 4, PTX.Instructions.Mma.byte true (a1 l).toNat i =
      A (l / 4 + 8) (4 * (l % 4) + i))
    (hB : ∀ l < 32, ∀ i < 4, PTX.Instructions.Mma.byte true (b l).toNat i =
      B (4 * (l % 4) + i) (l / 4))
    (hC : ∀ l < 32, ∀ k < 4, (c k l).toInt =
      C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k))
    {i0 : Nat} (h0 : i0 < 32) :
    ∃ s', (∀ out, Step.Takes semantics lm ⟨0, i0⟩ s out ↔ out = .ok s') ∧
      (∀ l < 32, ∃ fr', Step.InCall s' ⟨0, l⟩ fr' [] ∧ fr'.pc = 1 ∧
        ∀ k < 4, fr'.readReg (rC k) = some (prod A B C (PTX.Instructions.Mma.rowOf l k)
          (PTX.Instructions.Mma.colOf l k))) ∧
      s'.oracle = s.oracle := by
  -- what lane `l` brings, as numbers
  let x : Nat → List Nat := fun l =>
    [(a0 l).toNat, (a1 l).toNat, (b l).toNat, (c 0 l).toNat, (c 1 l).toNat, (c 2 l).toNat,
     (c 3 l).toNat]
  let xs : Nat → List (BitVec DataType.b32.width) := fun l =>
    [DataType.b32.narrow (a0 l), DataType.b32.narrow (a1 l), DataType.b32.narrow (b l),
     DataType.b32.narrow (c 0 l), DataType.b32.narrow (c 1 l), DataType.b32.narrow (c 2 l),
     DataType.b32.narrow (c 3 l)]
  have hnar : ∀ v : BitVec 32, (DataType.b32.narrow v).toNat = v.toNat :=
    fun v => DataType.toNat_narrow_of_width_eq .b32 v rfl
  have cons : ∀ {u v : Nat} {us vs : List Nat}, u = v → us = vs → u :: us = v :: vs :=
    fun h1 h2 => by rw [h1, h2]
  have hdata : ∀ l, PTX.Instructions.Mma.data (xs l) = x l := fun l =>
    cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _)
      (cons (hnar _) (cons (hnar _) rfl))))))
  -- the lanes hold the fragments of `A` and `B`
  have hH : PTX.Instructions.Mma.Holds form0 x A B := by
    refine ⟨fun l hl i hi => ?_, fun l hl i hi => ?_⟩
    · rw [hsignedA]
      by_cases hi4 : i < 4
      · have e1 : i / 4 = 0 := by omega
        have e2 : i % 4 = i := by omega
        rw [e1, e2, if_neg (by omega), Nat.add_zero]
        exact hA0 l hl i hi4
      · have e1 : i / 4 = 1 := by omega
        rw [e1, if_pos (by omega)]
        exact hA1 l hl (i % 4) (by omega)
    · rw [hsignedB]
      exact hB l hl i hi
  -- so the elements are those of `A B + C`
  have hel : ∀ l < 32, ∀ k < 4,
      PTX.Instructions.Mma.element form0 l (x l) (PTX.Instructions.Mma.tableOf x) k =
        prod A B C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k) := by
    intro l hl k hk
    have hown : (BitVec.ofNat 32 ((x l).getD (3 + k) 0)).toInt =
        C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k) := by
      rw [← hC l hl k hk]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl <;>
        · show (BitVec.ofNat 32 (c _ l).toNat).toInt = _
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [PTX.Instructions.Mma.element_of_holds hH hl hk, hown]
    unfold PTX.Instructions.Mma.accumulated prod
    rw [hsat0]
    rfl
  have hmember : ∀ j ∈ Step.warpOf ⟨0, i0⟩, PTX.Instructions.Mma.Member lm s j (fr j.thread)
      stmt0 decls0 form0 [rC 0, rC 1, rC 2, rC 3] (xs j.thread) := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj
    have hat : Step.At lm ⟨0, l⟩ s stmt0 decls0 := by
      refine (hin l hl).at (hphase l hl) ?_ ?_
      · rw [hfunc l hl]; exact hfn
      · rw [hpc l hl]; exact hstmt0
    exact
      { at_ := hat, form := hform0, guard := by rw [hguard0]; exact .none, dst := hdst0,
        apart := by decide,
        dstOk := fun r hr => ⟨by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> rfl, by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> decide, hdecl (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with rfl | rfl | rfl | rfl <;> simp)⟩,
        srcs := by
          rw [hsrcs0]
          exact .cons (.reg rfl (by decide) (hdecl (by simp)) (ha0 l hl))
            (.cons (.reg rfl (by decide) (hdecl (by simp)) (ha1 l hl))
            (.cons (.reg rfl (by decide) (hdecl (by simp)) (hb l hl))
            (.cons (.reg rfl (by decide) (hdecl (by simp)) (hc l hl 0 (by decide)))
            (.cons (.reg rfl (by decide) (hdecl (by simp)) (hc l hl 1 (by decide)))
            (.cons (.reg rfl (by decide) (hdecl (by simp)) (hc l hl 2 (by decide)))
            (.cons (.reg rfl (by decide) (hdecl (by simp)) (hc l hl 3 (by decide)))
              .nil)))))) }
  obtain ⟨s', htakes, hframes, hkept⟩ :=
    PTX.Instructions.Mma.step_group (m := lm) (s := s) (id := ⟨0, i0⟩)
      (fun j => fr j.thread) (fun _ => []) (fun j => xs j.thread)
      (fun j hj => by obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj; exact hin l hl)
      hmember
      (fun j hj => by
        obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj
        exact ⟨(hfunc l hl).trans (hfunc i0 h0).symm, (hpc l hl).trans (hpc i0 h0).symm⟩)
      (fun j hj => by
        obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj
        show Step.passes s.machine ⟨0, l⟩ ((fr i0).func, (fr i0).pc) =
          Step.passes s.machine ⟨0, i0⟩ ((fr i0).func, (fr i0).pc)
        rw [hfunc i0 h0, hpc i0 h0]
        exact (hpass l hl).trans (hpass i0 h0).symm)
      x
      (fun j hj => by
        obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj
        show x (Launch.lane l) = PTX.Instructions.Mma.data (xs l)
        rw [lane_eq hl]
        exact (hdata l).symm)
  refine ⟨s', htakes, fun l hl => ?_, hkept.oracle⟩
  have hfr := hframes ⟨0, l⟩ ((mem_warp h0).mpr ⟨l, hl, rfl⟩)
  refine ⟨_, hfr, by simp [hpc l hl], fun k hk => ?_⟩
  have hwide : ∀ v : BitVec 32, DataType.b32.widen (rC k).type.width v = v := fun v =>
    BitVec.eq_of_toNat_eq (DataType.toNat_widen_of_width_eq .b32 (m := (rC k).type.width) v rfl)
  have hval : ∀ i < 4, PTX.Instructions.Mma.element form0 (Launch.lane l) (x (Launch.lane l))
      (PTX.Instructions.Mma.tableOf x) i =
      prod A B C (PTX.Instructions.Mma.rowOf l i) (PTX.Instructions.Mma.colOf l i) := by
    intro i hi
    rw [lane_eq hl]
    exact hel l hl i hi
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hrd : [rC 0, rC 1, rC 2, rC 3][k]? = some (rC k) := by
    rcases hk' with rfl | rfl | rfl | rfl <;> rfl
  exact (PTX.Instructions.Mma.readReg_result (by decide) _ _ hk hrd
    (show 0 < 32 by decide)).trans
    (congrArg some ((hwide _).trans (hval k hk)))

end PTX.Tests.Instructions.MmaLaw
