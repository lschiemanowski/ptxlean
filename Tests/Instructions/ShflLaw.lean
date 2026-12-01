module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# The law of a group step, applied: an exchange in place

```
.reg .u32 %a;
0  shfl.sync.bfly.b32 %a, %a, 1, 31, 0xffffffff
1  ret
```

Thirty-two threads of one warp are at instruction 0, and the register `%a` of lane `i`
holds `x i`, for any values `x`. The destination is the source, so the step is right only
if every `a` is read before any is written.

`exchange` says what the step of the group does, from `Shfl.step_group`
(`PTXLean/Instructions/Steps.lean`): named by any of the 32 threads it has exactly one
outcome; in it every lane `i` holds `x (i ^^^ 1)`, the value its neighbour had, and is at
instruction 1; and the oracle is as it was. The state is not computed: it is any state in
which the 32 threads are in that call.
-/

namespace PTX.Tests.Instructions.ShflLaw

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [reg u32 "%a", ins "shfl" ["sync", "bfly", "b32"] [r "%a", r "%a", n 1, n 31, n 0xffffffff],
     ret]])).toOption).get (by decide +kernel)

def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm

/-- The instruction at position 0, and what is declared there. -/
def stmt0 : LStmt IForm := (fn.body.bind (·[0]?)).get (by decide +kernel)
def decls0 : Decls := Decls.of lm fn stmt0.config

theorem hstmt0 : fn.body.bind (·[0]?) = some stmt0 := (Option.some_get _).symm

/-- `%a`. -/
abbrev rA : RegRef := ⟨0, ⟨u32, 1⟩⟩

/-- The form of the instruction, and its constants. -/
def form0 : PTX.Instructions.Shfl.Form :=
  match stmt0.form with
  | .shfl f => f
  | _       => ⟨.up, .bucket, none, .bucket, .bucket, .bucket, .bucket⟩

def constOf : LAtom → Const
  | .imm c => c
  | _      => .u64 0

theorem hform0 : stmt0.form = .shfl form0 := by decide +kernel
theorem hguard0 : stmt0.guard = none := by decide +kernel
theorem hmode0 : form0.mode = .bfly := by decide +kernel
theorem hp0 : form0.p = none := by decide +kernel
theorem hdst0 : form0.dst = .reg rA none := by decide +kernel
theorem ha0 : form0.a = .reg rA none := by decide +kernel
theorem hb0 : form0.b = .imm (constOf form0.b) := by decide +kernel
theorem hc0 : form0.c = .imm (constOf form0.c) := by decide +kernel
theorem hmask0 : form0.mask = .imm (constOf form0.mask) := by decide +kernel
theorem hbBits : (constOf form0.b).toBits? .b32 = some 1 := by decide +kernel
theorem hcBits : (constOf form0.c).toBits? .b32 = some 31 := by decide +kernel
theorem hmaskBits : (constOf form0.mask).toBits? .u32 = some 0xffffffff := by decide +kernel
theorem hdecl0 : decls0.hasReg rA = true := by decide +kernel

/-- The threads of the warp. -/
def warp : List ThreadId := (List.range 32).map fun i => ⟨0, i⟩

theorem mem_warp {j : ThreadId} : j ∈ warp ↔ ∃ i, i < 32 ∧ j = ⟨0, i⟩ := by
  unfold warp
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.mpr hi, rfl⟩

theorem filterMap_eq_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a List.mem_cons_self, List.map_cons,
      filterMap_eq_map f g l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- With all 32 threads running, the full mask names them all, seen from any of them. -/
theorem named_warp {s : Exec} (hrun : ∀ i < 32, s.machine.running ⟨0, i⟩ = true) {i0 : Nat}
    (h0 : i0 < 32) : Step.named s.machine ⟨0, i0⟩ 0xffffffff = warp := by
  unfold Step.named warp
  have hf : (List.range warpSize).filter (Nat.testBit 0xffffffff ·) = List.range 32 := by decide
  rw [hf]
  apply filterMap_eq_map
  intro i hi
  have hi' := List.mem_range.mp hi
  have hw : Launch.warp i0 * warpSize + i = i := by
    show i0 / warpSize * warpSize + i = i
    simp only [warpSize]
    omega
  simp only [hw, hrun i hi', ↓reduceIte]

theorem lane_eq {i : Nat} (h : i < 32) : Launch.lane i = i := Nat.mod_eq_of_lt h

/-- **The exchange.** In any state in which the 32 threads of the warp are in the kernel
at instruction 0, lane `i` with `x i` in `%a`: the step of the group, named by any thread
`i0` of them, has exactly one outcome `s'`. In it every lane `i` is at instruction 1 with
`x (i ^^^ 1)` in `%a`, and the oracle is as it was. -/
theorem exchange (s : Exec) (x : Nat → BitVec rA.type.width) (fr : Nat → Frame)
    (hin : ∀ i < 32, Step.InCall s ⟨0, i⟩ (fr i) [])
    (hfunc : ∀ i < 32, (fr i).func = 0) (hpc : ∀ i < 32, (fr i).pc = 0)
    (hphase : ∀ i < 32, (fr i).phase = 0) (hreg : ∀ i < 32, (fr i).readReg rA = some (x i))
    {i0 : Nat} (h0 : i0 < 32) :
    ∃ s', (∀ out, Step.Takes semantics lm ⟨0, i0⟩ s out ↔ out = .ok s') ∧
      (∀ i < 32, ∃ fr', Step.InCall s' ⟨0, i⟩ fr' [] ∧ fr'.pc = 1 ∧
        fr'.readReg rA = some (x (i ^^^ 1))) ∧
      s'.oracle = s.oracle := by
  have hids : Step.named s.machine ⟨0, i0⟩ (0xffffffff : BitVec DataType.u32.width).toNat = warp :=
    named_warp (fun i hi => (hin i hi).running) h0
  have hmember : ∀ j ∈ warp, PTX.Instructions.Shfl.Member lm s .bfly 0xffffffff j (fr j.thread)
      stmt0 decls0 form0 rA (DataType.b32.narrow (x j.thread)) 1 31 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_warp.mp hj
    have hat : Step.At lm ⟨0, i⟩ s stmt0 decls0 := by
      refine (hin i hi).at (hphase i hi) ?_ ?_
      · rw [hfunc i hi]; exact hfn
      · rw [hpc i hi]; exact hstmt0
    exact
      { at_ := hat, form := hform0, guard := by rw [hguard0]; exact .none, mode := hmode0,
        noPred := hp0, dst := hdst0, len := rfl, fits := by decide, declared := hdecl0,
        mask := by rw [hmask0]; exact .imm hmaskBits,
        a := by rw [ha0]; exact .reg rfl (by decide) hdecl0 (hreg i hi),
        b := by rw [hb0]; exact .imm hbBits,
        c := by rw [hc0]; exact .imm hcBits }
  obtain ⟨s', htakes, hframes, hkept⟩ :=
    PTX.Instructions.Shfl.step_group (m := lm) (s := s) (id := ⟨0, i0⟩) (mode := .bfly)
      (mk := 0xffffffff) hids (mem_warp.mpr ⟨i0, h0, rfl⟩)
      (fun j => fr j.thread) (fun _ => []) (fun _ => stmt0) (fun _ => decls0) (fun _ => form0)
      (fun _ => rA) (fun j => DataType.b32.narrow (x j.thread)) (fun _ => 1) (fun _ => 31)
      (fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_warp.mp hj; exact hin i hi)
      hmember (fun lane => DataType.b32.narrow (x lane))
      (fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_warp.mp hj; show _ = DataType.b32.narrow (x i)
                      rw [lane_eq hi])
      (fun j hj => by
        obtain ⟨i, hi, rfl⟩ := mem_warp.mp hj
        have hx : i ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) hi (by decide)
        refine ⟨⟨0, i ^^^ 1⟩, mem_warp.mpr ⟨_, hx, rfl⟩, ?_⟩
        show Launch.lane (i ^^^ 1) = (PTX.Instructions.Shfl.source .bfly (Launch.lane i) 1 31).1
        rw [lane_eq hx, lane_eq hi, PTX.Instructions.Shfl.source_bfly i 1 hi])
  refine ⟨s', htakes, fun i hi => ?_, hkept.oracle⟩
  have hfr := hframes ⟨0, i⟩ (mem_warp.mpr ⟨i, hi, rfl⟩)
  refine ⟨_, hfr, ?_, ?_⟩
  · simp [hpc i hi]
  · have hsrc : (PTX.Instructions.Shfl.source .bfly (Launch.lane i) (1 : BitVec DataType.b32.width).toNat
        (31 : BitVec DataType.b32.width).toNat).1 = i ^^^ 1 := by
      show (PTX.Instructions.Shfl.source .bfly (Launch.lane i) 1 31).1 = i ^^^ 1
      rw [lane_eq hi, PTX.Instructions.Shfl.source_bfly i 1 hi]
    rw [Frame.readReg_advance, Frame.readReg_writeReg_same _ _ _ (by decide)]
    congr 1
    show DataType.b32.widen rA.type.width (DataType.b32.narrow (x (PTX.Instructions.Shfl.source .bfly
      (Launch.lane i) (1 : BitVec DataType.b32.width).toNat
      (31 : BitVec DataType.b32.width).toNat).1)) = x (i ^^^ 1)
    rw [hsrc]
    apply BitVec.eq_of_toNat_eq
    exact (DataType.toNat_widen_of_width_eq .b32 (m := rA.type.width) _ rfl).trans
      (DataType.toNat_narrow_of_width_eq .b32 _ rfl)

end PTX.Tests.Instructions.ShflLaw
