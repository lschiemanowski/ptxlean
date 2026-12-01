module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# The laws of a group step, applied

## An exchange in place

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

## Two lanes whose source lane is not there

```
.reg .u32 %a; .reg .u32 %d;
0  shfl.sync.idx.b32 %d, %a, 2, 31, 3
1  ret
```

Lanes 0 and 1 are at instruction 0 and both take lane 2, which the mask does not name.
`Ask.both_ask` says what the step does, from `Shfl.step_group_asked`: if the oracle
begins with `n0` and `n1`, for any two values, then named by either thread the step has
exactly one outcome; in it lane 0 holds `n0` in `%d`, lane 1 holds `n1`, both are at
instruction 1, and the oracle has what came after the two answers. It is the evaluated
example `bothAsk` of `Tests/Instructions/Shfl.lean`, for any answers and any state.

## A source that is a component of a vector register

```
.reg .v2 .b32 %vb; .reg .u32 %d;
0  shfl.sync.bfly.b32 %d, %vb.y, 1, 31, 3
1  ret
```

`Comp.exchange_comp`: lanes 0 and 1 hold `x 0` and `x 1` in `%vb.y`; after the step lane 0
holds `x 1` in `%d` and lane 1 holds `x 0`. The source is described by the component the
frame has (`Step.Operand.comp`); `%vb.x` need not be written.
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

/-! ## Two lanes whose source lane is not there -/

namespace Ask

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [reg u32 "%a", reg u32 "%d",
     ins "shfl" ["sync", "idx", "b32"] [r "%d", r "%a", n 2, n 31, n 3],
     ret]])).toOption).get (by decide +kernel)

def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm

def stmt0 : LStmt IForm := (fn.body.bind (·[0]?)).get (by decide +kernel)
def decls0 : Decls := Decls.of lm fn stmt0.config

theorem hstmt0 : fn.body.bind (·[0]?) = some stmt0 := (Option.some_get _).symm

/-- `%d`. -/
abbrev rD : RegRef := ⟨1, ⟨u32, 1⟩⟩

def form0 : PTX.Instructions.Shfl.Form :=
  match stmt0.form with
  | .shfl f => f
  | _       => ⟨.up, .bucket, none, .bucket, .bucket, .bucket, .bucket⟩

theorem hform0 : stmt0.form = .shfl form0 := by decide +kernel
theorem hguard0 : stmt0.guard = none := by decide +kernel
theorem hmode0 : form0.mode = .idx := by decide +kernel
theorem hp0 : form0.p = none := by decide +kernel
theorem hdst0 : form0.dst = .reg rD none := by decide +kernel
theorem ha0 : form0.a = .reg rA none := by decide +kernel
theorem hb0 : form0.b = .imm (constOf form0.b) := by decide +kernel
theorem hc0 : form0.c = .imm (constOf form0.c) := by decide +kernel
theorem hmask0 : form0.mask = .imm (constOf form0.mask) := by decide +kernel
theorem hbBits : (constOf form0.b).toBits? .b32 = some 2 := by decide +kernel
theorem hcBits : (constOf form0.c).toBits? .b32 = some 31 := by decide +kernel
theorem hmaskBits : (constOf form0.mask).toBits? .u32 = some 3 := by decide +kernel
theorem hdeclA : decls0.hasReg rA = true := by decide +kernel
theorem hdeclD : decls0.hasReg rD = true := by decide +kernel

/-- The two threads. -/
def pair : List ThreadId := [⟨0, 0⟩, ⟨0, 1⟩]

theorem mem_pair {j : ThreadId} : j ∈ pair ↔ ∃ i, i < 2 ∧ j = ⟨0, i⟩ := by
  unfold pair
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by decide, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨1, by decide, rfl⟩
      · exact absurd h List.not_mem_nil
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp

/-- With both threads running, the mask 3 names them, seen from either. -/
theorem named_pair {s : Exec} (hrun : ∀ i < 2, s.machine.running ⟨0, i⟩ = true) {i0 : Nat}
    (h0 : i0 < 2) : Step.named s.machine ⟨0, i0⟩ 3 = pair := by
  unfold Step.named pair
  have hf : (List.range warpSize).filter (Nat.testBit 3 ·) = [0, 1] := by decide
  have hw : Launch.warp i0 * warpSize = 0 := by
    show i0 / warpSize * warpSize = 0
    simp only [warpSize]
    omega
  rw [hf]
  simp only [List.filterMap_cons, List.filterMap_nil, hw, Nat.zero_add,
    hrun 0 (by decide), hrun 1 (by decide), ↓reduceIte]

/-- **Both ask.** In any state in which threads 0 and 1 are in the kernel at instruction
0 with `%a` written, and the oracle begins with `n0` and `n1`: the step of the group,
named by either thread, has exactly one outcome `s'`. In it lane 0 is at instruction 1
with `n0` in `%d`, lane 1 with `n1`, and the oracle has `o'` left. -/
theorem both_ask (s : Exec) (x : Nat → BitVec rA.type.width) (fr : Nat → Frame)
    (n0 n1 : BitVec rD.type.width) (o' : List Nat)
    (hin : ∀ i < 2, Step.InCall s ⟨0, i⟩ (fr i) [])
    (hfunc : ∀ i < 2, (fr i).func = 0) (hpc : ∀ i < 2, (fr i).pc = 0)
    (hphase : ∀ i < 2, (fr i).phase = 0) (hreg : ∀ i < 2, (fr i).readReg rA = some (x i))
    (ho : s.oracle = n0.toNat :: n1.toNat :: o') {i0 : Nat} (h0 : i0 < 2) :
    ∃ s', (∀ out, Step.Takes semantics lm ⟨0, i0⟩ s out ↔ out = .ok s') ∧
      (∃ fr', Step.InCall s' ⟨0, 0⟩ fr' [] ∧ fr'.pc = 1 ∧ fr'.readReg rD = some n0) ∧
      (∃ fr', Step.InCall s' ⟨0, 1⟩ fr' [] ∧ fr'.pc = 1 ∧ fr'.readReg rD = some n1) ∧
      s'.oracle = o' := by
  have hids : Step.named s.machine ⟨0, i0⟩ (3 : BitVec DataType.u32.width).toNat = pair :=
    named_pair (fun i hi => (hin i hi).running) h0
  have hmember : ∀ j ∈ pair, PTX.Instructions.Shfl.Member lm s .idx 3 j (fr j.thread)
      stmt0 decls0 form0 rD (DataType.b32.narrow (x j.thread)) 2 31 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_pair.mp hj
    have hat : Step.At lm ⟨0, i⟩ s stmt0 decls0 := by
      refine (hin i hi).at (hphase i hi) ?_ ?_
      · rw [hfunc i hi]; exact hfn
      · rw [hpc i hi]; exact hstmt0
    exact
      { at_ := hat, form := hform0, guard := by rw [hguard0]; exact .none, mode := hmode0,
        noPred := hp0, dst := hdst0, len := rfl, fits := by decide, declared := hdeclD,
        mask := by rw [hmask0]; exact .imm hmaskBits,
        a := by rw [ha0]; exact .reg rfl (by decide) hdeclA (hreg i hi),
        b := by rw [hb0]; exact .imm hbBits,
        c := by rw [hc0]; exact .imm hcBits }
  -- the answers, by thread
  let ans : ThreadId → BitVec DataType.b32.width := fun j =>
    if j.thread = 0 then DataType.b32.narrow n0 else DataType.b32.narrow n1
  have hnar : ∀ n : BitVec rD.type.width, (DataType.b32.narrow n).toNat = n.toNat :=
    fun n => DataType.toNat_narrow_of_width_eq .b32 n rfl
  obtain ⟨s', htakes, hframes, hkept⟩ :=
    PTX.Instructions.Shfl.step_group_asked (m := lm) (s := s) (id := ⟨0, i0⟩) (mode := .idx)
      (mk := 3) hids (mem_pair.mpr ⟨i0, h0, rfl⟩)
      (fun j => fr j.thread) (fun _ => []) (fun _ => stmt0) (fun _ => decls0) (fun _ => form0)
      (fun _ => rD) (fun j => DataType.b32.narrow (x j.thread)) (fun _ => 2) (fun _ => 31)
      (fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_pair.mp hj; exact hin i hi)
      hmember (fun lane => DataType.b32.narrow (x lane))
      (fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_pair.mp hj; show _ = DataType.b32.narrow (x i)
                      rw [lane_eq (show i < 32 by omega)])
      (fun _ => true) ans o'
      (fun _ _ h => absurd h (by simp))
      (fun j hj _ k hk => by
        obtain ⟨i, hi, rfl⟩ := mem_pair.mp hj
        obtain ⟨i', hi', rfl⟩ := mem_pair.mp hk
        have e1 : i = 0 ∨ i = 1 := by omega
        have e2 : i' = 0 ∨ i' = 1 := by omega
        rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> decide)
      (by
        rw [ho]
        show n0.toNat :: n1.toNat :: o' =
          (DataType.b32.narrow n0).toNat :: (DataType.b32.narrow n1).toNat :: o'
        rw [hnar, hnar])
  have hwide : ∀ n : BitVec rD.type.width,
      DataType.b32.widen rD.type.width (DataType.b32.narrow n) = n := fun n =>
    BitVec.eq_of_toNat_eq
      ((DataType.toNat_widen_of_width_eq .b32 (m := rD.type.width) _ rfl).trans (hnar n))
  refine ⟨s', htakes, ⟨_, hframes ⟨0, 0⟩ (mem_pair.mpr ⟨0, by decide, rfl⟩), ?_, ?_⟩,
    ⟨_, hframes ⟨0, 1⟩ (mem_pair.mpr ⟨1, by decide, rfl⟩), ?_, ?_⟩, hkept.oracle⟩
  · simp [hpc 0 (by decide)]
  · rw [Frame.readReg_advance, Frame.readReg_writeReg_same _ _ _ (by decide)]
    exact congrArg some (hwide n0)
  · simp [hpc 1 (by decide)]
  · rw [Frame.readReg_advance, Frame.readReg_writeReg_same _ _ _ (by decide)]
    exact congrArg some (hwide n1)

end Ask

/-! ## A source that is a component of a vector register -/

namespace Comp

open Ask (pair mem_pair named_pair)

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [.decl { decl .reg b32 "%vb" with type := .data ⟨b32, 2⟩ }, reg u32 "%d",
     ins "shfl" ["sync", "bfly", "b32"] [r "%d", sel "%vb" 1, n 1, n 31, n 3],
     ret]])).toOption).get (by decide +kernel)

def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm

def stmt0 : LStmt IForm := (fn.body.bind (·[0]?)).get (by decide +kernel)
def decls0 : Decls := Decls.of lm fn stmt0.config

theorem hstmt0 : fn.body.bind (·[0]?) = some stmt0 := (Option.some_get _).symm

/-- `%vb`, of two components, and `%d`. -/
abbrev rV : RegRef := ⟨0, ⟨b32, 2⟩⟩
abbrev rD : RegRef := ⟨1, ⟨u32, 1⟩⟩

def form0 : PTX.Instructions.Shfl.Form :=
  match stmt0.form with
  | .shfl f => f
  | _       => ⟨.up, .bucket, none, .bucket, .bucket, .bucket, .bucket⟩

theorem hform0 : stmt0.form = .shfl form0 := by decide +kernel
theorem hguard0 : stmt0.guard = none := by decide +kernel
theorem hmode0 : form0.mode = .bfly := by decide +kernel
theorem hp0 : form0.p = none := by decide +kernel
theorem hdst0 : form0.dst = .reg rD none := by decide +kernel
theorem ha0 : form0.a = .reg rV (some 1) := by decide +kernel
theorem hb0 : form0.b = .imm (constOf form0.b) := by decide +kernel
theorem hc0 : form0.c = .imm (constOf form0.c) := by decide +kernel
theorem hmask0 : form0.mask = .imm (constOf form0.mask) := by decide +kernel
theorem hbBits : (constOf form0.b).toBits? .b32 = some 1 := by decide +kernel
theorem hcBits : (constOf form0.c).toBits? .b32 = some 31 := by decide +kernel
theorem hmaskBits : (constOf form0.mask).toBits? .u32 = some 3 := by decide +kernel
theorem hdeclV : decls0.hasReg rV = true := by decide +kernel
theorem hdeclD : decls0.hasReg rD = true := by decide +kernel

/-- **An exchange of a component.** In any state in which threads 0 and 1 are in the
kernel at instruction 0, lane `i` with `x i` in `%vb.y`: the step of the group, named by
either thread, has exactly one outcome `s'`. In it lane 0 is at instruction 1 with `x 1`
in `%d`, lane 1 with `x 0`, and the oracle is as it was. -/
theorem exchange_comp (s : Exec) (x : Nat → BitVec rD.type.width) (fr : Nat → Frame)
    (hin : ∀ i < 2, Step.InCall s ⟨0, i⟩ (fr i) [])
    (hfunc : ∀ i < 2, (fr i).func = 0) (hpc : ∀ i < 2, (fr i).pc = 0)
    (hphase : ∀ i < 2, (fr i).phase = 0)
    (hreg : ∀ i < 2, (fr i).readComp rV 1 = some (x i)) {i0 : Nat} (h0 : i0 < 2) :
    ∃ s', (∀ out, Step.Takes semantics lm ⟨0, i0⟩ s out ↔ out = .ok s') ∧
      (∃ fr', Step.InCall s' ⟨0, 0⟩ fr' [] ∧ fr'.pc = 1 ∧ fr'.readReg rD = some (x 1)) ∧
      (∃ fr', Step.InCall s' ⟨0, 1⟩ fr' [] ∧ fr'.pc = 1 ∧ fr'.readReg rD = some (x 0)) ∧
      s'.oracle = s.oracle := by
  have hids : Step.named s.machine ⟨0, i0⟩ (3 : BitVec DataType.u32.width).toNat = pair :=
    named_pair (fun i hi => (hin i hi).running) h0
  have hmember : ∀ j ∈ pair, PTX.Instructions.Shfl.Member lm s .bfly 3 j (fr j.thread)
      stmt0 decls0 form0 rD (DataType.b32.narrow (x j.thread)) 1 31 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_pair.mp hj
    have hat : Step.At lm ⟨0, i⟩ s stmt0 decls0 := by
      refine (hin i hi).at (hphase i hi) ?_ ?_
      · rw [hfunc i hi]; exact hfn
      · rw [hpc i hi]; exact hstmt0
    exact
      { at_ := hat, form := hform0, guard := by rw [hguard0]; exact .none, mode := hmode0,
        noPred := hp0, dst := hdst0, len := rfl, fits := by decide, declared := hdeclD,
        mask := by rw [hmask0]; exact .imm hmaskBits,
        a := by rw [ha0]; exact .comp (i := 1) (by decide) (by decide) hdeclV (hreg i hi),
        b := by rw [hb0]; exact .imm hbBits,
        c := by rw [hc0]; exact .imm hcBits }
  have hsrcOf : ∀ i < 2, (PTX.Instructions.Shfl.source .bfly (Launch.lane i)
      (1 : BitVec DataType.b32.width).toNat (31 : BitVec DataType.b32.width).toNat).1 = i ^^^ 1 := by
    intro i hi
    show (PTX.Instructions.Shfl.source .bfly (Launch.lane i) 1 31).1 = i ^^^ 1
    rw [lane_eq (show i < 32 by omega), PTX.Instructions.Shfl.source_bfly i 1 (by omega)]
  obtain ⟨s', htakes, hframes, hkept⟩ :=
    PTX.Instructions.Shfl.step_group (m := lm) (s := s) (id := ⟨0, i0⟩) (mode := .bfly)
      (mk := 3) hids (mem_pair.mpr ⟨i0, h0, rfl⟩)
      (fun j => fr j.thread) (fun _ => []) (fun _ => stmt0) (fun _ => decls0) (fun _ => form0)
      (fun _ => rD) (fun j => DataType.b32.narrow (x j.thread)) (fun _ => 1) (fun _ => 31)
      (fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_pair.mp hj; exact hin i hi)
      hmember (fun lane => DataType.b32.narrow (x lane))
      (fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_pair.mp hj; show _ = DataType.b32.narrow (x i)
                      rw [lane_eq (show i < 32 by omega)])
      (fun j hj => by
        obtain ⟨i, hi, rfl⟩ := mem_pair.mp hj
        have hx : i ^^^ 1 < 2 := by
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> decide
        refine ⟨⟨0, i ^^^ 1⟩, mem_pair.mpr ⟨_, hx, rfl⟩, ?_⟩
        show Launch.lane (i ^^^ 1) = _
        rw [lane_eq (show i ^^^ 1 < 32 by omega)]
        exact (hsrcOf i hi).symm)
  have hwide : ∀ n : BitVec rD.type.width,
      DataType.b32.widen rD.type.width (DataType.b32.narrow n) = n := fun n =>
    BitVec.eq_of_toNat_eq
      ((DataType.toNat_widen_of_width_eq .b32 (m := rD.type.width) _ rfl).trans
        (DataType.toNat_narrow_of_width_eq .b32 n rfl))
  have h0' := hframes ⟨0, 0⟩ (mem_pair.mpr ⟨0, by decide, rfl⟩)
  have h1' := hframes ⟨0, 1⟩ (mem_pair.mpr ⟨1, by decide, rfl⟩)
  rw [hsrcOf 0 (by decide)] at h0'
  rw [hsrcOf 1 (by decide)] at h1'
  refine ⟨s', htakes, ⟨_, h0', ?_, ?_⟩, ⟨_, h1', ?_, ?_⟩, hkept.oracle⟩
  · simp [hpc 0 (by decide)]
  · rw [Frame.readReg_advance, Frame.readReg_writeReg_same _ _ _ (by decide)]
    exact congrArg some (hwide (x 1))
  · simp [hpc 1 (by decide)]
  · rw [Frame.readReg_advance, Frame.readReg_writeReg_same _ _ _ (by decide)]
    exact congrArg some (hwide (x 0))

end Comp

end PTX.Tests.Instructions.ShflLaw
