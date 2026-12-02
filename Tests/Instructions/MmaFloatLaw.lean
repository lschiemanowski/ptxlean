module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# The law of a step of a warp, applied: `mma.sync` with half-precision elements

```
.reg .b32 %a0, %a1, %a2, %a3, %b0, %b1, %c0, %c1, %c2, %c3, %d0, %d1, %d2, %d3;
0  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%d0, %d1, %d2, %d3},
       {%a0, %a1, %a2, %a3}, {%b0, %b1}, {%c0, %c1, %c2, %c3}
1  ret
```

The 32 threads of a warp are at instruction 0, with any values in their ten source
registers. The launch lists a bound `β` for the form. The spec does not say what the
result is, so the oracle does: it begins with four values for each lane, each one that the
bound allows.

* `float_step`, from `MmaFloat.step_group` (`PTXLean/Instructions/Steps.lean`): named by
  any of the 32 threads the step has exactly one outcome; in it every lane holds its four
  values in `%d0` to `%d3` and is at instruction 1; and the oracle has what came after the
  128 values. The state is not computed.
* `element_within`, from `MmaFloat.allowed_bound`: if the registers hold the fragments of
  matrices `A`, `B` and `C` of numbers, each of those values is a number at most `β` times
  the sum of the magnitudes of its terms from its element of `A B + C`. Over the reals
  this is `MmaFloat.allowed_bound_real` (`PTXLean/Reals/Mma.lean`).

Those two begin from answers that are allowed. What a proof about a kernel needs begins
from the step:

* `float_given`, from `MmaFloat.step_group_inv`: a step of the warp that is taken at all
  was given four allowed values for each lane, whatever the oracle holds;
* `float_step_within`: so, with the fragments of `A`, `B` and `C` in the registers, a
  step that is taken does not fail, and every lane then has in `%d0` to `%d3` numbers
  within the bound of its elements of `A B + C`. Nothing is assumed about the oracle.
-/

namespace PTX.Tests.Instructions.MmaFloatLaw

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions (semantics)
open PTX.Instructions.MmaFloat (allowed terms? contract regular bitsA bitsB total magnitude)

abbrev IForm := PTX.Instructions.Form

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [reg b32 "%a0", reg b32 "%a1", reg b32 "%a2", reg b32 "%a3", reg b32 "%b0", reg b32 "%b1",
     reg b32 "%c0", reg b32 "%c1", reg b32 "%c2", reg b32 "%c3", reg b32 "%d0", reg b32 "%d1",
     reg b32 "%d2", reg b32 "%d3",
     ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"]
       [.braces [.ident "%d0", .ident "%d1", .ident "%d2", .ident "%d3"],
        .braces [.ident "%a0", .ident "%a1", .ident "%a2", .ident "%a3"],
        .braces [.ident "%b0", .ident "%b1"],
        .braces [.ident "%c0", .ident "%c1", .ident "%c2", .ident "%c3"]],
     ret]])).toOption).get (by decide +kernel)

def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm

def stmt0 : LStmt IForm := (fn.body.bind (·[0]?)).get (by decide +kernel)
def decls0 : Decls := Decls.of lm fn stmt0.config

theorem hstmt0 : fn.body.bind (·[0]?) = some stmt0 := (Option.some_get _).symm

/-- The ten source registers, in the order of the operands, and the four destinations. -/
abbrev rS (k : Nat) : RegRef := ⟨k, ⟨b32, 1⟩⟩
abbrev rD (k : Nat) : RegRef := ⟨10 + k, ⟨b32, 1⟩⟩

def form0 : PTX.Instructions.MmaFloat.Form :=
  match stmt0.form with
  | .mmaFloat f => f
  | _           => ⟨[], [], [], []⟩

theorem hform0 : stmt0.form = .mmaFloat form0 := by decide +kernel
theorem hguard0 : stmt0.guard = none := by decide +kernel
theorem hdst0 : form0.d = [rD 0, rD 1, rD 2, rD 3].map (.reg · none) := by decide +kernel
theorem hsrcs0 : form0.a ++ form0.b ++ form0.c =
    [.reg (rS 0) none, .reg (rS 1) none, .reg (rS 2) none, .reg (rS 3) none, .reg (rS 4) none,
     .reg (rS 5) none, .reg (rS 6) none, .reg (rS 7) none, .reg (rS 8) none,
     .reg (rS 9) none] := by decide +kernel
theorem hdecl0 : ((List.range 14).map rS).all decls0.hasReg = true := by decide +kernel

theorem hdeclS {k : Nat} (h : k < 14) : decls0.hasReg (rS k) = true :=
  List.all_eq_true.mp hdecl0 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩)

theorem lane_eq {i : Nat} (h : i < 32) : Launch.lane i = i := Nat.mod_eq_of_lt h

/-- The threads of the warp of any of its threads. -/
theorem warp_eq {i0 : Nat} (h0 : i0 < 32) :
    Step.warpOf ⟨0, i0⟩ = (List.range 32).map fun i => (⟨0, i⟩ : ThreadId) := by
  have hw : Launch.warp i0 * warpSize = 0 := by
    show i0 / warpSize * warpSize = 0
    simp only [warpSize]
    omega
  unfold Step.warpOf
  rw [hw]
  simp only [Nat.zero_add]
  rfl

theorem mem_warp {i0 : Nat} (h0 : i0 < 32) {j : ThreadId} :
    j ∈ Step.warpOf ⟨0, i0⟩ ↔ ∃ i, i < 32 ∧ j = ⟨0, i⟩ := by
  rw [warp_eq h0, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.mpr hi, rfl⟩

/-- What lane `l` brings, as numbers: its ten source registers. -/
def brings (src : Nat → Nat → BitVec 32) (l : Nat) : List Nat :=
  [(src 0 l).toNat, (src 1 l).toNat, (src 2 l).toNat, (src 3 l).toNat, (src 4 l).toNat,
   (src 5 l).toNat, (src 6 l).toNat, (src 7 l).toNat, (src 8 l).toNat, (src 9 l).toNat]

/-- The 32 threads at the instruction are members of its warp, each with its ten
sources as its frame has them. -/
theorem members (s : Exec) (fr : Nat → Frame) (src : Nat → Nat → BitVec 32)
    (hin : ∀ l < 32, Step.InCall s ⟨0, l⟩ (fr l) [])
    (hfunc : ∀ l < 32, (fr l).func = 0) (hpc : ∀ l < 32, (fr l).pc = 0)
    (hphase : ∀ l < 32, (fr l).phase = 0)
    (hsrc : ∀ l < 32, ∀ k < 10, (fr l).readReg (rS k) = some (src k l))
    {i0 : Nat} (h0 : i0 < 32) :
    ∀ j ∈ Step.warpOf ⟨0, i0⟩, PTX.Instructions.MmaFloat.Member lm s j
      (fr j.thread) stmt0 decls0 form0 [rD 0, rD 1, rD 2, rD 3]
      [DataType.b32.narrow (src 0 j.thread), DataType.b32.narrow (src 1 j.thread),
       DataType.b32.narrow (src 2 j.thread), DataType.b32.narrow (src 3 j.thread),
       DataType.b32.narrow (src 4 j.thread), DataType.b32.narrow (src 5 j.thread),
       DataType.b32.narrow (src 6 j.thread), DataType.b32.narrow (src 7 j.thread),
       DataType.b32.narrow (src 8 j.thread), DataType.b32.narrow (src 9 j.thread)] := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj
    have hat : Step.At lm ⟨0, l⟩ s stmt0 decls0 := by
      refine (hin l hl).at (hphase l hl) ?_ ?_
      · rw [hfunc l hl]; exact hfn
      · rw [hpc l hl]; exact hstmt0
    have op : ∀ k (hk : k < 10), Step.Operand decls0 (fr l) .b32 (.reg (rS k) none)
        (DataType.b32.narrow (src k l)) := fun k hk =>
      .reg rfl (show Fit.exact.accepts .b32 b32 = true by decide) (hdeclS (by omega))
        (hsrc l hl k hk)
    exact
      { at_ := hat, form := hform0, guard := by rw [hguard0]; exact .none, dst := hdst0,
        apart := by decide,
        dstOk := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ⟨rfl, by decide, hdeclS (k := 10) (by decide)⟩
          · exact ⟨rfl, by decide, hdeclS (k := 11) (by decide)⟩
          · exact ⟨rfl, by decide, hdeclS (k := 12) (by decide)⟩
          · exact ⟨rfl, by decide, hdeclS (k := 13) (by decide)⟩,
        srcs := by
          rw [hsrcs0]
          exact .cons (op 0 (by decide)) (.cons (op 1 (by decide)) (.cons (op 2 (by decide))
            (.cons (op 3 (by decide)) (.cons (op 4 (by decide)) (.cons (op 5 (by decide))
            (.cons (op 6 (by decide)) (.cons (op 7 (by decide)) (.cons (op 8 (by decide))
            (.cons (op 9 (by decide)) .nil))))))))) }

/-- **A step of the warp.** In any state in which the 32 threads of the warp are in the
kernel at instruction 0, having passed it equally often, lane `l` with `src k l` in its `k`-th source register; the launch
lists the bound `β`; and the oracle begins with `ans l 0` to `ans l 3` for each lane `l`
in turn, each a result the bound allows for its element: the step of the warp, named by
any thread `i0`, has exactly one outcome `s'`. In it every lane `l` is at instruction 1
with `ans l k` in `%d0` to `%d3`, and the oracle has `o'` left. -/
theorem float_step (s : Exec) (fr : Nat → Frame) (src ans : Nat → Nat → BitVec 32) (β : Rat)
    (o' : List Nat)
    (hin : ∀ l < 32, Step.InCall s ⟨0, l⟩ (fr l) [])
    (hfunc : ∀ l < 32, (fr l).func = 0) (hpc : ∀ l < 32, (fr l).pc = 0)
    (hphase : ∀ l < 32, (fr l).phase = 0)
    (hpass : ∀ l < 32, Step.passes s.machine ⟨0, l⟩ (0, 0) = Step.passes s.machine ⟨0, 0⟩ (0, 0))
    (hsrc : ∀ l < 32, ∀ k < 10, (fr l).readReg (rS k) = some (src k l))
    (hlist : s.machine.launch.accuracy.lookup contract = some β)
    (hok : ∀ l < 32, ∀ k < 4,
      allowed (some β) (terms? l (brings src l) (PTX.Instructions.Mma.tableOf (brings src)) k)
        (ans l k).toNat = true)
    (ho : s.oracle = ((List.range 32).flatMap fun l =>
      [(ans l 0).toNat, (ans l 1).toNat, (ans l 2).toNat, (ans l 3).toNat]) ++ o')
    {i0 : Nat} (h0 : i0 < 32) :
    ∃ s', (∀ out, Step.Takes semantics lm ⟨0, i0⟩ s out ↔ out = .ok s') ∧
      (∀ l < 32, ∃ fr', Step.InCall s' ⟨0, l⟩ fr' [] ∧ fr'.pc = 1 ∧
        ∀ k < 4, fr'.readReg (rD k) = some (ans l k)) ∧
      s'.oracle = o' := by
  let xs : Nat → List (BitVec DataType.b32.width) := fun l =>
    [DataType.b32.narrow (src 0 l), DataType.b32.narrow (src 1 l), DataType.b32.narrow (src 2 l),
     DataType.b32.narrow (src 3 l), DataType.b32.narrow (src 4 l), DataType.b32.narrow (src 5 l),
     DataType.b32.narrow (src 6 l), DataType.b32.narrow (src 7 l), DataType.b32.narrow (src 8 l),
     DataType.b32.narrow (src 9 l)]
  let ansL : Nat → List (BitVec DataType.b32.width) := fun l =>
    [ans l 0, ans l 1, ans l 2, ans l 3]
  have hnar : ∀ v : BitVec 32, (DataType.b32.narrow v).toNat = v.toNat :=
    fun v => DataType.toNat_narrow_of_width_eq .b32 v rfl
  have cons : ∀ {u v : Nat} {us vs : List Nat}, u = v → us = vs → u :: us = v :: vs :=
    fun h1 h2 => by rw [h1, h2]
  have hdata : ∀ l, PTX.Instructions.Mma.data (xs l) = brings src l := fun l =>
    cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _)
      (cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _) rfl)))))))))
  have hmember := members s fr src hin hfunc hpc hphase hsrc h0
  have horacle : s.oracle = ((Step.warpOf ⟨0, i0⟩).flatMap fun j =>
      (ansL j.thread).map (·.toNat)) ++ o' := by
    rw [ho, warp_eq h0, List.flatMap_map]
    rfl
  obtain ⟨s', htakes, hframes, hkept⟩ :=
    PTX.Instructions.MmaFloat.step_group (m := lm) (s := s) (id := ⟨0, i0⟩)
      (fun j => fr j.thread) (fun _ => []) (fun j => xs j.thread) (fun j => ansL j.thread) o'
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
      (brings src)
      (fun j hj => by
        obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj
        show brings src (Launch.lane l) = PTX.Instructions.Mma.data (xs l)
        rw [lane_eq hl]
        exact (hdata l).symm)
      hlist
      (fun j hj => by
        obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj
        show PTX.Instructions.MmaFloat.AllAllowed (some β) (Launch.lane l)
          (brings src (Launch.lane l)) (PTX.Instructions.Mma.tableOf (brings src)) [0, 1, 2, 3]
          [ans l 0, ans l 1, ans l 2, ans l 3]
        rw [lane_eq hl]
        exact ⟨hok l hl 0 (by decide), hok l hl 1 (by decide), hok l hl 2 (by decide),
          hok l hl 3 (by decide), trivial⟩)
      horacle
  refine ⟨s', htakes, fun l hl => ?_, hkept.oracle⟩
  have hfr := hframes ⟨0, l⟩ ((mem_warp h0).mpr ⟨l, hl, rfl⟩)
  refine ⟨_, hfr, by simp [hpc l hl], fun k hk => ?_⟩
  have hwide : ∀ v : BitVec 32, DataType.b32.widen (rD k).type.width v = v := fun v =>
    BitVec.eq_of_toNat_eq (DataType.toNat_widen_of_width_eq .b32 (m := (rD k).type.width) v rfl)
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hrd : [rD 0, rD 1, rD 2, rD 3][k]? = some (rD k) := by
    rcases hk' with rfl | rfl | rfl | rfl <;> rfl
  have hv : (ansL l)[k]? = some (ans l k) := by
    rcases hk' with rfl | rfl | rfl | rfl <;> rfl
  rw [Frame.readReg_advance]
  exact (Step.readReg_writeRegs .b32 _ _ (fr l) k (rD k) (ans l k) (by decide) hrd hv
    (show 0 < 32 by decide)).trans (congrArg some (hwide _))

/-- **What the values are, as numbers.** If the launch lists the bound `β`, and the
registers of the lanes hold the fragments of matrices `A`, `B` and `C` of numbers (none a
NaN, an infinity or a subnormal number: `regular`), a value `v` that the oracle is allowed
for element `k` of lane `l` is a number `q` with

  `|q - (A[r][0] B[0][j] + ... + A[r][15] B[15][j] + C[r][j])| <= β S`,

where `[r][j]` is the place of that element in D and `S` is the sum of the magnitudes of
those seventeen terms, if `S (1 + β)` is within the format. -/
theorem element_within (src : Nat → Nat → BitVec 32) (β : Rat) (A B C : Nat → Nat → Rat)
    {l k : Nat} {v : Nat}
    (hA : ∀ n < 16, regular .binary16 (bitsA (PTX.Instructions.Mma.tableOf (brings src))
      (PTX.Instructions.Mma.rowOf l k) n) = some (A (PTX.Instructions.Mma.rowOf l k) n))
    (hB : ∀ n < 16, regular .binary16 (bitsB (PTX.Instructions.Mma.tableOf (brings src)) n
      (PTX.Instructions.Mma.colOf l k)) = some (B n (PTX.Instructions.Mma.colOf l k)))
    (hC : regular .binary32 ((brings src l).getD (6 + k) 0) =
      some (C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k)))
    (hok : allowed (some β)
      (terms? l (brings src l) (PTX.Instructions.Mma.tableOf (brings src)) k) v = true)
    (hS : magnitude ((List.range 16).map (fun n => A (PTX.Instructions.Mma.rowOf l k) n *
        B n (PTX.Instructions.Mma.colOf l k)) ++
        [C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k)]) * (1 + β) ≤
      FloatFormat.binary32.maxFinite) :
    ∃ q : Rat, (FloatFormat.binary32.decodeNat v).toRat? = some q ∧
      (q - total ((List.range 16).map (fun n => A (PTX.Instructions.Mma.rowOf l k) n *
        B n (PTX.Instructions.Mma.colOf l k)) ++
        [C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k)])).abs ≤
      β * magnitude ((List.range 16).map (fun n => A (PTX.Instructions.Mma.rowOf l k) n *
        B n (PTX.Instructions.Mma.colOf l k)) ++
        [C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k)]) :=
  PTX.Instructions.MmaFloat.allowed_bound hA hB hC hok hS

/-- Four values that are allowed for the four elements are four values. -/
theorem four_of_allAllowed {bound : Option Rat} {lane : Nat} {own : List Nat}
    {table : Nat → Option (List Nat)} {vs : List (BitVec 32)}
    (h : PTX.Instructions.MmaFloat.AllAllowed bound lane own table (List.range 4) vs) :
    ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] ∧
      allowed bound (terms? lane own table 0) v0.toNat = true ∧
      allowed bound (terms? lane own table 1) v1.toNat = true ∧
      allowed bound (terms? lane own table 2) v2.toNat = true ∧
      allowed bound (terms? lane own table 3) v3.toNat = true := by
  have e : List.range 4 = [0, 1, 2, 3] := by decide
  rw [e] at h
  match vs, h with
  | [v0, v1, v2, v3], ⟨h0, h1, h2, h3, _⟩ => exact ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩

/-- **Every step of the warp is such a step.** In the same states, however the oracle
begins: if the step named by any thread `i0` is taken at all, with whatever outcome, the
oracle began with four values for each lane, each a result the bound allows. Nothing is
assumed about the oracle; `Step.Takes` holds it to what the instruction asked. -/
theorem float_given (s : Exec) (fr : Nat → Frame) (src : Nat → Nat → BitVec 32) (β : Rat)
    (hin : ∀ l < 32, Step.InCall s ⟨0, l⟩ (fr l) [])
    (hfunc : ∀ l < 32, (fr l).func = 0) (hpc : ∀ l < 32, (fr l).pc = 0)
    (hphase : ∀ l < 32, (fr l).phase = 0)
    (hpass : ∀ l < 32, Step.passes s.machine ⟨0, l⟩ (0, 0) = Step.passes s.machine ⟨0, 0⟩ (0, 0))
    (hsrc : ∀ l < 32, ∀ k < 10, (fr l).readReg (rS k) = some (src k l))
    (hlist : s.machine.launch.accuracy.lookup contract = some β)
    {i0 : Nat} (h0 : i0 < 32) {out : Except Failure Exec}
    (ht : Step.Takes semantics lm ⟨0, i0⟩ s out) :
    ∃ (ans : Nat → Nat → BitVec 32) (o' : List Nat),
      (∀ l < 32, ∀ k < 4,
        allowed (some β) (terms? l (brings src l) (PTX.Instructions.Mma.tableOf (brings src)) k)
          (ans l k).toNat = true) ∧
      s.oracle = ((List.range 32).flatMap fun l =>
        [(ans l 0).toNat, (ans l 1).toNat, (ans l 2).toNat, (ans l 3).toNat]) ++ o' := by
  let xs : Nat → List (BitVec DataType.b32.width) := fun l =>
    [DataType.b32.narrow (src 0 l), DataType.b32.narrow (src 1 l), DataType.b32.narrow (src 2 l),
     DataType.b32.narrow (src 3 l), DataType.b32.narrow (src 4 l), DataType.b32.narrow (src 5 l),
     DataType.b32.narrow (src 6 l), DataType.b32.narrow (src 7 l), DataType.b32.narrow (src 8 l),
     DataType.b32.narrow (src 9 l)]
  have hnar : ∀ v : BitVec 32, (DataType.b32.narrow v).toNat = v.toNat :=
    fun v => DataType.toNat_narrow_of_width_eq .b32 v rfl
  have cons : ∀ {u v : Nat} {us vs : List Nat}, u = v → us = vs → u :: us = v :: vs :=
    fun h1 h2 => by rw [h1, h2]
  have hdata : ∀ l, PTX.Instructions.Mma.data (xs l) = brings src l := fun l =>
    cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _)
      (cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _) (cons (hnar _) rfl)))))))))
  have hmember := members s fr src hin hfunc hpc hphase hsrc h0
  obtain ⟨ansL, o', hall, ho⟩ :=
    PTX.Instructions.MmaFloat.step_group_inv (m := lm) (s := s) (id := ⟨0, i0⟩)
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
      (brings src)
      (fun j hj => by
        obtain ⟨l, hl, rfl⟩ := (mem_warp h0).mp hj
        show brings src (Launch.lane l) = PTX.Instructions.Mma.data (xs l)
        rw [lane_eq hl]
        exact (hdata l).symm)
      hlist ht
  have hfour : ∀ l < 32, ∃ v0 v1 v2 v3, ansL ⟨0, l⟩ = [v0, v1, v2, v3] ∧
      allowed (some β) (terms? l (brings src l) (PTX.Instructions.Mma.tableOf (brings src)) 0)
        v0.toNat = true ∧
      allowed (some β) (terms? l (brings src l) (PTX.Instructions.Mma.tableOf (brings src)) 1)
        v1.toNat = true ∧
      allowed (some β) (terms? l (brings src l) (PTX.Instructions.Mma.tableOf (brings src)) 2)
        v2.toNat = true ∧
      allowed (some β) (terms? l (brings src l) (PTX.Instructions.Mma.tableOf (brings src)) 3)
        v3.toNat = true := fun l hl => by
    have := hall ⟨0, l⟩ ((mem_warp h0).mpr ⟨l, hl, rfl⟩)
    have e : Launch.lane (⟨0, l⟩ : ThreadId).thread = l := lane_eq hl
    rw [e] at this
    exact four_of_allAllowed this
  refine ⟨fun l k => (ansL ⟨0, l⟩).getD k 0, o', fun l hl k hk => ?_, ?_⟩
  · obtain ⟨v0, v1, v2, v3, e, a0, a1, a2, a3⟩ := hfour l hl
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    show allowed _ _ ((ansL ⟨0, l⟩).getD k 0).toNat = true
    rw [e]
    rcases hk' with rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  · rw [ho, warp_eq h0, List.flatMap_map]
    congr 1
    refine PTX.Instructions.flatMap_congr_mem _ fun l hl => ?_
    obtain ⟨v0, v1, v2, v3, e, -⟩ := hfour l (List.mem_range.mp hl)
    show (ansL ⟨0, l⟩).map (·.toNat) =
      [((ansL ⟨0, l⟩).getD 0 0).toNat, ((ansL ⟨0, l⟩).getD 1 0).toNat,
       ((ansL ⟨0, l⟩).getD 2 0).toNat, ((ansL ⟨0, l⟩).getD 3 0).toNat]
    rw [e]
    rfl

/-- **Every step of the warp is within the bound.** The 32 threads of the warp are at
instruction 0, having passed it equally often; the launch lists the bound `β`; and the
registers of the lanes hold the fragments of matrices `A`, `B` and `C` of numbers, small
enough for the bound to speak (`element_within`). Then a step named by any thread `i0`,
if it is taken, does not fail, whatever the oracle holds; and afterwards every lane is at
instruction 1 and has in `%d0` to `%d3` numbers at most `β` times the sum of the
magnitudes of their terms from their elements of `A B + C`. -/
theorem float_step_within (s : Exec) (fr : Nat → Frame) (src : Nat → Nat → BitVec 32) (β : Rat)
    (A B C : Nat → Nat → Rat)
    (hin : ∀ l < 32, Step.InCall s ⟨0, l⟩ (fr l) [])
    (hfunc : ∀ l < 32, (fr l).func = 0) (hpc : ∀ l < 32, (fr l).pc = 0)
    (hphase : ∀ l < 32, (fr l).phase = 0)
    (hpass : ∀ l < 32, Step.passes s.machine ⟨0, l⟩ (0, 0) = Step.passes s.machine ⟨0, 0⟩ (0, 0))
    (hsrc : ∀ l < 32, ∀ k < 10, (fr l).readReg (rS k) = some (src k l))
    (hlist : s.machine.launch.accuracy.lookup contract = some β)
    (hA : ∀ l < 32, ∀ k < 4, ∀ n < 16,
      regular .binary16 (bitsA (PTX.Instructions.Mma.tableOf (brings src))
        (PTX.Instructions.Mma.rowOf l k) n) = some (A (PTX.Instructions.Mma.rowOf l k) n))
    (hB : ∀ l < 32, ∀ k < 4, ∀ n < 16,
      regular .binary16 (bitsB (PTX.Instructions.Mma.tableOf (brings src)) n
        (PTX.Instructions.Mma.colOf l k)) = some (B n (PTX.Instructions.Mma.colOf l k)))
    (hC : ∀ l < 32, ∀ k < 4, regular .binary32 ((brings src l).getD (6 + k) 0) =
      some (C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k)))
    (hS : ∀ l < 32, ∀ k < 4,
      magnitude ((List.range 16).map (fun n => A (PTX.Instructions.Mma.rowOf l k) n *
        B n (PTX.Instructions.Mma.colOf l k)) ++
        [C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k)]) * (1 + β) ≤
      FloatFormat.binary32.maxFinite)
    {i0 : Nat} (h0 : i0 < 32) {out : Except Failure Exec}
    (ht : Step.Takes semantics lm ⟨0, i0⟩ s out) :
    ∃ s', out = .ok s' ∧ ∀ l < 32, ∃ fr', Step.InCall s' ⟨0, l⟩ fr' [] ∧ fr'.pc = 1 ∧
      ∀ k < 4, ∃ (v : BitVec 32) (q : Rat), fr'.readReg (rD k) = some v ∧
        (FloatFormat.binary32.decodeNat v.toNat).toRat? = some q ∧
        (q - total ((List.range 16).map (fun n => A (PTX.Instructions.Mma.rowOf l k) n *
          B n (PTX.Instructions.Mma.colOf l k)) ++
          [C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k)])).abs ≤
        β * magnitude ((List.range 16).map (fun n => A (PTX.Instructions.Mma.rowOf l k) n *
          B n (PTX.Instructions.Mma.colOf l k)) ++
          [C (PTX.Instructions.Mma.rowOf l k) (PTX.Instructions.Mma.colOf l k)]) := by
  obtain ⟨ans, o', hok, ho⟩ := float_given s fr src β hin hfunc hpc hphase hpass hsrc hlist h0 ht
  obtain ⟨s', htakes, hframes, -⟩ :=
    float_step s fr src ans β o' hin hfunc hpc hphase hpass hsrc hlist hok ho h0
  refine ⟨s', (htakes out).mp ht, fun l hl => ?_⟩
  obtain ⟨fr', hfr, hpc', hreg⟩ := hframes l hl
  refine ⟨fr', hfr, hpc', fun k hk => ?_⟩
  obtain ⟨q, hq, hbound⟩ := element_within src β A B C (hA l hl k hk) (hB l hl k hk)
    (hC l hl k hk) (hok l hl k hk) (hS l hl k hk)
  exact ⟨ans l k, q, hreg k hk, hq, hbound⟩

end PTX.Tests.Instructions.MmaFloatLaw
