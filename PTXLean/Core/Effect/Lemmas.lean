module

public import PTXLean.Core.Effect.Basic
public import PTXLean.Core.Effect.Operand

/-!
# Effects: laws

About the values the oracle supplies:

* `Code.ofNat?_toNat`, `Code.toNat_of_ofNat?`: a value and the number it is written as
  determine each other, so an oracle that is replayed says what the run saw.

About operand access, so that clients do not unfold `Sem.read` and `Sem.write`:

* `Sem.read_reg`, `Sem.read_comp`: reading a register operand that fits is one read of
  that register, chopped to the instruction type.
* `Sem.read_imm`: a constant is read without an effect.
* `Sem.write_reg`, `Sem.write_comp`: writing to a register operand that fits is one write
  of that register, with the result extended to its width.
* `Sem.write_bucket`: writing to the bit bucket does nothing.
* `Sem.read_of_not_canRead`, `Sem.read_ne_unsupported`, and the same for `write`: the
  static checks `Sem.canRead` and `Sem.canWrite` say exactly whether the helper gets to
  the operand or stops because it does not fit.


Under the ordinary rule nothing is chopped or extended, because the register is as wide as
the instruction type: `DataType.width_eq_of_accepts`, `DataType.toNat_narrow_of_width_eq`
and `DataType.toNat_widen_of_width_eq` in `Types/Lemmas.lean`.
-/

@[expose] public section

namespace PTX

namespace Code

theorem ofNat?_toNat : ∀ (c : Code) (x : c.type), c.ofNat? (c.toNat x) = some x
  | bool, false => rfl
  | bool, true  => rfl
  | bits w, (v : BitVec w) => by
    have h : (bits w).toNat v = v.toNat := rfl
    simp [ofNat?, h, v.isLt]
  | below n, (i : Fin n) => by
    have h : (below n).toNat i = i.val := rfl
    simp [ofNat?, h, i.isLt]

theorem toNat_of_ofNat? : ∀ (c : Code) {n : Nat} {x : c.type}, c.ofNat? n = some x →
    c.toNat x = n
  | bool, n, x, h => by
    simp only [ofNat?] at h
    split at h
    · next h0 => cases h; simpa [toNat] using (beq_iff_eq.mp h0).symm
    · split at h
      · next h1 => cases h; simpa [toNat] using (beq_iff_eq.mp h1).symm
      · cases h
  | bits w, n, x, h => by
    simp only [ofNat?] at h
    split at h
    · next hlt => cases h; simp [toNat, Nat.mod_eq_of_lt hlt]
    · cases h
  | below m, n, x, h => by
    simp only [ofNat?] at h
    split at h
    · cases h; rfl
    · cases h

end Code

namespace Sem

theorem read_reg (t : DataType) (r : RegRef) (fit : Fit) (h1 : r.type.len = 1)
    (h2 : fit.accepts t r.type.base = true) :
    read t (.reg r none) fit = (readReg r).bind fun v => .pure (t.narrow v) := by
  simp [read, h1, h2]

theorem read_comp (t : DataType) (r : RegRef) (i : Fin 4) (fit : Fit)
    (h1 : r.type.selects i.val = true) (h2 : fit.accepts t r.type.base = true) :
    read t (.reg r (some i)) fit =
      (readComp r ⟨i.val, VarType.lt_of_selects h1⟩).bind fun v => .pure (t.narrow v) := by
  simp [read, h1, h2]

theorem read_imm (t : DataType) (c : Const) (fit : Fit) {v : BitVec t.width}
    (h : c.toBits? t = some v) : read t (.imm c) fit = .pure v := by
  simp [read, h]

theorem write_reg (t : DataType) (r : RegRef) (v : BitVec t.width) (fit : Fit)
    (h1 : r.type.len = 1) (h2 : fit.accepts t r.type.base = true) :
    write t (.reg r none) v fit = writeReg r (t.widen _ v) := by
  simp [write, h1, h2]

theorem write_comp (t : DataType) (r : RegRef) (i : Fin 4) (v : BitVec t.width) (fit : Fit)
    (h1 : r.type.selects i.val = true) (h2 : fit.accepts t r.type.base = true) :
    write t (.reg r (some i)) v fit =
      writeComp r ⟨i.val, VarType.lt_of_selects h1⟩ (t.widen _ v) := by
  simp [write, h1, h2]

@[simp] theorem write_bucket (t : DataType) (v : BitVec t.width) (fit : Fit) :
    write t .bucket v fit = .pure () := rfl

/-! ### The static checks agree with the helpers -/

variable {α : Type}

/-- A program that begins with an effect whose answer type has a value is not a
failure. -/
theorem step_ne_fail {ι : Type} (e : Eff ι) (k : ι → Prog Eff α) (x : ι) (f : Failure) :
    Prog.step e k ≠ fail f := by
  intro h
  unfold fail at h
  injection h with h1 _ _
  exact (cast h1 x).elim

theorem pure_ne_fail (a : α) (f : Failure) : (Prog.pure a : Prog Eff α) ≠ fail f := by
  intro h
  unfold fail at h
  cases h

/-- An operand that does not pass the check stops the program. -/
theorem read_of_not_canRead (t : DataType) (a : LAtom) (fit : Fit)
    (h : canRead t a fit = false) : ∃ what, read t a fit = unsupported what := by
  unfold canRead at h
  unfold read
  split at h
  · split
    · simp_all
    · exact ⟨_, rfl⟩
  · split
    · simp_all
    · exact ⟨_, rfl⟩
  · split
    · simp_all
    · exact ⟨_, rfl⟩
  · split
    · simp_all
    · exact ⟨_, rfl⟩
  · split
    · next v hv => simp [hv] at h
    · exact ⟨_, rfl⟩
  · split
    · simp_all
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- An operand that passes the check is read: the program does not stop because the
operand does not fit. -/
theorem read_ne_unsupported (t : DataType) (a : LAtom) (fit : Fit)
    (h : canRead t a fit = true) (what : String) : read t a fit ≠ unsupported what := by
  unfold canRead at h
  unfold read
  split at h
  · simp only [h, ↓reduceIte]; exact step_ne_fail _ _ 0 _
  · next r i =>
    have h' : r.type.selects i.val = true ∧ fit.accepts t r.type.base = true := by
      simpa using h
    simp only [h', and_self, ↓reduceDIte]; exact step_ne_fail _ _ 0 _
  · simp only [h, ↓reduceIte]; exact step_ne_fail _ _ 0 _
  · simp only [h, ↓reduceIte]; exact step_ne_fail _ _ 0 _
  · next c =>
    cases hc : c.toBits? t with
    | none => simp [hc] at h
    | some v => simp only []; exact pure_ne_fail _ _
  · simp only [h, ↓reduceIte]; exact step_ne_fail _ _ 0 _
  · cases h

/-- An operand that does not pass the check stops the program. -/
theorem write_of_not_canWrite (t : DataType) (a : LAtom) (v : BitVec t.width) (fit : Fit)
    (h : canWrite t a fit = false) : ∃ what, write t a v fit = unsupported what := by
  unfold canWrite at h
  unfold write
  split at h
  · split
    · simp_all
    · exact ⟨_, rfl⟩
  · split
    · simp_all
    · exact ⟨_, rfl⟩
  · cases h
  · exact ⟨_, rfl⟩

/-- An operand that passes the check is written: the program does not stop because the
operand does not fit. -/
theorem write_ne_unsupported (t : DataType) (a : LAtom) (v : BitVec t.width) (fit : Fit)
    (h : canWrite t a fit = true) (what : String) : write t a v fit ≠ unsupported what := by
  unfold canWrite at h
  unfold write
  split at h
  · simp only [h, ↓reduceIte]; exact step_ne_fail _ _ () _
  · next r i =>
    have h' : r.type.selects i.val = true ∧ fit.accepts t r.type.base = true := by
      simpa using h
    simp only [h', and_self, ↓reduceDIte]; exact step_ne_fail _ _ () _
  · exact pure_ne_fail _ _
  · cases h

end Sem

end PTX
