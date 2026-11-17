module

public import PTXLean.Core.Config.Availability

/-!
# Lemmas about versions and availability

The order on versions is a total order, and availability only grows with the version as long
as no clause has an end version.
-/

@[expose] public section

namespace PTX

namespace Version

theorem le_refl (a : Version) : a ≤ a := by
  simp [le_def]

theorem le_trans {a b c : Version} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  simp only [le_def] at *; omega

theorem le_antisymm {a b : Version} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  cases a; cases b
  simp only [le_def, Version.mk.injEq] at *; omega

theorem le_total (a b : Version) : a ≤ b ∨ b ≤ a := by
  simp only [le_def]; omega

theorem lt_iff_le_and_ne {a b : Version} : a < b ↔ a ≤ b ∧ a ≠ b := by
  cases a; cases b
  simp only [lt_def, le_def, ne_eq, Version.mk.injEq]; omega

theorem not_le {a b : Version} : ¬ a ≤ b ↔ b < a := by
  simp only [le_def, lt_def]; omega

theorem lt_of_lt_of_le {a b c : Version} (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  simp only [le_def, lt_def] at *; omega

theorem lt_of_le_of_lt {a b c : Version} (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  simp only [le_def, lt_def] at *; omega

end Version

namespace TargetRule

@[simp] theorem matches_all (a : Arch) : TargetRule.all.matches a = true := rfl

/-- An architecture-specific rule is satisfied only by `a` targets. -/
theorem suffix_of_matches_exact {n : Nat} {a : Arch} (h : (TargetRule.exact n).matches a = true) :
    a.suffix = .a := by
  simp only [TargetRule.matches, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- A family rule is never satisfied by a baseline target. -/
theorem suffix_of_matches_family {n : Nat} {a : Arch}
    (h : (TargetRule.family n).matches a = true) : a.suffix ≠ .base := by
  simp only [TargetRule.matches, Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1

/-- Whatever family features an `f` target has, the `a` target of the same architecture has
too. -/
theorem matches_family_a_of_f {n m : Nat}
    (h : (TargetRule.family n).matches ⟨m, .f⟩ = true) :
    (TargetRule.family n).matches ⟨m, .a⟩ = true := by
  simp only [TargetRule.matches, Arch.family, Arch.canonNum, Bool.and_eq_true] at *
  exact ⟨⟨by decide, h.1.2⟩, h.2⟩

/-- The suffix does not matter for an "`sm_n` or higher" rule. -/
theorem matches_atLeast_suffix {n m : Nat} (s s' : Suffix) :
    (TargetRule.atLeast n).matches ⟨m, s⟩ = (TargetRule.atLeast n).matches ⟨m, s'⟩ := rfl

end TargetRule

/-- A clause without an end version keeps holding in every later version, for the same target. -/
theorem Clause.holds_mono {c : Clause} {cfg cfg' : Config} (hu : c.until = none)
    (hv : cfg.version ≤ cfg'.version) (ha : cfg'.arch = cfg.arch)
    (h : c.holds cfg = true) : c.holds cfg' = true := by
  simp only [Clause.holds, hu, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨Version.le_trans h.1 hv, ha ▸ h.2⟩

/-- Availability without end versions only grows with the version: a feature available at
one version is available at every later version, for the same target. This is the basic
fact behind the claim that PTX versions are additive. -/
theorem Availability.holds_mono {av : Availability} {cfg cfg' : Config}
    (hu : ∀ c ∈ av, c.until = none)
    (hv : cfg.version ≤ cfg'.version) (ha : cfg'.arch = cfg.arch)
    (h : av.holds cfg = true) : av.holds cfg' = true := by
  simp only [Availability.holds, List.any_eq_true] at *
  obtain ⟨c, hc, hh⟩ := h
  exact ⟨c, hc, Clause.holds_mono (hu c hc) hv ha hh⟩

end PTX
