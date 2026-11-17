module

/-!
# PTX ISA versions

The version a module declares with `.version major.minor` (spec 11.1.1), and the order on
versions. Lemmas about the order are in `PTXLean.Core.Config.Lemmas`.
-/

@[expose] public section

namespace PTX

/-- A PTX ISA version, as written in the `.version` directive. -/
structure Version where
  major : Nat
  minor : Nat
deriving DecidableEq, Repr

namespace Version

/-- Versions are ordered lexicographically: by major number, then by minor number. -/
instance : LE Version :=
  ⟨fun a b => a.major < b.major ∨ (a.major = b.major ∧ a.minor ≤ b.minor)⟩

instance : LT Version :=
  ⟨fun a b => a.major < b.major ∨ (a.major = b.major ∧ a.minor < b.minor)⟩

theorem le_def {a b : Version} :
    a ≤ b ↔ a.major < b.major ∨ (a.major = b.major ∧ a.minor ≤ b.minor) := Iff.rfl

theorem lt_def {a b : Version} :
    a < b ↔ a.major < b.major ∨ (a.major = b.major ∧ a.minor < b.minor) := Iff.rfl

instance (a b : Version) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.major < b.major ∨ (a.major = b.major ∧ a.minor ≤ b.minor)))

instance (a b : Version) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.major < b.major ∨ (a.major = b.major ∧ a.minor < b.minor)))

end Version

end PTX
