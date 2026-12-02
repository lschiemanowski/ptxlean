module

public import PTXLean.Core.Config.Basic

/-!
# Availability of features

A PTX feature (an instruction, or a type, qualifier or shape of one) is available under some
versions and targets only. The spec states this per feature as a growing list of clauses,
"from version V on targets T" (the "PTX ISA Notes" and "Target ISA Notes" of each instruction,
and Table 74). This file defines such clauses and when they hold. It contains no features:
the table of features is supplied by `PTXLean.Instructions`.
-/

@[expose] public section

namespace PTX

/-- The ways the spec states which targets support a feature. -/
inductive TargetRule where
  /-- Supported on all target architectures. -/
  | all
  /-- "Requires `sm_n` or higher": every target whose number is at least `n`. -/
  | atLeast (n : Nat)
  /-- "Supported on `sm_na`": that one architecture-specific target only. -/
  | exact (n : Nat)
  /-- "Supported on `sm_nf` or higher in the same family": family-specific targets. -/
  | family (n : Nat)
  /-- Every target whose number is at least `lo` and below `hi`: what is left of a
  feature that "requires `sm_lo` or higher" and was removed "for `.target sm_hi` or
  higher" (the `vote` and `shfl` instructions without `.sync`, 9.7.15.9: "not supported
  on `sm_70` or higher starting PTX ISA version 6.4"). -/
  | between (lo hi : Nat)
deriving DecidableEq, Repr

/-- Whether a target satisfies a rule.

- `atLeast` ignores the suffix: `sm_90a` satisfies "sm_80 or higher".
- `exact` needs the `a` suffix and the same architecture.
- `between` ignores the suffix, as `atLeast` does.
- `family` needs the `f` or the `a` suffix, the same family, and a number at least `n`.
  That an `a` target also gets the family features of its own architecture is how `ptxas`
  9.2 behaves: `add.u8x4`, listed for `sm_120f` only, is accepted on `sm_120a` and `sm_121a`,
  and rejected on `sm_120`, `sm_100f` and `sm_110f`. -/
def TargetRule.matches : TargetRule → Arch → Bool
  | .all,       _ => true
  | .atLeast n, a => decide (Arch.canon n ≤ a.canonNum)
  | .between lo hi, a => decide (Arch.canon lo ≤ a.canonNum) && decide (a.canonNum < Arch.canon hi)
  | .exact n,   a => a.suffix == .a && a.canonNum == Arch.canon n
  | .family n,  a =>
      a.suffix != .base && a.family == Arch.familyOf n && decide (Arch.canon n ≤ a.canonNum)

/-- One line of an availability statement: from version `since` (and before `until`, if
given) on the targets matching `rule`. -/
structure Clause where
  since  : Version
  rule   : TargetRule
  «until» : Option Version := none
deriving Repr

/-- Whether a clause holds under a configuration. -/
def Clause.holds (c : Clause) (cfg : Config) : Bool :=
  decide (c.since ≤ cfg.version) &&
    (match c.until with
     | none => true
     | some u => decide (cfg.version < u)) &&
    c.rule.matches cfg.arch

/-- When a feature is available: under any one of its clauses. -/
abbrev Availability := List Clause

/-- Whether a feature with this availability may be used under a configuration. -/
def Availability.holds (av : Availability) (cfg : Config) : Bool :=
  av.any (·.holds cfg)

/-- The name of a feature. The core treats it as an opaque key. -/
structure Feature where
  name : String
deriving DecidableEq, Repr, Hashable

/-- The availability of every feature. Supplied by `PTXLean.Instructions`. A feature the
table does not list is available nowhere. -/
abbrev FeatureTable := Feature → Option Availability

/-- Whether a feature may be used under a configuration, according to a table. -/
def FeatureTable.available (table : FeatureTable) (cfg : Config) (f : Feature) : Bool :=
  match table f with
  | some av => av.holds cfg
  | none => false

end PTX
