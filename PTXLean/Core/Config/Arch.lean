module

public import PTXLean.Core.Config.Version

/-!
# Target architectures

The architecture a module names with `.target sm_N`, `sm_Nf` or `sm_Na` (spec 11.1.2), the
architecture families, and the table of which target names exist in which PTX ISA version.
-/

@[expose] public section

namespace PTX

/-- The suffix of a target name. `sm_120` is a baseline target; `sm_120f` adds the features
of its architecture family; `sm_120a` adds the features specific to that one architecture. -/
inductive Suffix where
  | base
  | f
  | a
deriving DecidableEq, Repr

/-- A target architecture: `sm_120a` is `⟨120, .a⟩`. -/
structure Arch where
  num    : Nat
  suffix : Suffix := .base
deriving DecidableEq, Repr

namespace Arch

/-- Targets `sm_101*` were renamed to `sm_110*` in PTX ISA 9.0 (spec 11.1.2), so 101 and
110 name the same architecture. Every comparison of architecture numbers goes through this. -/
def canon (n : Nat) : Nat := if n = 101 then 110 else n

/-- The architecture number with the `sm_101` alias resolved. -/
def canonNum (a : Arch) : Nat := canon a.num

/-- The family an architecture number belongs to: `10` for `sm_10x`, `11` for `sm_11x`,
`12` for `sm_12x` (spec Table 70). The spec defines families only from `sm_100` on. -/
def familyOf (n : Nat) : Nat := canon n / 10

/-- The family of an architecture. -/
def family (a : Arch) : Nat := familyOf a.num

end Arch

/-- A target name together with the versions in which it may be written. -/
structure TargetName where
  arch   : Arch
  /-- First PTX ISA version that accepts the name. -/
  since  : Version
  /-- First version that no longer accepts it, if any. -/
  «until» : Option Version := none
deriving Repr

/-- Every target name of the spec with the version that introduced it (spec 11.1.2, "PTX ISA
Notes"). The `sm_101*` names end at 9.0, where they were renamed to `sm_110*`.

For the names it knows, `ptxas` 9.2 agrees on the first version of `sm_86`, `sm_88`, `sm_90`,
`sm_90a`, `sm_100`, `sm_100f`, `sm_110`, `sm_120` and `sm_121`. It does not know `sm_101`,
`sm_107`, or any target below `sm_75`, so those rows rest on the spec alone. -/
def knownTargets : List TargetName :=
  let t (num : Nat) (suffix : Suffix) (major minor : Nat) : TargetName :=
    { arch := ⟨num, suffix⟩, since := ⟨major, minor⟩ }
  [ t 10 .base 1 0, t 11 .base 1 0, t 12 .base 1 2, t 13 .base 1 2,
    t 20 .base 2 0,
    t 30 .base 3 0, t 32 .base 4 0, t 35 .base 3 1, t 37 .base 4 1,
    t 50 .base 4 0, t 52 .base 4 1, t 53 .base 4 2,
    t 60 .base 5 0, t 61 .base 5 0, t 62 .base 5 0,
    t 70 .base 6 0, t 72 .base 6 1, t 75 .base 6 3,
    t 80 .base 7 0, t 86 .base 7 1, t 87 .base 7 4, t 88 .base 9 0, t 89 .base 7 8,
    t 90 .base 7 8, t 90 .a 8 0,
    t 100 .base 8 6, t 100 .f 8 8, t 100 .a 8 6,
    { t 101 .base 8 6 with «until» := some ⟨9, 0⟩ },
    { t 101 .f 8 8 with «until» := some ⟨9, 0⟩ },
    { t 101 .a 8 6 with «until» := some ⟨9, 0⟩ },
    t 103 .base 8 8, t 103 .f 8 8, t 103 .a 8 8,
    t 107 .base 9 4, t 107 .f 9 4, t 107 .a 9 4,
    t 110 .base 9 0, t 110 .f 9 0, t 110 .a 9 0,
    t 120 .base 8 7, t 120 .f 8 8, t 120 .a 8 7,
    t 121 .base 8 8, t 121 .f 8 8, t 121 .a 8 8 ]

/-- Whether a target name may be written in a module of the given version. -/
def Arch.validAt (a : Arch) (v : Version) : Bool :=
  knownTargets.any fun t =>
    t.arch == a && decide (t.since ≤ v) &&
      (match t.until with
       | none => true
       | some u => decide (v < u))

end PTX
