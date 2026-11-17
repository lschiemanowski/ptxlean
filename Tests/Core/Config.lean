module

import PTXLean.Core

/-!
# Checked examples for `PTXLean.Core.Config`

Each example is decided by computation. Those marked `ptxas` reproduce an accept or reject
verdict observed on 2026-11-16 with `ptxas` from CUDA 13.2 (PTX ISA 9.2), by assembling a
one-instruction kernel under the given `.version` and `.target`. The feature availabilities
are transcribed from the spec's Table 74; they are test data here, not part of the core.
-/

namespace PTX.Tests.Config

/-- A configuration from version and target, e.g. `cfg 9 2 120 .a` for 9.2 on `sm_120a`. -/
def cfg (major minor num : Nat) (s : Suffix := .base) : Config :=
  { version := ⟨major, minor⟩, arch := ⟨num, s⟩ }

/-! ## Version order -/

example : (⟨7, 8⟩ : Version) < ⟨8, 0⟩ := by decide
example : (⟨9, 2⟩ : Version) ≤ ⟨9, 2⟩ := by decide
example : ¬ (⟨9, 0⟩ : Version) ≤ ⟨8, 8⟩ := by decide
example : (⟨8, 8⟩ : Version) < ⟨9, 0⟩ := by decide

/-! ## Target names per version (`ptxas`) -/

example : (cfg 8 8 110).targetValid = false := by decide
example : (cfg 9 0 110).targetValid = true := by decide
example : (cfg 8 5 100).targetValid = false := by decide
example : (cfg 8 6 100).targetValid = true := by decide
example : (cfg 7 0 86).targetValid = false := by decide
example : (cfg 7 1 86).targetValid = true := by decide
example : (cfg 8 8 88).targetValid = false := by decide
example : (cfg 9 0 88).targetValid = true := by decide
example : (cfg 7 7 90).targetValid = false := by decide
example : (cfg 7 8 90).targetValid = true := by decide
example : (cfg 7 8 90 .a).targetValid = false := by decide
example : (cfg 8 0 90 .a).targetValid = true := by decide
example : (cfg 8 6 120).targetValid = false := by decide
example : (cfg 8 7 120).targetValid = true := by decide
example : (cfg 8 7 121).targetValid = false := by decide
example : (cfg 8 8 121 .a).targetValid = true := by decide
example : (cfg 8 7 100 .f).targetValid = false := by decide
example : (cfg 8 8 100 .f).targetValid = true := by decide

/-! ## Target names per version (spec only: `ptxas` 9.2 does not know these names) -/

example : (cfg 8 6 101).targetValid = true := by decide
example : (cfg 8 8 101 .f).targetValid = true := by decide
example : (cfg 9 0 101).targetValid = false := by decide
example : (cfg 9 3 107).targetValid = false := by decide
example : (cfg 9 4 107 .a).targetValid = true := by decide
example : (cfg 9 5 42).targetValid = false := by decide

/-! ## The `sm_101` alias and families -/

example : (Arch.mk 101 .f).canonNum = 110 := by decide
example : (Arch.mk 101 .f).family = (Arch.mk 110 .f).family := by decide
example : (Arch.mk 103 .a).family = (Arch.mk 100 .f).family := by decide
example : (Arch.mk 121 .f).family ≠ (Arch.mk 110 .f).family := by decide

/-! ## A family-specific feature: `add.u8x4` (`ptxas`)

Table 74 lists it from 9.2 on `sm_120f` only. -/

def addU8x4 : Availability := [{ since := ⟨9, 2⟩, rule := .family 120 }]

example : addU8x4.holds (cfg 9 2 120) = false := by decide
example : addU8x4.holds (cfg 9 2 120 .f) = true := by decide
example : addU8x4.holds (cfg 9 2 120 .a) = true := by decide
example : addU8x4.holds (cfg 9 2 121) = false := by decide
example : addU8x4.holds (cfg 9 2 121 .f) = true := by decide
example : addU8x4.holds (cfg 9 2 121 .a) = true := by decide
example : addU8x4.holds (cfg 9 2 100 .f) = false := by decide
example : addU8x4.holds (cfg 9 2 110 .f) = false := by decide
example : addU8x4.holds (cfg 9 2 90 .a) = false := by decide
example : addU8x4.holds (cfg 9 1 120 .f) = false := by decide

/-! ## A feature with several clauses: `setmaxnreg` (`ptxas`)

Table 74: 8.0 on `sm_90a`; 8.6 on `sm_100a`, `sm_120a`; 8.8 on `sm_100f`, `sm_120f`;
9.0 on `sm_110f`. -/

def setmaxnreg : Availability :=
  [ { since := ⟨8, 0⟩, rule := .exact 90 },
    { since := ⟨8, 6⟩, rule := .exact 100 },
    { since := ⟨8, 6⟩, rule := .exact 120 },
    { since := ⟨8, 8⟩, rule := .family 100 },
    { since := ⟨8, 8⟩, rule := .family 120 },
    { since := ⟨9, 0⟩, rule := .family 110 } ]

example : setmaxnreg.holds (cfg 9 2 90) = false := by decide
example : setmaxnreg.holds (cfg 9 2 90 .a) = true := by decide
example : setmaxnreg.holds (cfg 9 2 100) = false := by decide
example : setmaxnreg.holds (cfg 9 2 100 .a) = true := by decide
example : setmaxnreg.holds (cfg 9 2 100 .f) = true := by decide
example : setmaxnreg.holds (cfg 9 2 103) = false := by decide
example : setmaxnreg.holds (cfg 9 2 103 .f) = true := by decide
example : setmaxnreg.holds (cfg 9 2 103 .a) = true := by decide
example : setmaxnreg.holds (cfg 9 2 110) = false := by decide
example : setmaxnreg.holds (cfg 9 2 110 .f) = true := by decide
example : setmaxnreg.holds (cfg 9 2 110 .a) = true := by decide
example : setmaxnreg.holds (cfg 9 2 120) = false := by decide
example : setmaxnreg.holds (cfg 9 2 120 .f) = true := by decide
example : setmaxnreg.holds (cfg 9 2 120 .a) = true := by decide
example : setmaxnreg.holds (cfg 9 2 121 .f) = true := by decide
example : setmaxnreg.holds (cfg 9 2 121 .a) = true := by decide
example : setmaxnreg.holds (cfg 8 5 90 .a) = true := by decide
example : setmaxnreg.holds (cfg 7 8 90) = false := by decide
example : setmaxnreg.holds (cfg 8 7 100 .a) = true := by decide
example : setmaxnreg.holds (cfg 8 8 100 .f) = true := by decide

/-! ## An architecture-specific feature: `wgmma.fence` (`ptxas`)

Table 74: 8.0 on `sm_90a` only. -/

def wgmmaFence : Availability := [{ since := ⟨8, 0⟩, rule := .exact 90 }]

example : wgmmaFence.holds (cfg 9 2 90) = false := by decide
example : wgmmaFence.holds (cfg 9 2 90 .a) = true := by decide
example : wgmmaFence.holds (cfg 9 2 100 .a) = false := by decide
example : wgmmaFence.holds (cfg 9 2 100 .f) = false := by decide
example : wgmmaFence.holds (cfg 9 2 120 .a) = false := by decide

/-! ## Clauses added over time: the `.rs` rounding mode (spec only)

Table 74: 8.7 on `sm_100a`; 8.8 also on `sm_103a`. -/

def rsRounding : Availability :=
  [ { since := ⟨8, 7⟩, rule := .exact 100 },
    { since := ⟨8, 8⟩, rule := .exact 103 } ]

example : rsRounding.holds (cfg 8 7 100 .a) = true := by decide
example : rsRounding.holds (cfg 8 7 103 .a) = false := by decide
example : rsRounding.holds (cfg 8 8 103 .a) = true := by decide
example : rsRounding.holds (cfg 9 5 100 .f) = false := by decide

/-! ## "`sm_n` or higher" and the target floor -/

example : (TargetRule.atLeast 80).matches ⟨90, .a⟩ = true := by decide
example : (TargetRule.atLeast 86).matches ⟨80, .base⟩ = false := by decide
example : (cfg 9 2 75).hasSemantics = true := by decide
example : (cfg 9 2 62).hasSemantics = false := by decide

/-! ## The feature table -/

def table : FeatureTable := fun f =>
  if f.name = "setmaxnreg" then some setmaxnreg else none

example : table.available (cfg 9 2 120 .a) ⟨"setmaxnreg"⟩ = true := by decide
example : table.available (cfg 9 2 120) ⟨"setmaxnreg"⟩ = false := by decide
example : table.available (cfg 9 2 120 .a) ⟨"not listed"⟩ = false := by decide

end PTX.Tests.Config
