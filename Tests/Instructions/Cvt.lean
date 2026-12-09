module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `cvt` between integer types

What the decoder of `PTXLean/Instructions/Cvt.lean` says, with an example for each probe on
`cvt` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the conversion gives; and
kernels of one thread with what an RTX 5090 gave for them (`scripts/probes/cvt.py`).
-/

namespace PTX.Tests.Instructions.Cvt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

/-- The integer types, in the order of the probes. -/
def types : List String := ["u8", "u16", "u32", "u64", "s8", "s16", "s32", "s64"]

/-- A register of the probes that goes with the type: of its size, signed or not. -/
def regOf : String → String
  | "u8" | "s8" => "%b"
  | "u16"       => "%h"
  | "s16"       => "%sh"
  | "u32"       => "%r"
  | "s32"       => "%s"
  | _           => "%d"

/-- `cvt-D-A`, and with `sat` `cvt-sat-D-A`: `cvt{.sat}.D.A` with a register for each. -/
def pair (sat : Bool) (d a : String) : Verdict :=
  verdict (ins "cvt" ((if sat then ["sat"] else []) ++ [d, a])
    [.atom (.ident (regOf d)), .atom (.ident (regOf a))])

-- `cvt-u8-u8` to `cvt-s64-s64`: every pair of integer types is a form, as `ptxas` has it.
example : (types.all fun d => types.all fun a => pair false d a == .accepted) = true := by
  decide +kernel
-- `cvt-sat-u8-u8` to `cvt-sat-s64-s64`: `.sat` goes with a pair where the destination
-- type cannot hold every number of the source type, and with no other; the rest is
-- invalid. A row for each destination type, a column for each source type, as `ptxas`
-- answered.
example : (types.map fun d => types.map fun a => pair true d a == .accepted)
    = [[false, true, true, true, true, true, true, true],
       [false, false, true, true, true, true, true, true],
       [false, false, false, true, true, true, true, true],
       [false, false, false, false, true, true, true, true],
       [true, true, true, true, false, true, true, true],
       [false, true, true, true, false, false, true, true],
       [false, false, true, true, false, false, false, true],
       [false, false, false, true, false, false, false, false]] := by decide +kernel
example : (types.all fun d => types.all fun a =>
    pair true d a == .accepted || pair true d a == .invalid) = true := by decide +kernel

-- cvt-wide-source
example : verdict (ins "cvt" ["u32", "u8"] [.atom (.ident "%r"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- cvt-wide-destination
example : verdict (ins "cvt" ["s16", "u32"] [.atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- cvt-wide-both
example : verdict (ins "cvt" ["u8", "s8"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- cvt-narrow-source
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- cvt-narrow-destination
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-bits-source
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- cvt-bits-destination
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%bd"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- cvt-bits-wide
example : verdict (ins "cvt" ["u16", "u8"] [.atom (.ident "%br"), .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- cvt-float-source-register
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-float-destination-register
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%fd"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-pred-source
example : verdict (ins "cvt" ["u32", "u8"] [.atom (.ident "%r"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- cvt-constant
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.imm (.int 5))])
    = .accepted := by decide +kernel
-- cvt-negative-constant
example : verdict (ins "cvt" ["s64", "s32"] [.atom (.ident "%d"), .atom (.imm (.un .neg (.int 5)))])
    = .accepted := by decide +kernel
-- cvt-large-constant
example : verdict (ins "cvt" ["u64", "u8"] [.atom (.ident "%d"), .atom (.imm (.int 300))])
    = .accepted := by decide +kernel
-- cvt-float-constant
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- cvt-special-register
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%tid" (some 0))])
    = .accepted := by decide +kernel
-- cvt-special-register-whole
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%laneid")])
    = .accepted := by decide +kernel
-- cvt-special-register-vector
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%tid")])
    = .invalid := by decide +kernel
-- cvt-special-register-narrow
example : verdict (ins "cvt" ["u32", "u16"] [.atom (.ident "%r"), .atom (.ident "%tid" (some 0))])
    = .accepted := by decide +kernel
-- cvt-special-register-destination
example : verdict (ins "cvt" ["u32", "u32"] [.atom (.ident "%laneid"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-component-source
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%v" (some 1))])
    = .accepted := by decide +kernel
-- cvt-component-destination
example : verdict (ins "cvt" ["u32", "u16"] [.atom (.ident "%v" (some 0)), .atom (.ident "%h")])
    = .accepted := by decide +kernel
-- cvt-vector
example : verdict (ins "cvt" ["u32", "u32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- cvt-bucket
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.bucket), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-guard
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- cvt-guard-component
example : verdict (ins "cvt" ["u32", "u16"] [.atom (.ident "%v" (some 0)), .atom (.ident "%h")] (gd "%p"))
    = .undefined := by decide +kernel
-- cvt-one-type
example : verdict (ins "cvt" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-three-types
example : verdict (ins "cvt" ["u64", "u32", "u16"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-no-type
example : verdict (ins "cvt" [] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-b32
example : verdict (ins "cvt" ["b32", "u32"] [.atom (.ident "%br"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-from-b32
example : verdict (ins "cvt" ["u64", "b32"] [.atom (.ident "%d"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- cvt-pred-type
example : verdict (ins "cvt" ["u32", "pred"] [.atom (.ident "%r"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- cvt-one-operand
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- cvt-three-operands
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-rni
example : verdict (ins "cvt" ["rni", "u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-rn
example : verdict (ins "cvt" ["rn", "u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-rz-narrow
example : verdict (ins "cvt" ["rzi", "u16", "u32"] [.atom (.ident "%h"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-ftz
example : verdict (ins "cvt" ["ftz", "u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-sat-twice
example : verdict (ins "cvt" ["sat", "sat", "u8", "u32"] [.atom (.ident "%b"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-sat-after-types: STRICTER: the syntax has `.sat` before the types
example : verdict (ins "cvt" ["u8", "u32", "sat"] [.atom (.ident "%b"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-sat-wide-registers
example : verdict (ins "cvt" ["sat", "s16", "u32"] [.atom (.ident "%r"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- cvt-relu
example : verdict (ins "cvt" ["relu", "u8", "u32"] [.atom (.ident "%b"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-b128-destination
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%q"), .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- cvt-b128-source
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%q")])
    = .accepted := by decide +kernel
-- cvt-sat-component
example : verdict (ins "cvt" ["sat", "u8", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- cvt-sat-component-source
example : verdict (ins "cvt" ["sat", "u8", "u32"] [.atom (.ident "%r"), .atom (.ident "%v" (some 0))])
    = .accepted := by decide +kernel
-- cvt-label
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "k")])
    = .invalid := by decide +kernel
-- cvt-memory
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- cvt-float-three-operands
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-float-bad-type
example : verdict (ins "cvt" ["rn", "f32", "b32"] [.atom (.ident "%f"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- cvt-packed-one-operand
example : verdict (ins "cvt" ["rn", "f16x2", "f32"] [.atom (.ident "%hx")])
    = .invalid := by decide +kernel

/-! ### With a floating-point type

The probes of `scripts/probes/instructions.sh` on `cvt` with a floating-point type, under
the same names. -/

-- cvt-f32-s32
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- cvt-f32-s32-unrounded (ptxas: Rounding modifier required for instruction 'cvt')
example : verdict (ins "cvt" ["f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-s32-f64
example : verdict (ins "cvt" ["rzi", "s32", "f64"] [.atom (.ident "%s"), .atom (.ident "%fd")])
    = .accepted := by decide +kernel
-- cvt-s32-f64-unrounded (ptxas: Rounding modifier required for instruction 'cvt')
example : verdict (ins "cvt" ["s32", "f64"] [.atom (.ident "%s"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-f32-f32-rni
example : verdict (ins "cvt" ["rni", "f32", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-f32-f32
example : verdict (ins "cvt" ["f32", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-f64-f32
example : verdict (ins "cvt" ["f64", "f32"] [.atom (.ident "%fd"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-f32-f64
example : verdict (ins "cvt" ["rn", "f32", "f64"] [.atom (.ident "%f"), .atom (.ident "%fd")])
    = .accepted := by decide +kernel
-- cvt-f16-f32
example : verdict (ins "cvt" ["rn", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-bf16-f32
example : verdict (ins "cvt" ["rn", "bf16", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-f32-f64-unrounded (ptxas: Rounding modifier required for instruction 'cvt')
example : verdict (ins "cvt" ["f32", "f64"] [.atom (.ident "%f"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-f32-s32-rni (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rni", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-s32-f32-rn (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "s32", "f32"] [.atom (.ident "%s"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f32-f32-rn (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f32", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f64-f32-rn (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f64", "f32"] [.atom (.ident "%fd"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f64-f32-rni (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rni", "f64", "f32"] [.atom (.ident "%fd"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f16-f32-rni (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rni", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f32-rna (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rna", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f32-rs (ptxas: Illegal modifier '.rs' for instruction 'cvt' with type '.f16.f32')
example : verdict (ins "cvt" ["rs", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-two-roundings (ptxas: Multiple rounding modifiers specified)
example : verdict (ins "cvt" ["rn", "rz", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-f16-f16
example : verdict (ins "cvt" ["f16", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh")])
    = .accepted := by decide +kernel
-- cvt-f16-f16-rpi
example : verdict (ins "cvt" ["rpi", "f16", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh")])
    = .accepted := by decide +kernel
-- cvt-u64-f16
example : verdict (ins "cvt" ["rmi", "u64", "f16"] [.atom (.ident "%d"), .atom (.ident "%fh")])
    = .accepted := by decide +kernel
-- cvt-f64-u64
example : verdict (ins "cvt" ["rp", "f64", "u64"] [.atom (.ident "%fd"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- cvt-f16-u8
example : verdict (ins "cvt" ["rz", "f16", "u8"] [.atom (.ident "%fh"), .atom (.ident "%b")])
    = .accepted := by decide +kernel
-- cvt-bf16-f16
example : verdict (ins "cvt" ["rn", "bf16", "f16"] [.atom (.ident "%bh"), .atom (.ident "%fh")])
    = .accepted := by decide +kernel
-- cvt-bf16-f16-unrounded: STRICTER: precision is lost, and the Floating Point Notes require a rounding modifier
example : verdict (ins "cvt" ["bf16", "f16"] [.atom (.ident "%bh"), .atom (.ident "%fh")])
    = .invalid := by decide +kernel
-- cvt-f16-bf16-unrounded: STRICTER: precision is lost, and the Floating Point Notes require a rounding modifier
example : verdict (ins "cvt" ["f16", "bf16"] [.atom (.ident "%fh"), .atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- cvt-bf16-f16-rni (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rni", "bf16", "f16"] [.atom (.ident "%bh"), .atom (.ident "%fh")])
    = .invalid := by decide +kernel
-- cvt-bf16-bf16-rni
example : verdict (ins "cvt" ["rni", "bf16", "bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh")])
    = .accepted := by decide +kernel
-- cvt-bf16-bf16
example : verdict (ins "cvt" ["bf16", "bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh")])
    = .accepted := by decide +kernel
-- cvt-f32-bf16
example : verdict (ins "cvt" ["f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%bh")])
    = .accepted := by decide +kernel
-- cvt-f32-bf16-rounded: STRICTER: nothing is lost, and the Floating Point Notes make rounding illegal there
example : verdict (ins "cvt" ["rn", "f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- cvt-f64-bf16-rounded: STRICTER: nothing is lost, and the Floating Point Notes make rounding illegal there
example : verdict (ins "cvt" ["rp", "f64", "bf16"] [.atom (.ident "%fd"), .atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- cvt-s16-bf16
example : verdict (ins "cvt" ["rzi", "s16", "bf16"] [.atom (.ident "%sh"), .atom (.ident "%bh")])
    = .accepted := by decide +kernel
-- cvt-bf16-u32
example : verdict (ins "cvt" ["rn", "bf16", "u32"] [.atom (.ident "%bh"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- cvt-bf16-wide-destination (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "bf16", "f32"] [.atom (.ident "%br"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-bf16-wide-source (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- cvt-bf16-int-wide-destination (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rzi", "u16", "bf16"] [.atom (.ident "%r"), .atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- cvt-bf16-int-wide-source (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "bf16", "u16"] [.atom (.ident "%bh"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-bf16-u8
example : verdict (ins "cvt" ["rzi", "u8", "bf16"] [.atom (.ident "%b"), .atom (.ident "%bh")])
    = .accepted := by decide +kernel
-- cvt-bf16-u8-wide (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rzi", "u8", "bf16"] [.atom (.ident "%h"), .atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- cvt-ftz-f32-s32
example : verdict (ins "cvt" ["rn", "ftz", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- cvt-ftz-s32-f32
example : verdict (ins "cvt" ["rzi", "ftz", "s32", "f32"] [.atom (.ident "%s"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-ftz-f32-f32
example : verdict (ins "cvt" ["ftz", "f32", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-ftz-f64-f32
example : verdict (ins "cvt" ["ftz", "f64", "f32"] [.atom (.ident "%fd"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-ftz-f32-f16
example : verdict (ins "cvt" ["ftz", "f32", "f16"] [.atom (.ident "%f"), .atom (.ident "%fh")])
    = .accepted := by decide +kernel
-- cvt-ftz-f32-bf16
example : verdict (ins "cvt" ["ftz", "f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%bh")])
    = .accepted := by decide +kernel
-- cvt-ftz-bf16-f32
example : verdict (ins "cvt" ["rz", "ftz", "bf16", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-ftz-f16-f32
example : verdict (ins "cvt" ["rn", "ftz", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-ftz-f16-f64 (ptxas: Modifier '.ftz' does not apply to this type of convert operation)
example : verdict (ins "cvt" ["rn", "ftz", "f16", "f64"] [.atom (.ident "%fh"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-ftz-s32-f16 (ptxas: Modifier '.ftz' does not apply to this type of convert operation)
example : verdict (ins "cvt" ["rzi", "ftz", "s32", "f16"] [.atom (.ident "%s"), .atom (.ident "%fh")])
    = .invalid := by decide +kernel
-- cvt-ftz-f64-f64 (ptxas: Modifier '.ftz' does not apply to this type of convert operation)
example : verdict (ins "cvt" ["rni", "ftz", "f64", "f64"] [.atom (.ident "%fd"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-rm-ftz-f16-f32
example : verdict (ins "cvt" ["rm", "ftz", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-rp-ftz-f16-f32
example : verdict (ins "cvt" ["rp", "ftz", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-rp-ftz-sat-f16-f32
example : verdict (ins "cvt" ["rp", "ftz", "sat", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-rm-ftz-sat-f16-f32
example : verdict (ins "cvt" ["rm", "ftz", "sat", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-sat-s32-f32
example : verdict (ins "cvt" ["rzi", "sat", "s32", "f32"] [.atom (.ident "%s"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-sat-s16-bf16 (ptxas: Illegal modifier '.sat' for instruction 'cvt')
example : verdict (ins "cvt" ["rzi", "sat", "s16", "bf16"] [.atom (.ident "%sh"), .atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- cvt-sat-bf16-f32 (ptxas: Illegal modifier '.sat' for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "sat", "bf16", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-sat-f32-bf16 (ptxas: Illegal modifier '.sat' for instruction 'cvt')
example : verdict (ins "cvt" ["sat", "f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- cvt-sat-f16-f32
example : verdict (ins "cvt" ["rn", "sat", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-sat-f32-f32
example : verdict (ins "cvt" ["sat", "f32", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-sat-f64-f64
example : verdict (ins "cvt" ["sat", "f64", "f64"] [.atom (.ident "%fd"), .atom (.ident "%fd")])
    = .accepted := by decide +kernel
-- cvt-sat-f16-u8
example : verdict (ins "cvt" ["rn", "sat", "f16", "u8"] [.atom (.ident "%fh"), .atom (.ident "%b")])
    = .accepted := by decide +kernel
-- cvt-ftz-sat-f32-f64
example : verdict (ins "cvt" ["rz", "ftz", "sat", "f32", "f64"] [.atom (.ident "%f"), .atom (.ident "%fd")])
    = .accepted := by decide +kernel
-- cvt-float-modifier-after-types: STRICTER: the syntax has the rounding modifier before the types
example : verdict (ins "cvt" ["f32", "s32", "rn"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-float-rounding-after-ftz: STRICTER: the syntax has the rounding modifier first
example : verdict (ins "cvt" ["ftz", "rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-float-ftz-after-sat: STRICTER: the syntax has .ftz before .sat
example : verdict (ins "cvt" ["rn", "sat", "ftz", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-float-rounding-twice (ptxas: Multiple rounding modifiers specified)
example : verdict (ins "cvt" ["rn", "rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-float-ftz-twice (ptxas: Duplicate .ftz modifier)
example : verdict (ins "cvt" ["rn", "ftz", "ftz", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-float-sat-twice: STRICTER: the syntax has .sat once
example : verdict (ins "cvt" ["rzi", "sat", "sat", "f16", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh")])
    = .invalid := by decide +kernel
-- cvt-pred-modifier: STRICTER: the syntax has no such modifier
example : verdict (ins "cvt" ["rn", "pred", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1)
example : verdict (ins "cvt" ["u32", "u32"] [.atom (.ident "%r"), .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- cvt-float-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1)
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- cvt-function: STRICTER: a function name is an operand of `call` and `mov` (6.4.4)
example : verdict (ins "cvt" ["rzi", "u16", "bf16"] [.atom (.ident "%h"), .atom (.ident "nop")])
    = .invalid := by decide +kernel
-- cvt-kernel (ptxas: )
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "k")])
    = .invalid := by decide +kernel
-- cvt-kernel-bf16: STRICTER: the name of a kernel is an operand of `mov` (6.4.4)
example : verdict (ins "cvt" ["rzi", "u16", "bf16"] [.atom (.ident "%h"), .atom (.ident "k")])
    = .invalid := by decide +kernel
-- cvt-single-constant-f64: STRICTER: a single-precision constant keeps its 32 bits (4.5.2)
example : verdict (ins "cvt" ["rzi", "s32", "f64"] [.atom (.ident "%s"), .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- cvt-float-special-register (ptxas: Special register argument not allowed for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f32", "u32"] [.atom (.ident "%f"), .atom (.ident "%tid" (some 0))])
    = .invalid := by decide +kernel
-- cvt-float-special-register-laneid (ptxas: Special register argument not allowed for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f64", "u32"] [.atom (.ident "%fd"), .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- cvt-float-bucket (ptxas: Result discard mode is not allowed for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.bucket), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-float-constant
example : verdict (ins "cvt" ["rzi", "s32", "f32"] [.atom (.ident "%s"), .atom (.imm (.f32Bits 0x3fc00000))])
    = .accepted := by decide +kernel
-- cvt-float-double-constant
example : verdict (ins "cvt" ["rzi", "s32", "f32"] [.atom (.ident "%s"), .atom (.imm (.f64Bits 0x3ff8000000000000))])
    = .accepted := by decide +kernel
-- cvt-float-decimal-constant
example : verdict (ins "cvt" ["rn", "f16", "f32"] [.atom (.ident "%fh"), .atom (.imm (.float 0.1))])
    = .accepted := by decide +kernel
-- cvt-float-integer-constant-source (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rzi", "s32", "f32"] [.atom (.ident "%s"), .atom (.imm (.int 5))])
    = .invalid := by decide +kernel
-- cvt-integer-constant-to-float
example : verdict (ins "cvt" ["rn", "f32", "u8"] [.atom (.ident "%f"), .atom (.imm (.int 300))])
    = .accepted := by decide +kernel
-- cvt-f16-constant (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["f32", "f16"] [.atom (.ident "%f"), .atom (.imm (.f32Bits 0x00003c00))])
    = .invalid := by decide +kernel
-- cvt-f16-decimal-constant (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["f32", "f16"] [.atom (.ident "%f"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- cvt-f16-integer-constant (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["f32", "f16"] [.atom (.ident "%f"), .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- cvt-f16-double-constant (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rzi", "s32", "f16"] [.atom (.ident "%s"), .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .invalid := by decide +kernel
-- cvt-bf16-decimal-constant (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["f32", "bf16"] [.atom (.ident "%f"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- cvt-float-wide-destination
example : verdict (ins "cvt" ["rn", "f16", "f32"] [.atom (.ident "%br"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-float-wider-float-destination (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f16", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-float-wide-source
example : verdict (ins "cvt" ["f32", "f16"] [.atom (.ident "%f"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- cvt-float-int-wide-destination
example : verdict (ins "cvt" ["rzi", "s8", "f32"] [.atom (.ident "%r"), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-float-int-wide-source
example : verdict (ins "cvt" ["rn", "f32", "s8"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- cvt-float-bits
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%br"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- cvt-nvcc-f32-u32
example : verdict (ins "cvt" ["rn", "f32", "u32"] [.atom (.ident "%br"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- cvt-nvcc-f32-s32
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- cvt-nvcc-f16-f32
example : verdict (ins "cvt" ["rn", "f16", "f32"] [.atom (.ident "%bh"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- cvt-nvcc-f32-f16
example : verdict (ins "cvt" ["f32", "f16"] [.atom (.ident "%br"), .atom (.ident "%bh")])
    = .accepted := by decide +kernel
-- cvt-nvcc-sat-f32-f32
example : verdict (ins "cvt" ["sat", "f32", "f32"] [.atom (.ident "%br"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- cvt-float-float-source-register (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-float-component-source
example : verdict (ins "cvt" ["f64", "f32"] [.atom (.ident "%fd"), .atom (.ident "%vf" (some 2))])
    = .accepted := by decide +kernel
-- cvt-float-component-destination
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%vf" (some 1)), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- cvt-float-guard
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")] (gd "%p"))
    = .accepted := by decide +kernel
-- cvt-float-guard-component: PART: a guarded write to a component of a vector register (D1)
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%vf" (some 1)), .atom (.ident "%s")] (gd "%p"))
    = .undefined := by decide +kernel
-- cvt-float-guard-first-component: PART: a guarded write to a component of a vector register (D1)
example : verdict (ins "cvt" ["rzi", "u32", "f32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%f")] (gd "%p"))
    = .undefined := by decide +kernel
-- cvt-float-sat-component: PART: `.sat` to a floating-point type with a component of a vector register as destination (D2)
example : verdict (ins "cvt" ["sat", "f32", "f32"] [.atom (.ident "%vf" (some 3)), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-float-to-int-sat-component
example : verdict (ins "cvt" ["rzi", "sat", "u32", "f32"] [.atom (.ident "%v" (some 1)), .atom (.ident "%f")])
    = .accepted := by decide +kernel
-- cvt-float-b128-destination
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%q"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- cvt-float-to-int-b128-destination
example : verdict (ins "cvt" ["rzi", "u64", "f64"] [.atom (.ident "%q"), .atom (.ident "%fd")])
    = .accepted := by decide +kernel
-- cvt-float-to-s64-b128-destination
example : verdict (ins "cvt" ["rzi", "s64", "f64"] [.atom (.ident "%q"), .atom (.ident "%fd")])
    = .accepted := by decide +kernel
-- cvt-float-to-s32-b128-destination: PART: a 128-bit register as destination of a signed integer type of less than 64 bits (D3)
example : verdict (ins "cvt" ["rzi", "s32", "f32"] [.atom (.ident "%q"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-float-b128-source
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%q")])
    = .accepted := by decide +kernel
-- cvt-ftz-b128-source
example : verdict (ins "cvt" ["rzi", "ftz", "s32", "f32"] [.atom (.ident "%s"), .atom (.ident "%q")])
    = .accepted := by decide +kernel
-- cvt-ftz-b128-source-f64 (ptxas: Arguments mismatch for instruction 'mov')
example : verdict (ins "cvt" ["ftz", "f64", "f32"] [.atom (.ident "%fd"), .atom (.ident "%q")])
    = .invalid := by decide +kernel
-- cvt-ftz-b128-source-s64 (ptxas: Arguments mismatch for instruction 'mov')
example : verdict (ins "cvt" ["rzi", "ftz", "s64", "f32"] [.atom (.ident "%d"), .atom (.ident "%q")])
    = .invalid := by decide +kernel
-- cvt-ftz-b128-destination-f32-f64 (ptxas: Arguments mismatch for instruction 'mov')
example : verdict (ins "cvt" ["rn", "ftz", "f32", "f64"] [.atom (.ident "%q"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-ftz-f32-f64-wide-destination (ptxas: Arguments mismatch for instruction 'mov')
example : verdict (ins "cvt" ["rz", "ftz", "f32", "f64"] [.atom (.ident "%bd"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-ftz-f32-f64-rn-wide-destination
example : verdict (ins "cvt" ["rn", "ftz", "f32", "f64"] [.atom (.ident "%bd"), .atom (.ident "%fd")])
    = .accepted := by decide +kernel
-- cvt-f32-f64-wide-destination
example : verdict (ins "cvt" ["rz", "f32", "f64"] [.atom (.ident "%bd"), .atom (.ident "%fd")])
    = .accepted := by decide +kernel
-- cvt-float-one-operand (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-float-vector (ptxas: Vector operand is not allowed for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%vf"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-relu-f16-f32: PART: a form of the lines from the third on, left for a later unit
example : verdict (ins "cvt" ["rn", "relu", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-satfinite-bf16-f32: PART: a form of the lines from the third on, left for a later unit
example : verdict (ins "cvt" ["rz", "satfinite", "bf16", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-relu-f32-f64 (ptxas: Unexpected instruction types specified for 'cvt')
example : verdict (ins "cvt" ["rn", "relu", "f32", "f64"] [.atom (.ident "%f"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-relu-no-source (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "relu", "f16", "f32"] [.atom (.ident "%fh")])
    = .invalid := by decide +kernel
-- cvt-relu-three-operands (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "relu", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-relu-unrounded (ptxas: Rounding modifier required for instruction 'cvt')
example : verdict (ins "cvt" ["relu", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-relu-ftz (ptxas: Illegal modifier '.ftz' for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "ftz", "relu", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-relu-twice: STRICTER: the syntax has .relu once
example : verdict (ins "cvt" ["rn", "relu", "relu", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f16x2-f32-one-source (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "f16x2", "f32"] [.atom (.ident "%hx"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f16x2-f32-rs (on sm_100a): PART: a form of the lines from the third on, left for a later unit
example : verdict (ins "cvt" ["rs", "f16x2", "f32"] [.atom (.ident "%br"), .atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%br")])
    = .undefined := by decide +kernel
-- cvt-f16x2-f32-sat (ptxas: Illegal modifier '.sat' for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "sat", "f16x2", "f32"] [.atom (.ident "%hx"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f16x2-f32-unrounded (ptxas: Rounding modifier required for instruction 'cvt')
example : verdict (ins "cvt" ["f16x2", "f32"] [.atom (.ident "%hx"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-tf32-f32-two-sources (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rna", "tf32", "f32"] [.atom (.ident "%br"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-tf32-f32-unrounded (ptxas: Rounding modifier required for instruction 'cvt')
example : verdict (ins "cvt" ["tf32", "f32"] [.atom (.ident "%br"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-tf32-f16 (ptxas: Unexpected instruction types specified for 'cvt')
example : verdict (ins "cvt" ["rna", "tf32", "f16"] [.atom (.ident "%br"), .atom (.ident "%fh")])
    = .invalid := by decide +kernel
-- cvt-e4m3x4-f32-list (on sm_100a): PART: a form of the lines from the third on, left for a later unit
example : verdict (ins "cvt" ["rs", "satfinite", "e4m3x4", "f32"] [.atom (.ident "%br"), .braces [(.ident "%f"), (.ident "%f"), (.ident "%f"), (.ident "%f")], .atom (.ident "%br")])
    = .undefined := by decide +kernel
-- cvt-e4m3x2-f32-without-satfinite (ptxas: '.satfinite' modifier required for instruction 'cvt' with destination type '.e4m3x2')
example : verdict (ins "cvt" ["rn", "e4m3x2", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-tf32-rna-relu (ptxas: Modifier '.relu' cannot be combined with modifier '.rna')
example : verdict (ins "cvt" ["rna", "relu", "tf32", "f32"] [.atom (.ident "%br"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-relu-rp (ptxas: Illegal rounding modifier for instruction 'cvt')
example : verdict (ins "cvt" ["rp", "relu", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-f16x2-f32-rs-constant-rbits (on sm_100a) (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rs", "f16x2", "f32"] [.atom (.ident "%br"), .atom (.ident "%f"), .atom (.ident "%f"), .atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- cvt-f16x2-f32-satfinite-scale (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "satfinite", "f16x2", "f32"] [.atom (.ident "%hx"), .atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- cvt-e4m3x2-f32-scale-without-scaled (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rn", "satfinite", "e4m3x2", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%b")])
    = .invalid := by decide +kernel
-- cvt-e4m3x4-f32-no-list (on sm_100a) (ptxas: Arguments mismatch for instruction 'cvt')
example : verdict (ins "cvt" ["rs", "satfinite", "e4m3x4", "f32"] [.atom (.ident "%br"), .atom (.ident "%f"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- cvt-satfinite-f16-f64 (ptxas: Unexpected instruction types specified for 'cvt')
example : verdict (ins "cvt" ["rn", "satfinite", "f16", "f64"] [.atom (.ident "%fh"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-tf32-f32: PART: a form of the lines from the third on, left for a later unit
example : verdict (ins "cvt" ["rna", "tf32", "f32"] [.atom (.ident "%br"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-f16x2-f32: PART: a form of the lines from the third on, left for a later unit
example : verdict (ins "cvt" ["rn", "f16x2", "f32"] [.atom (.ident "%hx"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-e4m3x2-f32: PART: a form of the lines from the third on, left for a later unit
example : verdict (ins "cvt" ["rn", "satfinite", "e4m3x2", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .undefined := by decide +kernel

/-! ### The types are features -/

example : PTX.Instructions.Cvt.features ⟨u64, u32, false, .bucket, .bucket⟩
    = u64.feature?.toList ++ u32.feature?.toList := by decide +kernel

/-! ### What the conversion gives

Table 15: sign extension from a signed type, zero extension from an unsigned one, the low
bits for a narrower type, and the same bits between types of one size. -/

open PTX.Instructions.Cvt in
example : [(convert u64 u32 false 0xf0f0f0f0#32).toNat,
    (convert s64 u32 false 0xf0f0f0f0#32).toNat,
    (convert u64 s32 false 0xf0f0f0f0#32).toNat,
    (convert s64 s32 false 0xf0f0f0f0#32).toNat]
    = [0xf0f0f0f0, 0xf0f0f0f0, 0xfffffffff0f0f0f0, 0xfffffffff0f0f0f0] := by
  decide +kernel
open PTX.Instructions.Cvt in
example : [(convert u8 u32 false 0x8000ff80#32).toNat,
    (convert s8 s64 false 0x1234567890abcdef#64).toNat,
    (convert u16 s32 false 0xffffffff#32).toNat,
    (convert s16 u64 false 0x1234567890abcdef#64).toNat]
    = [0x80, 0xef, 0xffff, 0xcdef] := by decide +kernel
open PTX.Instructions.Cvt in
example : [(convert u32 s32 false 0xffffffff#32).toNat,
    (convert s32 u32 false 0xffffffff#32).toNat,
    (convert s8 u8 false 0x80#8).toNat,
    (convert u64 u64 false 5#64).toNat]
    = [0xffffffff, 0xffffffff, 0x80, 5] := by decide +kernel
-- `.sat`: the number the source is, limited to the range of the destination type.
open PTX.Instructions.Cvt in
example : [(convert u32 u64 true 0x1234567890abcdef#64).toNat,
    (convert u32 s64 true 0xfffffffffffffff0#64).toNat,
    (convert s32 u64 true 0x1234567890abcdef#64).toNat,
    (convert s32 s64 true 0xfffffffffffffff0#64).toNat]
    = [0xffffffff, 0, 0x7fffffff, 0xfffffff0] := by decide +kernel
open PTX.Instructions.Cvt in
example : [(convert u32 s32 true 0xffffffff#32).toNat,
    (convert s32 u32 true 0x8000ff80#32).toNat,
    (convert u16 u64 true 0x1234567890abcdef#64).toNat,
    (convert s16 s64 true 0x1234567890abcdef#64).toNat]
    = [0, 0x7fffffff, 0xffff, 0x7fff] := by decide +kernel
open PTX.Instructions.Cvt in
example : [(convert s8 u32 true 0x8000ff80#32).toNat,
    (convert s8 s32 true 0x8000ff80#32).toNat,
    (convert u8 s16 true 0xfff0#16).toNat,
    (convert s64 u64 true 0xfffffffffffffff0#64).toNat]
    = [0x7f, 0x80, 0, 0x7fffffffffffffff] := by decide +kernel


/-! ### With a floating-point type: what the conversion gives

The rules of the Integer and Floating Point Notes, on the values the recorded tables
(`Tests/Instructions/Cvt*Vectors.lean`) do not show by name. -/

section FloatValues
open PTX.Instructions.Cvt

/-- The form with these types and modifiers, its operands left out. -/
def ff (d a : DataType) (rnd : Rounding) (ftz sat : Bool := false) : FloatForm :=
  ⟨d, a, rnd, ftz, sat, .bucket, .bucket⟩

-- A NaN to an integer: zero, or `1 << (BitWidth(dst) - 1)` where the source is `.f64` or the
-- destination `.s64` or `.u64`.
example : [(intResult (ff s32 f32 (.int .rzi)) 0x7fc00000#32).toNat,
    (intResult (ff s64 f32 (.int .rzi)) 0x7fc00000#32).toNat,
    (intResult (ff u64 f16 (.int .rni)) 0x7e00#16).toNat,
    (intResult (ff u8 f64 (.int .rmi)) 0x7ff8000000000000#64).toNat,
    (intResult (ff s16 f64 (.int .rpi)) 0xfff0000000000001#64).toNat]
    = [0, 0x8000000000000000, 0x8000000000000000, 0x80, 0x8000] := by decide +kernel
-- Clamped to the range by default; infinities to its ends; negative numbers to 0 for an
-- unsigned type; `.sat` changes nothing.
example : [(intResult (ff s32 f32 (.int .rzi)) 0x4f800000#32).toNat,
    (intResult (ff s32 f32 (.int .rzi)) 0xff800000#32).toNat,
    (intResult (ff u32 f32 (.int .rpi)) 0xbf400000#32).toNat,
    (intResult (ff u32 f32 (.int .rmi)) 0xbf400000#32).toNat,
    (intResult (ff u32 f32 (.int .rmi) false true) 0xbf400000#32).toNat]
    = [0x7fffffff, 0x80000000, 0, 0, 0] := by decide +kernel
-- The four modes at 2.5 and -2.5: to even, toward zero, down, up.
example : [IntRounding.rni, .rzi, .rmi, .rpi].map (fun m =>
      ((intResult (ff s32 f32 (.int m)) 0x40200000#32).toInt,
       (intResult (ff s32 f32 (.int m)) 0xc0200000#32).toInt))
    = [(2, -2), (2, -2), (2, -3), (3, -2)] := by decide +kernel
-- `.ftz`: a subnormal `.f32` source is a zero; `.rpi` of the smallest one is 1 without it.
example : [(intResult (ff s32 f32 (.int .rpi)) 0x00000001#32).toNat,
    (intResult (ff s32 f32 (.int .rpi) true) 0x00000001#32).toNat] = [1, 0] := by decide +kernel
-- The narrowing to `.f16` at the overflow: the tie above the largest number is an infinity
-- to nearest, the largest number toward zero; the smallest subnormal number at a tie.
example : [value (ff f16 f32 (.float .rn)) 0x477ff000#32, value (ff f16 f32 (.float .rz)) 0x477ff000#32,
    value (ff f16 f32 (.float .rn)) 0x33000000#32, value (ff f16 f32 (.float .rn)) 0x33000001#32]
    = [.inf false, .finite 65504, .zero false, .finite (1 / 16777216)] := by decide +kernel
-- An `.f64` just above a tie of `.f16` that rounds to the tie in `.f32`: rounded once, it
-- goes up; rounded twice it would go to even, down.
example : value (ff f16 f64 (.float .rn)) 0x3ff0020000000001#64 = .finite (1025 / 1024) := by
  decide +kernel
-- Rounding to an integer in the format keeps the sign of a zero; `.sat` gives `+0` for a NaN
-- and for `-0`, and 1 above it.
example : [value (ff f32 f32 (.int .rni)) 0xbe800000#32, value (ff f32 f32 (.int .rpi)) 0xbf400000#32,
    value (ff f32 f32 .none false true) 0x7fc00000#32, value (ff f32 f32 .none false true) 0x80000000#32,
    value (ff f16 f32 (.float .rn) false true) 0x40000000#32]
    = [.zero true, .zero true, .zero false, .zero false, .finite 1] := by decide +kernel
-- An integer to a floating-point type: zero is `+0`; `.u64` all ones to `.f16` overflows in
-- every mode but toward zero and down.
example : [value (ff f32 s32 (.float .rm)) 0#32, value (ff f16 u64 (.float .rn)) 0xffffffffffffffff#64,
    value (ff f16 u64 (.float .rz)) 0xffffffffffffffff#64,
    value (ff f32 s64 (.float .rn)) 0x8000000000000000#64]
    = [.zero false, .inf false, .finite 65504, .finite (-9223372036854775808)] := by decide +kernel
-- `.ftz` on an `.f32` result and source: `.f32.bf16` of a subnormal `.bf16` number is
-- flushed, `.f32.f16` of a subnormal `.f16` number is not (it is a normal `.f32` number).
example : [value (ff f32 bf16 .none true) 0x0001#16, value (ff f32 f16 .none true) 0x0001#16]
    = [.zero false, .finite (1 / 16777216)] := by decide +kernel

end FloatValues

-- The features: `.bf16` from `.f32` (PTX 7.0, `sm_80`), `.f32` from `.bf16` (7.1, `sm_80`;
-- with `.ftz` 7.8, `sm_90`), the other pairs with `.bf16` (7.8, `sm_90`), and `.f64`.
open PTX.Instructions.Cvt in
example : [featuresFloat ⟨bf16, f32, .float .rn, false, false, .bucket, .bucket⟩,
    featuresFloat ⟨f32, bf16, .none, true, false, .bucket, .bucket⟩,
    featuresFloat ⟨s8, bf16, .int .rni, false, false, .bucket, .bucket⟩,
    featuresFloat ⟨f16, f32, .float .rn, false, false, .bucket, .bucket⟩]
    = [bf16.feature?.toList ++ f32.feature?.toList ++ [bf16FromF32Feature],
       f32.feature?.toList ++ bf16.feature?.toList ++ [f32FromBf16Feature, ftzBf16Feature],
       s8.feature?.toList ++ bf16.feature?.toList ++ [bf16Feature],
       f16.feature?.toList ++ f32.feature?.toList] := by decide +kernel

/-! ### Kernels

One thread, as in `scripts/probes/cvt.py`, under the same names. The registers are `%r`
(`.u32`), `%big` and `%negd` (`.u64`), `%neg` (`.s32`), `%h` (`.u16`) and the vector `%v`
(`.v4 .u32`), in this order. Every kernel begins with

```
0  mov.u64 %big, 0x1234567890abcdef
1  mov.u64 %negd, 0xfffffffffffffff0
2  mov.s32 %neg, -1
3  mov.u16 %h, 0x80f0
4  mov.u32 %r, 0x8000ff80
5  mov.u32 %v.x, 0x11111111
6  mov.u32 %v.y, 0x22222222
7  mov.u32 %v.z, 0x33333333
8  mov.u32 %v.w, 0x44444444
```
-/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u32 "%r", reg u64 "%big", reg u64 "%negd", reg s32 "%neg", reg u16 "%h", vreg 4 "%v",
   reg b32 "%fb", reg b128 "%fq"]

def prologue : List Stmt :=
  [ins "mov" ["u64"] [r "%big", n 0x1234567890abcdef],
   ins "mov" ["u64"] [r "%negd", n 0xfffffffffffffff0],
   ins "mov" ["s32"] [r "%neg", neg 1], ins "mov" ["u16"] [r "%h", n 0x80f0],
   ins "mov" ["u32"] [r "%r", n 0x8000ff80],
   ins "mov" ["u32"] [.atom (.ident "%v" (some 0)), n 0x11111111],
   ins "mov" ["u32"] [.atom (.ident "%v" (some 1)), n 0x22222222],
   ins "mov" ["u32"] [.atom (.ident "%v" (some 2)), n 0x33333333],
   ins "mov" ["u32"] [.atom (.ident "%v" (some 3)), n 0x44444444]]

/-- The kernel with this instruction after the prologue, run by one thread: the state, or
why it stopped. -/
def run (i : Stmt) : Option (Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ [i, ret])])).toOption.bind
    fun m => (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m (List.replicate (prologue.length + 1) ⟨0, 0⟩) ⟨M, []⟩

/-- `%r`, `%big` and the vector `%v` (its components from `.w` down to `.x`) at the end. -/
def results (i : Stmt) : Option (List (Option Nat)) :=
  (run i).bind fun r => r.toOption.map fun s =>
    let th := s.machine.thread? ⟨0, 0⟩
    [th.bind fun th => (th.readReg ⟨0, ⟨u32, 1⟩⟩).map BitVec.toNat,
     th.bind fun th => (th.readReg ⟨1, ⟨u64, 1⟩⟩).map BitVec.toNat,
     th.bind fun th => (th.readReg ⟨5, ⟨u32, 4⟩⟩).map BitVec.toNat]

/-- `%r` at the end. -/
def r32 (i : Stmt) : Option Nat := (results i).bind fun l => (l[0]?).join
/-- `%big` at the end. -/
def r64 (i : Stmt) : Option Nat := (results i).bind fun l => (l[1]?).join
/-- `%v` at the end. -/
def rv (i : Stmt) : Option Nat := (results i).bind fun l => (l[2]?).join

def vx (i : Fin 4) : Operand := .atom (.ident "%v" (some i))

/-- The vector as it is after the prologue. -/
def v0 : Nat := 0x44444444333333332222222211111111

-- `r: sat.u32.u64`: the destination is written, and nothing else.
example : results (ins "cvt" ["sat", "u32", "u64"] [r "%r", r "%big"])
    = some [some 0xffffffff, some 0x1234567890abcdef, some v0] := by decide +kernel
-- `r: sat.u32.s64`, `r: sat.s32.u64`, `r: sat.s32.s64`
example : [ins "cvt" ["sat", "u32", "s64"] [r "%r", r "%negd"],
      ins "cvt" ["sat", "s32", "u64"] [r "%r", r "%big"],
      ins "cvt" ["sat", "s32", "s64"] [r "%r", r "%negd"]].map r32
    = [some 0, some 0x7fffffff, some 0xfffffff0] := by decide +kernel
-- `r: sat.u32.s32`, `r: sat.s32.u32`, `r: sat.u16.u64`, `r: sat.s16.s64`, `r: sat.s8.u32`
example : [ins "cvt" ["sat", "u32", "s32"] [r "%r", r "%neg"],
      ins "cvt" ["sat", "s32", "u32"] [r "%r", r "%r"],
      ins "cvt" ["sat", "u16", "u64"] [r "%r", r "%big"],
      ins "cvt" ["sat", "s16", "s64"] [r "%r", r "%big"],
      ins "cvt" ["sat", "s8", "u32"] [r "%r", r "%r"]].map r32
    = [some 0, some 0x7fffffff, some 0xffff, some 0x7fff, some 0x7f] := by decide +kernel
-- `r: s8.s16 wide`: a source register wider than the type is chopped, and the result is
-- extended by its sign to the width of the destination register: `0x8000ff80` as `.s16`
-- is `0xff80`, as `.s8` it is `0x80`, and in 32 bits `0xffffff80`.
example : r32 (ins "cvt" ["s8", "s16"] [r "%r", r "%r"]) = some 0xffffff80 := by
  decide +kernel
-- `d: u64.s32`, `d: s64.u32`, `d: s64.s32` (with `%r` = `0x8000ff80` here)
example : [ins "cvt" ["u64", "s32"] [r "%big", r "%r"],
      ins "cvt" ["s64", "u32"] [r "%big", r "%r"],
      ins "cvt" ["s64", "s32"] [r "%big", r "%r"]].map r64
    = [some 0xffffffff8000ff80, some 0x8000ff80, some 0xffffffff8000ff80] := by decide +kernel
-- `d: s16.s16 wide`, `d: u16.s16 wide` (with `%h` = `0x80f0` here): the extension goes by
-- the destination type.
example : [ins "cvt" ["s16", "s16"] [r "%big", r "%h"],
      ins "cvt" ["u16", "s16"] [r "%big", r "%h"]].map r64
    = [some 0xffffffffffff80f0, some 0x80f0] := by decide +kernel
-- `d: u64.u32 %laneid`, `d: s64.s32 %lanemask_ge`, `d: u64.u8 %lanemask_ge`,
-- `d: u64.u32 %tid.x`: a special register is a source. Thread 0 is lane 0.
example : [ins "cvt" ["u64", "u32"] [r "%big", r "%laneid"],
      ins "cvt" ["s64", "s32"] [r "%big", r "%lanemask_ge"],
      ins "cvt" ["u64", "u8"] [r "%big", r "%lanemask_ge"],
      ins "cvt" ["u64", "u32"] [r "%big", .atom (.ident "%tid" (some 0))]].map r64
    = [some 0, some 0xffffffffffffffff, some 0xff, some 0] := by decide +kernel
-- `v: s8.u8`, `v: u32.u64`, `v: s16.u16`: a component of a vector register as destination.
example : [ins "cvt" ["s8", "u8"] [vx 1, r "%h"], ins "cvt" ["u32", "u64"] [vx 1, r "%big"],
      ins "cvt" ["s16", "u16"] [vx 3, r "%h"]].map rv
    = [some 0x4444444433333333fffffff011111111, some 0x444444443333333390abcdef11111111,
       some 0xffff80f0333333332222222211111111] := by decide +kernel
-- `v: source`: and as source.
example : r64 (ins "cvt" ["u64", "u32"] [r "%big", vx 2]) = some 0x33333333 := by
  decide +kernel

-- `r: rzi.s8.f32 wide`: -7.5 to `.s8` is -7, extended by its sign to the 32 bits of `%r`.
example : r32 (ins "cvt" ["rzi", "s8", "f32"] [r "%r", .atom (.imm (.f32Bits 0xc0f00000))])
    = some 0xfffffff9 := by decide +kernel
-- `v: rzi.u32.f32`, `v: rzi.sat.u32.f32`: 2^32 into a component, clamped with `.sat` and
-- without it, as the device does.
example : [ins "cvt" ["rzi", "u32", "f32"] [vx 1, .atom (.imm (.f32Bits 0x4f800000))],
      ins "cvt" ["rzi", "sat", "u32", "f32"] [vx 1, .atom (.imm (.f32Bits 0x4f800000))]].map rv
    = [some 0x4444444433333333ffffffff11111111, some 0x4444444433333333ffffffff11111111] := by
  decide +kernel
-- `d: rni.s64.f64`: a decimal constant, the nearest double, rounded to an integer.
example : r64 (ins "cvt" ["rni", "s64", "f64"] [r "%big", .atom (.imm (.float (-5/2)))])
    = some 0xfffffffffffffffe := by decide +kernel

/-! ### D23: the sources the model refuses, and their neighbours

`cvt.rp.ftz{.sat}.f16.f32` of a positive subnormal number and `cvt.rm.ftz.f16.f32` of a
negative one stop the program (`Cvt.refused`): the device does not flush them. Their
neighbours are defined as the section says: a subnormal number of the other sign, the
smallest normal number, and both zeros. `%fb` is a `.b32` register; an `.f16` result in it is
extended by zeros. -/

/-- The program stopped. -/
def stopped (i : Stmt) : Bool :=
  match run i with
  | some (.error _) => true
  | _               => false

/-- `%fb` at the end. -/
def rfb (i : Stmt) : Option Nat :=
  (run i).bind fun r => r.toOption.bind fun s =>
    (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨6, ⟨b32, 1⟩⟩).map BitVec.toNat

def h16 (mods : List String) (bits : BitVec 32) : Stmt :=
  ins "cvt" (mods ++ ["f16", "f32"]) [r "%fb", .atom (.imm (.f32Bits bits))]

-- Refused: a positive subnormal source under `.rp`, with `.sat` and without; a negative one
-- under `.rm`.
example : [h16 ["rp", "ftz"] 0x00000001, h16 ["rp", "ftz"] 0x007fffff,
      h16 ["rp", "ftz", "sat"] 0x007fffff, h16 ["rm", "ftz"] 0x80000001,
      h16 ["rm", "ftz"] 0x807fffff].map stopped = [true, true, true, true, true] := by
  decide +kernel
-- Defined: a negative subnormal source under `.rp` is `-0`, a positive one under `.rm` `+0`,
-- and under `.rm` with `.sat` a negative one is `+0`.
example : [h16 ["rp", "ftz"] 0x80000001, h16 ["rm", "ftz"] 0x00000001,
      h16 ["rm", "ftz", "sat"] 0x80000001, h16 ["rp", "ftz", "sat"] 0x80000001].map rfb
    = [some 0x8000, some 0, some 0, some 0] := by decide +kernel
-- Defined: the smallest normal number rounds up to the smallest subnormal `.f16` number and
-- down to a zero; both zeros are themselves; `.rn` and `.rz` flush as the section says.
example : [h16 ["rp", "ftz"] 0x00800000, h16 ["rm", "ftz"] 0x80800000,
      h16 ["rm", "ftz"] 0x00800000, h16 ["rp", "ftz"] 0x00000000, h16 ["rp", "ftz"] 0x80000000,
      h16 ["rm", "ftz"] 0x80000000, h16 ["rn", "ftz"] 0x00000001, h16 ["rz", "ftz"] 0x80000001].map
      rfb
    = [some 0x0001, some 0x8001, some 0, some 0, some 0x8000, some 0x8000, some 0, some 0x8000] := by
  decide +kernel

/-! ### The forms compiled kernels use, as `nvcc -ptx` writes them -/

-- `cvt.sat.f32.f32` (the library's `expf`) in `.b32` registers: 1.5 is 1, -0.5 and `-0`
-- are `+0`, a NaN is `+0`, minus infinity `+0`, infinity 1.
example : [0x3fc00000#32, 0xbf000000, 0x80000000, 0xffc00000, 0xff800000, 0x7f800000, 0x3e800000].map
      (fun x => rfb (ins "cvt" ["sat", "f32", "f32"] [r "%fb", .atom (.imm (.f32Bits x))]))
    = [some 0x3f800000, some 0, some 0, some 0, some 0, some 0x3f800000, some 0x3e800000] := by
  decide +kernel
-- `cvt.rn.f32.u32 %fb, %r` with `%r` = `0x8000ff80`, and `cvt.f32.f16` of the `.f16` in `%fb`
-- after `cvt.rn.f16.f32`.
example : rfb (ins "cvt" ["rn", "f32", "u32"] [r "%fb", r "%r"]) = some 0x4f000100 := by
  decide +kernel

-- `.b128` destinations: an `.f32` result and an unsigned one extended by zeros, an `.s64` one
-- by its sign, to 128 bits, as the section says and the device does; `.s32` is refused (D3).
def rfq (i : Stmt) : Option Nat :=
  (run i).bind fun r => r.toOption.bind fun s =>
    (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨7, ⟨b128, 1⟩⟩).map BitVec.toNat

example : [ins "cvt" ["rn", "f32", "s32"] [r "%fq", r "%neg"],
      ins "cvt" ["rzi", "u32", "f32"] [r "%fq", .atom (.imm (.f32Bits 0x40200000))],
      ins "cvt" ["rzi", "s64", "f64"] [r "%fq", .atom (.imm (.f64Bits 0xc004000000000000))]].map rfq
    = [some 0xbf800000, some 2, some 0xfffffffffffffffffffffffffffffffe] := by decide +kernel
example : verdict (ins "cvt" ["rzi", "s32", "f32"] [.atom (.ident "%q"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
end PTX.Tests.Instructions.Cvt
