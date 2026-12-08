module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `div`

What the decoder of `PTXLean/Instructions/DivFloat.lean` says, with one example for each
probe on floating-point `div` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them; the probes `divint-float`,
`divint-float-full`, `divint-float-approx`, `divint-double` and `divint-float-no-rounding`
have theirs in `Tests/Instructions/DivInt.lean`); which `div` is which; when the forms are
available; what the rounded forms compute and which results the approximate forms allow;
and a kernel in which the oracle chooses the approximate result. What an RTX 5090 gives is
in `Tests/Instructions/DivFloatVectors.lean`, which `scripts/probes/div-float-vectors.py`
writes.
-/

namespace PTX.Tests.Instructions.DivFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- divf-approx
example : verdict (ins "div" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-approx-ftz
example : verdict (ins "div" ["approx", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-full
example : verdict (ins "div" ["full", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-full-ftz
example : verdict (ins "div" ["full", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rn
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rz
example : verdict (ins "div" ["rz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rm
example : verdict (ins "div" ["rm", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rp
example : verdict (ins "div" ["rp", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rn-ftz
example : verdict (ins "div" ["rn", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rz-ftz
example : verdict (ins "div" ["rz", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rm-ftz
example : verdict (ins "div" ["rm", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rp-ftz
example : verdict (ins "div" ["rp", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-f64-rn
example : verdict (ins "div" ["rn", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- divf-f64-rz
example : verdict (ins "div" ["rz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- divf-f64-rm
example : verdict (ins "div" ["rm", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- divf-f64-rp
example : verdict (ins "div" ["rp", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- divf-f64-ftz
example : verdict (ins "div" ["rn", "ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- divf-f64-approx
example : verdict (ins "div" ["approx", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- divf-f64-approx-ftz
example : verdict (ins "div" ["approx", "ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- divf-f64-full
example : verdict (ins "div" ["full", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- divf-no-mode: one of `.approx`, `.full` and a rounding modifier is required (PTX 1.4 and later)
example : verdict (ins "div" ["f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-no-mode-ftz
example : verdict (ins "div" ["ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-no-mode-f64
example : verdict (ins "div" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- divf-approx-rounded
example : verdict (ins "div" ["approx", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-approx-rounded-ftz
example : verdict (ins "div" ["approx", "rn", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-full-rounded
example : verdict (ins "div" ["full", "rz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-approx-full
example : verdict (ins "div" ["approx", "full", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-full-approx
example : verdict (ins "div" ["full", "approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-approx-twice: STRICTER: the syntax of the spec has `.approx` once
example : verdict (ins "div" ["approx", "approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-approx-ftz-approx: STRICTER: the same, with `.ftz` between
example : verdict (ins "div" ["approx", "ftz", "approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-full-twice
example : verdict (ins "div" ["full", "full", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-ftz-twice
example : verdict (ins "div" ["rn", "ftz", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-full-ftz-twice
example : verdict (ins "div" ["full", "ftz", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-rounding-twice
example : verdict (ins "div" ["rn", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-two-roundings
example : verdict (ins "div" ["rn", "rz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-sat
example : verdict (ins "div" ["rn", "sat", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-approx-sat
example : verdict (ins "div" ["approx", "sat", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-cc
example : verdict (ins "div" ["rn", "cc", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-satfinite
example : verdict (ins "div" ["rn", "satfinite", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-pred-modifier
example : verdict (ins "div" ["rn", "pred", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-f16
example : verdict (ins "div" ["rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- divf-f16x2
example : verdict (ins "div" ["rn", "f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- divf-bf16
example : verdict (ins "div" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- divf-f32x2
example : verdict (ins "div" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- divf-approx-f16
example : verdict (ins "div" ["approx", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- divf-type-twice
example : verdict (ins "div" ["rn", "f32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-approx-type-twice
example : verdict (ins "div" ["approx", "f32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-two-types
example : verdict (ins "div" ["rn", "f32", "f64"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-ftz-approx: STRICTER: `.ftz` before `.approx`; the syntax has `div.approx{.ftz}.f32`
example : verdict (ins "div" ["ftz", "approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-type-approx: STRICTER: `.approx` after the type
example : verdict (ins "div" ["f32", "approx"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-approx-type-ftz: STRICTER: `.ftz` after the type
example : verdict (ins "div" ["approx", "f32", "ftz"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-ftz-type-approx: STRICTER: the same with `.approx` last
example : verdict (ins "div" ["ftz", "f32", "approx"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-ftz-full
example : verdict (ins "div" ["ftz", "full", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-type-full
example : verdict (ins "div" ["f32", "full"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-full-type-ftz: STRICTER: `.ftz` after the type, with `.full`
example : verdict (ins "div" ["full", "f32", "ftz"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-reversed
example : verdict (ins "div" ["f32", "ftz", "full"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-ftz-rounding: STRICTER: `.ftz` before the rounding modifier; the syntax has `div.rnd{.ftz}.f32`
example : verdict (ins "div" ["ftz", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-type-rounding: STRICTER: the rounding modifier after the type
example : verdict (ins "div" ["f32", "rn"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-type-ftz: STRICTER: `.ftz` after the type
example : verdict (ins "div" ["rn", "f32", "ftz"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-order-f64: STRICTER: the rounding modifier after the type, with `.f64`
example : verdict (ins "div" ["f64", "rz"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- divf-order-ftz-twice-after-type
example : verdict (ins "div" ["rz", "ftz", "f32", "ftz"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-bits-registers
example : verdict (ins "div" ["rn", "f32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- divf-bits-and-float
example : verdict (ins "div" ["approx", "f32"] [r "%f", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- divf-f64-bits-registers
example : verdict (ins "div" ["rn", "f64"] [r "%bd", r "%bd", r "%fd"])
    = .accepted := by decide +kernel
-- divf-integer-register
example : verdict (ins "div" ["rn", "f32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- divf-integer-source
example : verdict (ins "div" ["full", "f32"] [r "%f", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- divf-unsigned-64
example : verdict (ins "div" ["rn", "f64"] [r "%fd", r "%d", r "%fd"])
    = .invalid := by decide +kernel
-- divf-double-register
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- divf-single-register-f64
example : verdict (ins "div" ["rn", "f64"] [r "%fd", r "%f", r "%fd"])
    = .invalid := by decide +kernel
-- divf-half-register
example : verdict (ins "div" ["approx", "f32"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- divf-constant
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f32Bits 0x40490fd0))])
    = .accepted := by decide +kernel
-- divf-decimal-constant
example : verdict (ins "div" ["approx", "ftz", "f32"] [r "%f", r "%f", dec (314159/100000)])
    = .accepted := by decide +kernel
-- divf-double-constant
example : verdict (ins "div" ["full", "f32"] [r "%f", .atom (.imm (.f64Bits 0x3ff8000000000000)), r "%f"])
    = .accepted := by decide +kernel
-- divf-full-constants
example : verdict (ins "div" ["full", "ftz", "f32"] [r "%f", dec (314159/100000), .atom (.imm (.f64Bits 0x400921f9f01b866e))])
    = .accepted := by decide +kernel
-- divf-integer-constant
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", n 3])
    = .invalid := by decide +kernel
-- divf-constants
example : verdict (ins "div" ["rn", "f32"] [r "%f", dec (3/2), dec (5/2)])
    = .accepted := by decide +kernel
-- divf-rz-constant
example : verdict (ins "div" ["rz", "f32"] [r "%f", .atom (.imm (.f32Bits 0x3f800000)), r "%f"])
    = .accepted := by decide +kernel
-- divf-f64-constant
example : verdict (ins "div" ["rn", "f64"] [r "%fd", r "%fd", .atom (.imm (.f64Bits 0x4008000000000000))])
    = .accepted := by decide +kernel
-- divf-f64-decimal
example : verdict (ins "div" ["rz", "f64"] [r "%fd", dec 1, r "%fd"])
    = .accepted := by decide +kernel
-- divf-single-constant-f64: STRICTER: a single-precision constant where a double is expected
example : verdict (ins "div" ["rn", "f64"] [r "%fd", r "%fd", .atom (.imm (.f32Bits 0x40400000))])
    = .invalid := by decide +kernel
-- divf-single-constants-f64: STRICTER: the same, as both sources
example : verdict (ins "div" ["rn", "f64"] [r "%fd", .atom (.imm (.f32Bits 0x40400000)), .atom (.imm (.f32Bits 0x40400000))])
    = .invalid := by decide +kernel
-- divf-component-source
example : verdict (ins "div" ["rn", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- divf-v4-component-source
example : verdict (ins "div" ["approx", "f32"] [r "%f", sel "%vf" 2, sel "%vf" 3])
    = .accepted := by decide +kernel
-- divf-full-component-source
example : verdict (ins "div" ["full", "ftz", "f32"] [r "%f", r "%f", sel "%vb" 0])
    = .accepted := by decide +kernel
-- divf-component-destination
example : verdict (ins "div" ["full", "f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-component-destination-second
example : verdict (ins "div" ["rn", "f32"] [sel "%vb" 1, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-v4-component-destination
example : verdict (ins "div" ["approx", "ftz", "f32"] [sel "%vf" 3, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- divf-rn-ftz-components
example : verdict (ins "div" ["rn", "ftz", "f32"] [sel "%vf" 2, sel "%vf" 3, r "%f"])
    = .accepted := by decide +kernel
-- divf-f64-component-destination
example : verdict (ins "div" ["rn", "f64"] [sel "%vd" 1, r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- divf-f64-component-sources
example : verdict (ins "div" ["rn", "f64"] [sel "%vd" 0, sel "%vd" 1, r "%fd"])
    = .accepted := by decide +kernel
-- divf-f64-bits-component-source
example : verdict (ins "div" ["rn", "f64"] [r "%bd", r "%fd", sel "%vd" 1])
    = .accepted := by decide +kernel
-- divf-rz-component-destination: `ptxas` takes no component of a vector register as an operand of `div` with `.rz`, `.rm` or `.rp`, for either type, with `.ftz` and without ("Parsing error near '.x'")
example : verdict (ins "div" ["rz", "f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-rm-component-source
example : verdict (ins "div" ["rm", "f32"] [r "%f", sel "%vb" 1, r "%f"])
    = .invalid := by decide +kernel
-- divf-rp-component-source
example : verdict (ins "div" ["rp", "ftz", "f32"] [r "%f", r "%f", sel "%vb" 0])
    = .invalid := by decide +kernel
-- divf-rz-ftz-v4-component
example : verdict (ins "div" ["rz", "ftz", "f32"] [sel "%vf" 2, sel "%vf" 3, r "%f"])
    = .invalid := by decide +kernel
-- divf-f64-rz-component-destination
example : verdict (ins "div" ["rz", "f64"] [sel "%vd" 0, r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- divf-f64-rm-component-source
example : verdict (ins "div" ["rm", "f64"] [r "%fd", sel "%vd" 0, r "%fd"])
    = .invalid := by decide +kernel
-- divf-f64-rp-component-source
example : verdict (ins "div" ["rp", "f64"] [r "%fd", r "%fd", sel "%vd" 1])
    = .invalid := by decide +kernel
-- divf-guard-rz-component-destination: the same under a guard, holding or negated
example : verdict (ins "div" ["rz", "f32"] [sel "%vb" 0, r "%f", r "%f"] (gd "%p"))
    = .invalid := by decide +kernel
-- divf-guard-rm-f64-component-source
example : verdict (ins "div" ["rm", "f64"] [r "%fd", sel "%vd" 1, r "%fd"] (gd "%p" true))
    = .invalid := by decide +kernel
-- divf-guard-rp-ftz-v4-component
example : verdict (ins "div" ["rp", "ftz", "f32"] [sel "%vf" 3, r "%f", r "%f"] (gd "%p"))
    = .invalid := by decide +kernel
-- divf-guard-rz-f64-component-destination
example : verdict (ins "div" ["rz", "f64"] [sel "%vd" 1, r "%fd", r "%fd"] (gd "%p" true))
    = .invalid := by decide +kernel
-- divf-guard
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- divf-guard-negated
example : verdict (ins "div" ["approx", "f32"] [r "%f", r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel
-- divf-guard-rz
example : verdict (ins "div" ["rz", "f64"] [r "%fd", r "%fd", r "%fd"] (gd "%p"))
    = .accepted := by decide +kernel
-- divf-guard-component-source
example : verdict (ins "div" ["full", "f32"] [r "%f", sel "%vb" 1, r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- divf-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/div-float.py`).
example : verdict (ins "div" ["rn", "f32"] [sel "%vb" 1, r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- divf-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "div" ["full", "f32"] [sel "%vb" 0, r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- divf-guard-approx-component: DEVICE: D1, as above
example : verdict (ins "div" ["approx", "f32"] [sel "%vf" 2, r "%f", r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- divf-guard-f64-component: DEVICE: D1, as above
example : verdict (ins "div" ["rn", "f64"] [sel "%vd" 1, r "%fd", r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- divf-vector
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%vb", r "%f"])
    = .invalid := by decide +kernel
-- divf-vector-destination
example : verdict (ins "div" ["rn", "f32"] [r "%vb", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-bucket
example : verdict (ins "div" ["rn", "f32"] [.atom .bucket, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-special-register
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- divf-predicate
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel
-- divf-negated-predicate
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- divf-two-operands
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-four-operands
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- divf-address-operand
example : verdict (ins "div" ["rn", "f32"] [r "%f", .brackets [.atom (.ident "g")], r "%f"])
    = .invalid := by decide +kernel
-- divf-variable
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "g", r "%f"])
    = .invalid := by decide +kernel
-- divf-variable-offset
example : verdict (ins "div" ["approx", "f32"] [r "%f", .atom (.sum "g" (.int 4)), r "%f"])
    = .invalid := by decide +kernel
-- divf-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", r "inc"])
    = .invalid := by decide +kernel
-- divf-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "div" ["full", "f32"] [r "%f", r "k", r "%f"])
    = .invalid := by decide +kernel
-- divf-f64-function: STRICTER: the same with `.f64`
example : verdict (ins "div" ["rn", "f64"] [r "%fd", r "%fd", r "inc"])
    = .invalid := by decide +kernel
-- divf-examples: the examples of the section
example : verdictOf [ins "div" ["approx", "ftz", "f32"] [r "%f", r "%f", dec (314159/100000)],
      ins "div" ["full", "ftz", "f32"] [r "%f", r "%f", r "%f"],
      ins "div" ["rn", "f64"] [r "%fd", r "%fd", r "%fd"]]
    = .accepted := by decide +kernel

/-! ### Which `div` is which

Integer `div` claims a `div` that names an integer type or no floating-point type; this
file's line claims every other `div`. So each `div` has one line, and a `div` that names
both kinds of type is integer `div`'s, which says it is not PTX. -/

open PTX.Instructions in
example : ([["u32"], ["s64"], [], ["rn"], ["u32", "f32"], ["rn", "f32", "s32"], ["rn", "f32"],
      ["full", "f32"], ["approx", "ftz", "f32"], ["rn", "f64"], ["f32"], ["rn", "f16"],
      ["approx", "bf16"]].map fun mods =>
        let i : LInstr := { opcode := "div", mods }
        (DivInt.claims i, DivFloat.claims i))
    = [(true, false), (true, false), (true, false), (true, false), (true, false),
       (true, false), (false, true), (false, true), (false, true), (false, true),
       (false, true), (false, true), (false, true)] := by decide +kernel
open PTX.Instructions in
example : (DivFloat.claims { opcode := "rcp", mods := ["rn", "f32"] },
    DivFloat.claims { opcode := "mul", mods := ["rn", "f32"] }) = (false, false) := by
  decide +kernel
-- Integer `div` decodes as before.
example : verdict (ins "div" ["s32"] [r "%s", r "%s", r "%s"]) = .accepted := by decide +kernel
example : verdict (ins "div" ["u64"] [r "%d", r "%d", r "%d"]) = .accepted := by decide +kernel
example : verdict (ins "div" ["rn", "f32", "s32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel

/-! ### What a form needs

`div.approx.f32` and `div.full.f32` are "supported on all target architectures";
"`div.rnd.f32` requires `sm_20` or higher", "`div.rn.f64` requires `sm_13` or higher" (the
feature of `.f64`), "`div.{rz,rm,rp}.f64` requires `sm_20` or higher". Rounding was
"introduced in PTX ISA version 1.4". With a table that has the rule of the spec from
PTX 7.0, the check of a module decides by it. (`ptxas` of CUDA 13.2 has no target below
`sm_75`.) -/

open PTX.Instructions in
example : ((Instructions.table DivFloat.roundedFeature).isSome,
    (Instructions.table DivFloat.directedFeature).isSome)
    = (true, true) := by decide +kernel

def tableDiv : FeatureTable := fun f =>
  if f == PTX.Instructions.DivFloat.roundedFeature || f == PTX.Instructions.DivFloat.directedFeature then
    some [{ since := ⟨7, 0⟩, rule := .atLeast 20 }]
  else table f

def divOn (sm : Nat) (mods : List String) (name : String) : Bool :=
  (check tableDiv PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", reg f64 "%fd", ins "div" mods [r name, r name, r name], ret]]
      ⟨9, 2⟩ sm)).toOption.isSome

example : (divOn 13 ["approx", "f32"] "%f", divOn 13 ["full", "ftz", "f32"] "%f",
    divOn 13 ["rn", "f32"] "%f", divOn 20 ["rz", "ftz", "f32"] "%f") = (true, true, false, true) := by
  decide +kernel
example : (divOn 13 ["rn", "f64"] "%fd", divOn 13 ["rz", "f64"] "%fd",
    divOn 20 ["rp", "f64"] "%fd") = (true, false, true) := by decide +kernel

/-! ### What the rounded forms compute

The operands and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of `div.rnd{.ftz}.f32` of two encodings; `none` for a NaN. -/
def single (m : RoundingMode) (ftz : Bool) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match DivFloat.valueOf fmt m ftz (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

open PTX.Instructions in
/-- The same for `div.rnd.f64`. -/
def double (m : RoundingMode) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match DivFloat.valueOf fmt m false (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

-- One rounding of the exact quotient: `1/3` is between two numbers, and the modes choose;
--   `6/3` is exact.
example : [single .rn false 0x3f800000 0x40400000, single .rz false 0x3f800000 0x40400000,
    single .rm false 0x3f800000 0x40400000, single .rp false 0x3f800000 0x40400000,
    single .rm false 0xbf800000 0x40400000, single .rp false 0xbf800000 0x40400000,
    single .rn false 0x40c00000 0x40400000]
  = [some 0x3eaaaaab, some 0x3eaaaaaa, some 0x3eaaaaaa, some 0x3eaaaaab, some 0xbeaaaaab,
     some 0xbeaaaaaa, some 0x40000000] := by decide +kernel

-- A number by a zero is the infinity of the sign of the quotient; zero by zero and
--   infinity by infinity are a NaN; a zero by a number the zero of the sign of the quotient.
example : [single .rn false 0x3f800000 0x00000000, single .rn false 0x3f800000 0x80000000,
    single .rn false 0xbf800000 0x00000000, single .rn false 0x00000000 0x00000000,
    single .rn false 0x7f800000 0xff800000, single .rn false 0x00000000 0x40a00000,
    single .rn false 0x80000000 0x40a00000, single .rn false 0x00000000 0xc0a00000]
  = [some 0x7f800000, some 0xff800000, some 0xff800000, none, none, some 0x00000000,
     some 0x80000000, some 0x80000000] := by decide +kernel

-- A number by an infinity is a zero, an infinity by a number or by a zero an infinity,
--   each with the sign of the quotient; a NaN operand gives a NaN.
example : [single .rn false 0x40a00000 0x7f800000, single .rn false 0x40a00000 0xff800000,
    single .rn false 0x7f800000 0x40a00000, single .rn false 0xff800000 0xc0a00000,
    single .rn false 0x7f800000 0x00000000, single .rn false 0x00000000 0x7f800000,
    single .rn false 0x7fc00000 0x3f800000, single .rn false 0x3f800000 0xffc00001]
  = [some 0x00000000, some 0x80000000, some 0x7f800000, some 0x7f800000, some 0x7f800000,
     some 0x00000000, none, none] := by decide +kernel

-- Overflow: twice the largest number is an infinity, or the largest number where the mode
--   rounds toward zero from there.
example : [single .rn false 0x7f7fffff 0x3f000000, single .rz false 0x7f7fffff 0x3f000000,
    single .rm false 0x7f7fffff 0x3f000000, single .rp false 0x7f7fffff 0x3f000000,
    single .rm false 0xff7fffff 0x3f000000, single .rp false 0xff7fffff 0x3f000000]
  = [some 0x7f800000, some 0x7f7fffff, some 0x7f7fffff, some 0x7f800000, some 0xff800000,
     some 0xff7fffff] := by decide +kernel

-- Subnormal quotients, rounded in the lowest binade: `2^-126 / 3`, with `.ftz` a zero;
--   `3/2` of the smallest subnormal number is a tie, to the even `2`; half of it a tie
--   between zero and it; a quarter of it below the tie.
example : [single .rn false 0x00800000 0x40000000, single .rn false 0x00800000 0x40400000,
    single .rz false 0x00800000 0x40400000, single .rn true 0x00800000 0x40400000,
    single .rn false 0x00000003 0x40000000, single .rn false 0x00000001 0x40000000,
    single .rp false 0x00000001 0x40000000, single .rn false 0x00000001 0x40800000]
  = [some 0x00400000, some 0x002aaaab, some 0x002aaaaa, some 0x00000000, some 0x00000002,
     some 0x00000000, some 0x00000001, some 0x00000000] := by decide +kernel

-- `.ftz` on the inputs: a subnormal operand is a zero of its sign.
example : [single .rn true 0x00000003 0x3f800000, single .rn true 0x3f800000 0x00000003,
    single .rn true 0x00000003 0x00000003, single .rn false 0x00000003 0x00000003,
    single .rn true 0x80000003 0x3f800000]
  = [some 0x00000000, some 0x7f800000, none, some 0x3f800000, some 0x80000000] := by
  decide +kernel

-- `.ftz` on the result: `(1 - 2^-24) / 2^126` is below the smallest normal number; rounded
--   in the format it is that number (a tie, to even), and with `.ftz` it is a zero in
--   every mode.
example : [single .rn false 0x3f7fffff 0x7e800000, single .rn true 0x3f7fffff 0x7e800000,
    single .rp true 0x3f7fffff 0x7e800000]
  = [some 0x00800000, some 0x00000000, some 0x00000000] := by decide +kernel

-- Beside a tie: `1 / (1 - 2^-24)` is a little above the tie between 1 and the next number;
--   `1 / (1 + 2^-23)` a little above the number `1 - 2^-23`.
example : [single .rn false 0x3f800000 0x3f7fffff, single .rz false 0x3f800000 0x3f7fffff,
    single .rn false 0x3f800000 0x3f800001, single .rp false 0x3f800000 0x3f800001]
  = [some 0x3f800001, some 0x3f800000, some 0x3f7ffffe, some 0x3f7fffff] := by decide +kernel

-- Double precision.
example : [double .rn 0x3ff0000000000000 0x4008000000000000,
    double .rz 0x3ff0000000000000 0x4008000000000000,
    double .rp 0x3ff0000000000000 0x4008000000000000,
    double .rn 0x3ff0000000000000 0x0000000000000000,
    double .rn 0x0010000000000000 0x4000000000000000,
    double .rn 0x7fefffffffffffff 0x3fe0000000000000,
    double .rz 0x7fefffffffffffff 0x3fe0000000000000,
    double .rn 0x7ff8000000000000 0x3ff0000000000000]
  = [some 0x3fd5555555555555, some 0x3fd5555555555555, some 0x3fd5555555555556,
     some 0x7ff0000000000000, some 0x0008000000000000, some 0x7ff0000000000000,
     some 0x7fefffffffffffff, none] := by decide +kernel

-- Without `.ftz` the value is the core's rounded division.
open PTX.Instructions in
example (fmt : FloatFormat) (m : RoundingMode) (a b : FVal) :
    DivFloat.valueOf fmt m false a b = fmt.div m a b := DivFloat.valueOf_eq_div fmt m a b

/-! ### Which results the approximate forms allow -/

open PTX.Instructions in
/-- For two operands, whether each of the encodings is an allowed result. -/
def among (mode : DivFloat.Mode) (ftz : Bool) (a b : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => DivFloat.allowed fmt mode ftz (fmt.decodeNat a) (fmt.decodeNat b) (fmt.decodeNat r)

-- `div.approx`, `|b|` in `[2^-126, 2^126]`: `1/3` lies between `0x3eaaaaaa` and
--   `0x3eaaaaab`, two thirds of a unit above the first; within two units are the numbers
--   from `0x3eaaaaa9` to `0x3eaaaaac`, and not the result of the other sign nor a NaN.
example : among .approx false 0x3f800000 0x40400000 [0x3eaaaaa7, 0x3eaaaaa8, 0x3eaaaaa9,
    0x3eaaaaaa, 0x3eaaaaab, 0x3eaaaaac, 0x3eaaaaad, 0xbeaaaaab, 0x7fc00000]
    = [false, false, true, true, true, true, false, false, false] := by decide +kernel
-- A zero, an infinity and a NaN by a number of the range: `a * (1/b)`, the zero or the
--   infinity of the sign of the quotient, a NaN.
example : among .approx false 0x00000000 0x40400000 [0x00000000, 0x80000000, 0x00000001]
    = [true, false, false] := by decide +kernel
example : among .approx false 0x80000000 0x40400000 [0x00000000, 0x80000000]
    = [false, true] := by decide +kernel
example : among .approx false 0x7f800000 0xc0400000 [0xff800000, 0x7f800000, 0xff7fffff]
    = [true, false, false] := by decide +kernel
example : among .approx false 0x7fc00000 0x40400000 [0x7fffffff, 0xffc00001, 0x00000000]
    = [true, true, false] := by decide +kernel
-- The ends of the range: by `2^126` and by `2^-126`.
example : among .approx false 0x3f800000 0x7e800000 [0x00800000, 0x00800001, 0x007fffff,
    0x007ffffe, 0x00000000] = [true, true, true, true, false] := by decide +kernel
example : among .approx false 0x3f800000 0x00800000 [0x7e800000, 0x7e800002, 0x7e800003,
    0x7e7fffff] = [true, true, false, true] := by decide +kernel
-- Above the range, `2^126 < |b| < 2^128`: a sign-preserving zero, not the quotient; for an
--   infinity a NaN; for a NaN a NaN or a zero, the two readings.
example : among .approx false 0x3f800000 0x7f000000 [0x00000000, 0x00400000, 0x80000000]
    = [true, false, false] := by decide +kernel
example : among .approx false 0xc0400000 0x7f000000 [0x80000000, 0x00000000]
    = [true, false] := by decide +kernel
example : among .approx false 0x7f800000 0x7f000000 [0x7fffffff, 0x00000000, 0x7f800000]
    = [true, false, false] := by decide +kernel
example : among .approx false 0x7fc00000 0x7f000000 [0x7fffffff, 0x00000000, 0x80000000,
    0x3f800000] = [true, true, true, false] := by decide +kernel
example : among .approx false 0x3f800000 0x7e800001 [0x00000000, 0x007fffff]
    = [true, false] := by decide +kernel
-- A zero, an infinity or a NaN as `b`: `1/b` is the infinity, the zero of its sign or a
--   NaN, and the result is `a` times it by IEEE 754 (review round 1, finding 2).
example : among .approx false 0x3f800000 0x00000000 [0x7f800000, 0xff800000, 0x7fffffff,
    0x12345678] = [true, false, false, false] := by decide +kernel
example : among .approx false 0x3f800000 0x80000000 [0xff800000, 0x7f800000]
    = [true, false] := by decide +kernel
example : among .approx false 0x00000000 0x00000000 [0x7fffffff, 0xffc00001, 0x00000000]
    = [true, true, false] := by decide +kernel
example : among .approx false 0x7f800000 0x80000000 [0xff800000, 0x7f800000]
    = [true, false] := by decide +kernel
example : among .approx false 0x3f800000 0x7f800000 [0x00000000, 0x80000000, 0x12345678]
    = [true, false, false] := by decide +kernel
example : among .approx false 0xc0400000 0x7f800000 [0x80000000, 0x00000000]
    = [true, false] := by decide +kernel
example : among .approx false 0x7f800000 0xff800000 [0x7fffffff, 0x00000000]
    = [true, false] := by decide +kernel
example : among .approx false 0x3f800000 0x7fc00000 [0x7fffffff, 0x12345678]
    = [true, false] := by decide +kernel
-- A subnormal `b`: neither a bound nor a definite `1/b`; every result, but for a NaN `a` a
--   NaN (review round 2, finding 1).
example : among .approx false 0x3f800000 0x00400000 [0x7f000000, 0x12345678, 0x00000001]
    = [true, true, true] := by decide +kernel
example : among .approx false 0x7fc00000 0x00400000 [0x7fffffff, 0x3f800000, 0x00000000]
    = [true, false, false] := by decide +kernel
-- Inside the range a result has the sign of the quotient (review round 1, finding 3): the
--   smallest subnormal number by 2 allows `+0`, it and twice it, and not `-0` nor the
--   smallest negative number, which are within two units too.
example : among .approx false 0x00000001 0x40000000 [0x00000000, 0x80000000, 0x00000001,
    0x80000001, 0x00000002] = [true, false, true, false, true] := by decide +kernel
example : among .approx false 0x3f800000 0xc0400000 [0xbeaaaaab, 0x3eaaaaab]
    = [true, false] := by decide +kernel
-- `.ftz`: a subnormal operand is a zero, and no result is subnormal (review round 1,
--   finding 1). A subnormal `b` is a zero, so `1/b` is the infinity.
example : among .approx true 0x00000003 0x3f800000 [0x00000000, 0x80000000, 0x00000003]
    = [true, false, false] := by decide +kernel
example : among .approx true 0x00800000 0x40400000 [0x00000000, 0x80000000, 0x002aaaab,
    0x00800000] = [true, false, false, false] := by decide +kernel
example : among .approx true 0x00800000 0x40000000 [0x00000000, 0x00400000, 0x80000000]
    = [true, false, false] := by decide +kernel
example : among .approx true 0x3f800000 0x00400000 [0x7f800000, 0x7f000000, 0x12345678]
    = [true, false, false] := by decide +kernel
example : among .approx true 0x00000003 0x00400000 [0x7fffffff, 0x00000000]
    = [true, false] := by decide +kernel
-- `div.full`: within two units "across the full range of inputs".
example : among .full false 0x3f800000 0x40400000 [0x3eaaaaa8, 0x3eaaaaa9, 0x3eaaaaac, 0x3eaaaaad]
    = [false, true, true, false] := by decide +kernel
-- Where `div.approx` gives a zero, `div.full` is within two units of `2^-127`.
example : among .full false 0x3f800000 0x7f000000 [0x00400000, 0x00400002, 0x00400003,
    0x00000000] = [true, true, false, false] := by decide +kernel
-- A quotient that is exactly infinite by IEEE 754 (a number by a zero, an infinity by a
--   number) allows that infinity and nothing else (review round 2, finding 2).
example : among .full false 0x3f800000 0x00000000 [0x7f800000, 0x7f7fffff, 0xff800000]
    = [true, false, false] := by decide +kernel
example : among .full false 0x3f800000 0x80000000 [0xff800000, 0xff7fffff]
    = [true, false] := by decide +kernel
example : among .full false 0x7f800000 0x3f800000 [0x7f800000, 0x7f7fffff, 0xff800000]
    = [true, false, false] := by decide +kernel
-- A finite quotient beyond the largest number is measured as `withinUlps` does, an
--   infinity counting as `2^128`: `max / (1 - 2^-24)` allows the infinity and the largest
--   numbers within two units.
example : among .full false 0x7f7fffff 0x3f7fffff [0x7f800000, 0x7f7fffff, 0x7f7ffffe,
    0x7f7ffffd, 0xff800000] = [true, true, true, true, false] := by decide +kernel
-- A zero quotient: a zero of either sign, or a number within two units of the smallest
--   subnormal number from zero.
example : among .full false 0x00000000 0x3f800000 [0x00000000, 0x80000000, 0x00000001,
    0x00000002, 0x80000002, 0x00000003] = [true, true, true, true, true, false] := by
  decide +kernel
example : among .full false 0x3f800000 0x7f800000 [0x00000000, 0x80000000, 0x00000002,
    0x00000003] = [true, true, true, false] := by decide +kernel
-- No quotient: any NaN, the rule of 9.7.3 (review round 1, finding 4).
example : among .full false 0x00000000 0x00000000 [0x7fffffff, 0x12345678]
    = [true, false] := by decide +kernel
example : among .full false 0x7fc00000 0x3f800000 [0x7fffffff, 0x3f800000]
    = [true, false] := by decide +kernel
example : among .full false 0x7f800000 0x7f800000 [0xffc00000, 0x7f800000]
    = [true, false] := by decide +kernel
-- `.ftz`: no subnormal result; `2^-127` is closer to zero than two units of the smallest
--   normal number, so the zero of its sign is the one result; subnormal operands are zeros.
example : among .full true 0x00000000 0x3f800000 [0x00000000, 0x80000000, 0x00000001]
    = [true, true, false] := by decide +kernel
example : among .full true 0x3f800000 0x7f000000 [0x00000000, 0x80000000, 0x00400000,
    0x00800000] = [true, false, false, false] := by decide +kernel
example : among .full true 0x00000003 0x00000001 [0x7fffffff, 0x3f800000]
    = [true, false] := by decide +kernel
-- The witness of review round 1, finding 5: `2^-126 / 2` with `.ftz` is `+0`, not the
--   subnormal `2^-127`.
example : among .full true 0x00800000 0x40000000 [0x00000000, 0x00400000, 0x80000000]
    = [true, false, false] := by decide +kernel
-- A rounded form allows its value, and for a NaN any NaN.
example : among (.rounded .rn) false 0x3f800000 0x40400000 [0x3eaaaaab, 0x3eaaaaaa]
    = [true, false] := by decide +kernel
example : among (.rounded .rz) false 0x00000000 0x00000000 [0x7fffffff, 0xffc00000, 0x00000000]
    = [true, true, false] := by decide +kernel

/-! ### The oracle chooses the approximate result

```
0  mov.f32 %a, 0f3f800000     // 1
1  mov.f32 %b, 0f40400000     // 3
2  div.approx.f32 %d, %a, %b  // asks the oracle
3  div.full.f32 %e, %a, %b    // asks the oracle
4  div.rn.f32 %g, %a, %b      // asks nothing
```

The step takes the answer as it comes. That an answer which is not allowed is no
behaviour is the law `DivFloat.not_behaves_exec_approx`. -/

def kernelDiv : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%d", reg f32 "%e", reg f32 "%g",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x3f800000)],
   ins "mov" ["f32"] [r "%b", .const (.f32Bits 0x40400000)],
   ins "div" ["approx", "f32"] [r "%d", r "%a", r "%b"],
   ins "div" ["full", "f32"] [r "%e", r "%a", r "%b"],
   ins "div" ["rn", "f32"] [r "%g", r "%a", r "%b"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the two `mov`s and then `k` more steps with these answers of the oracle: the
registers `%d`, `%e` and `%g` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelDiv])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 2 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨2, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨3, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨4, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, none, s.oracle)

-- Without an answer there is no step: the approximate forms always ask.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- An allowed result can be the answer, for each of the two forms.
example : withOracle [0x3eaaaaa9, 0x3eaaaaac] 2
    = some (.inr (some 0x3eaaaaa9, some 0x3eaaaaac, none, [])) := by decide +kernel
-- The rounded form has one result and asks nothing: the next answer stays.
example : withOracle [0x3eaaaaab, 0x3eaaaaaa, 5] 3
    = some (.inr (some 0x3eaaaaab, some 0x3eaaaaaa, some 0x3eaaaaab, [5])) := by decide +kernel

end PTX.Tests.Instructions.DivFloat
