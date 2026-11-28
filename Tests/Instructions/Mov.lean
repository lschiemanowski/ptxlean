module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `mov`

What the decoder of `PTXLean/Instructions/Mov.lean` says, with one example for each probe
on `mov` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them).
-/

namespace PTX.Tests.Instructions.Mov

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

-- mov-u32
example : verdict (ins "mov" ["u32"] [r "%r", r "%r2"]) = .accepted := by decide +kernel
-- mov-b8
example : verdict (ins "mov" ["b8"] [r "%b", n 1]) = .invalid := by decide +kernel
-- mov-f16
example : verdict (ins "mov" ["f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- mov-pred-constant
example : verdict (ins "mov" ["pred"] [r "%p", n 2]) = .accepted := by decide +kernel
-- mov-pred-register
example : verdict (ins "mov" ["pred"] [r "%p", r "%p2"]) = .accepted := by decide +kernel
-- mov-f32-decimal
example : verdict (ins "mov" ["f32"] [r "%f", dec (3 / 2)]) = .accepted := by decide +kernel
-- mov-f32-bits
example : verdict (ins "mov" ["f32"] [r "%f", .const (.f32Bits 0x3f800000)]) = .accepted := by
  decide +kernel
-- mov-f32-integer
example : verdict (ins "mov" ["f32"] [r "%f", n 1]) = .invalid := by decide +kernel
-- mov-f64-decimal
example : verdict (ins "mov" ["f64"] [r "%fd", dec (3 / 2)]) = .accepted := by decide +kernel
-- mov-bits-decimal
example : verdict (ins "mov" ["b32"] [r "%br", dec (3 / 2)]) = .invalid := by decide +kernel
-- mov-b128: PART
example : verdict (ins "mov" ["b128"] [r "%q", r "%q"]) = .undefined := by decide +kernel
-- mov-bits-type-float-register
example : verdict (ins "mov" ["b32"] [r "%f", r "%r"]) = .accepted := by decide +kernel
-- mov-integer-type-float-register
example : verdict (ins "mov" ["u32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- mov-component-source
example : verdict (ins "mov" ["u32"] [r "%r", sel "%v" 0]) = .accepted := by decide +kernel
-- mov-component-destination
example : verdict (ins "mov" ["u32"] [sel "%v" 0, r "%r"]) = .accepted := by decide +kernel
-- mov-special-register
example : verdict (ins "mov" ["u32"] [r "%r", r "%laneid"]) = .accepted := by decide +kernel
-- mov-special-predicate
example : verdict (ins "mov" ["pred"] [r "%p", r "%is_explicit_cluster"]) = .accepted := by
  decide +kernel
-- mov-legacy: the 16-bit read of `%tid` that the spec keeps for old code.
example : verdict (ins "mov" ["u16"] [r "%h", sel "%tid" 0]) = .accepted := by decide +kernel
-- mov-bucket
example : verdict (ins "mov" ["u32"] [.atom .bucket, r "%r"]) = .invalid := by decide +kernel
-- mov-address: PART
example : verdict (ins "mov" ["u64"] [r "%d", r "g"]) = .undefined := by decide +kernel
-- mov-vector: PART
example : verdict (ins "mov" ["v4", "u32"] [r "%v", r "%tid"]) = .undefined := by decide +kernel
-- mov-pack: PART
example : verdict (ins "mov" ["b64"] [r "%d", r "%w"]) = .undefined := by decide +kernel
-- guard
example : verdict (ins "mov" ["u32"] [r "%r", n 1] (gd "%p")) = .accepted := by decide +kernel
-- guard-special-register
example : verdict (ins "mov" ["u32"] [r "%r", n 1] (gd "%is_explicit_cluster")) = .accepted := by
  decide +kernel
-- guard-not-a-predicate: linking rejects it.
example : verdict (ins "mov" ["u32"] [r "%r", n 1] (gd "%r")) = .unlinked := by decide +kernel
-- guard-component-mov: DEVICE. With the guard false the device puts the value of `.x`
-- into the component.
example : verdict (ins "mov" ["u32"] [sel "%v" 1, n 1] (gd "%p")) = .undefined := by decide +kernel

/-! ### More forms, valid and malformed

A decoder says `invalid` only of what is not PTX, and `undefined` only of what is. -/

-- mov-f32-special-register: a special register is not read with a floating-point type
example : verdict (ins "mov" ["f32"] [r "%f", r "%envreg0"]) = .invalid := by decide +kernel
-- mov-f64-special-register
example : verdict (ins "mov" ["f64"] [r "%fd", r "%gridid"]) = .invalid := by decide +kernel
-- mov-bits-special-register-to-float: the same register, read with the bit type
example : verdict (ins "mov" ["b32"] [r "%f", r "%envreg0"]) = .accepted := by decide +kernel
-- mov-f32-bits-register: an ordinary `.b32` register goes with `.f32`
example : verdict (ins "mov" ["f32"] [r "%f", r "%br"]) = .accepted := by decide +kernel
-- mov-address-operand
example : verdict (ins "mov" ["u32"] [r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- mov-pack-braces: PART
example : verdict (ins "mov" ["b64"] [r "%d", .braces [.ident "%r", .ident "%r2"]])
    = .undefined := by decide +kernel
-- mov-unpack-braces: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], r "%d"])
    = .undefined := by decide +kernel
-- mov-vector-of-scalars
example : verdict (ins "mov" ["v4", "u32"] [r "%r", r "%r2"]) = .invalid := by decide +kernel
-- mov-two-types
example : verdict (ins "mov" ["u32", "u32"] [r "%r", r "%r2"]) = .invalid := by decide +kernel
-- mov-one-operand
example : verdict (ins "mov" ["u32"] [r "%r"]) = .invalid := by decide +kernel
-- mov-three-operands
example : verdict (ins "mov" ["u32"] [r "%r", r "%r2", r "%r"]) = .invalid := by decide +kernel
-- mov-rounded
example : verdict (ins "mov" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- mov-no-type
example : verdict (ins "mov" [] [r "%r", r "%r2"]) = .invalid := by decide +kernel
-- mov-b128-other-register
example : verdict (ins "mov" ["b128"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- mov-address-offset: PART
example : verdict (ins "mov" ["u64"] [r "%d", .atom (.sum "g" (.int 4))])
    = .undefined := by decide +kernel
-- mov-function-address
example : verdict (ins "mov" ["u64"] [r "%d", r "k"]) = .accepted := by decide +kernel
-- mov-function-address-b64
example : verdict (ins "mov" ["b64"] [r "%bd", r "inc"]) = .accepted := by decide +kernel
-- mov-function-address-u32: PART: `ptxas` takes a function name with every type
example : verdict (ins "mov" ["u32"] [r "%r", r "k"]) = .undefined := by decide +kernel
-- mov-function-address-f64: PART
example : verdict (ins "mov" ["f64"] [r "%fd", r "k"]) = .undefined := by decide +kernel
-- mov-function-address-pred: PART
example : verdict (ins "mov" ["pred"] [r "%p", r "k"]) = .undefined := by decide +kernel
-- mov-function-offset: rejected in linking
example : verdict (ins "mov" ["u64"] [r "%d", .atom (.sum "inc" (.int 4))])
    = .unlinked := by decide +kernel

/-! ### The complement of a predicate

`!p` is the third source of `set` and `setp` in the spec. `ptxas` also takes it as the
source of `mov.pred`; the decoder does not. For anything but a predicate register it is
rejected in linking. -/

-- mov-not-pred: STRICTER
example : verdict (ins "mov" ["pred"] [r "%p", .atom (.not "%p2")]) = .invalid := by decide +kernel
-- mov-not-u32
example : verdict (ins "mov" ["u32"] [r "%r", .atom (.not "%r2")]) = .unlinked := by decide +kernel

end PTX.Tests.Instructions.Mov
