module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `szext`

What the decoder of `PTXLean/Instructions/Szext.lean` says, with an example for each probe
on `szext` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them), and what the instruction
computes. From which version and on which targets it is there is in
`Tests/Instructions/Gating.lean`.
-/

namespace PTX.Tests.Instructions.Szext

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions.Szext (value)

/-! ### Forms -/

-- szext-clamp-u32
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- szext-wrap-u32
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- szext-clamp-s32
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- szext-wrap-s32
example : verdict (ins "szext" ["wrap", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- szext-constants
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 4294967295)), .atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- szext-constant-width
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.imm (.int 8))])
    = .accepted := by decide +kernel
-- szext-negative-constant
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%s"), .atom (.imm (.un .neg (.int 1))), .atom (.imm (.int 8))])
    = .accepted := by decide +kernel
-- szext-negative-width
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- szext-no-mode
example : verdict (ins "szext" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-two-modes
example : verdict (ins "szext" ["clamp", "wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-mode-after-type: STRICTER: the syntax of the spec has the mode before the type
example : verdict (ins "szext" ["u32", "clamp"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-u64
example : verdict (ins "szext" ["clamp", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-u16
example : verdict (ins "szext" ["clamp", "u16"] [.atom (.ident "%h"), .atom (.ident "%h"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-b32
example : verdict (ins "szext" ["clamp", "b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-f32
example : verdict (ins "szext" ["clamp", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-no-type
example : verdict (ins "szext" ["clamp"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-signed-register-unsigned-type
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- szext-bits-registers
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- szext-width-signed-register
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- szext-width-u64
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- szext-width-u16
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- szext-wide-source
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%d"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-wide-destination
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%d"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-float-source
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%f"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-pred-width
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- szext-component
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%v" (some 1)), .atom (.ident "%v" (some 2))])
    = .accepted := by decide +kernel
-- szext-vector
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%v"), .atom (.ident "%v"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-bucket
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.bucket), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-special-register
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%laneid"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-special-register-width
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- szext-guard
example : verdict (ins "szext" ["wrap", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- szext-guard-component: PART: a guarded write to a component of a vector register (D1)
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%r2")] (gd "%p"))
    = .undefined := by decide +kernel
-- szext-two-operands
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-four-operands
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-sat
example : verdict (ins "szext" ["wrap", "sat", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
/-! ### The instruction is a feature -/

example : PTX.Instructions.Szext.features ⟨true, u32, .bucket, .bucket, .bucket⟩
    = [⟨".u32"⟩, ⟨"szext"⟩] := by decide +kernel

/-! ### What it computes

`value clamp signed a b`: the low `b mod 32` bits of `a`, extended by the top one of them
for a signed type and by zeros otherwise. -/

-- "`szext.wrap.u32 rd, 0xffffffff, 0; // Result is 0.`", and in the other mode and type.
example : [value false false 0xffffffff 0, value true false 0xffffffff 0,
    value false true 0xffffffff 0, value true true 0xffffffff 0] = [0, 0, 0, 0] := by
  decide +kernel
-- Eight bits of `0x1280`: as an unsigned number `0x80`, as a signed one `-128`.
example : [value true false 0x1280 8, value true true 0x1280 8, value false true 0x1280 8,
    value true true 0x127f 8] = [0x80, 0xffffff80, 0xffffff80, 0x7f] := by decide +kernel
-- One bit, and thirty-one.
example : [value true true 1 1, value true false 1 1, value true true 0xc0000000 31,
    value true false 0xc0000000 31] = [0xffffffff, 1, 0xc0000000, 0x40000000] := by
  decide +kernel
-- Thirty-two bits or more. With `.clamp` "the result is the same as the source operand
-- `a`"; with `.wrap` it "is computed using the wrapped value of N": 32 is 0 bits, 33 is one
-- bit, 40 is eight.
example : [value true true 0x1280 32, value true false 0x1280 40, value true true 0x1280 0xffffffff]
    = [0x1280, 0x1280, 0x1280] := by decide +kernel
example : [value false true 0x1280 32, value false true 0x1281 33, value false true 0x1280 40,
    value false false 0x1280 40, value false true 0xffffffff 0xffffffff]
    = [0, 0xffffffff, 0xffffff80, 0x80, 0xffffffff] := by decide +kernel

end PTX.Tests.Instructions.Szext
