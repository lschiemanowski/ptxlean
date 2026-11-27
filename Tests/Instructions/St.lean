module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `st`

What the decoder of `PTXLean/Instructions/St.lean` says, with one example for each probe
on `st` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them). What the programs do is compared
with an RTX 5090 by `lake exe instrfuzz`.
-/

namespace PTX.Tests.Instructions.St

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

-- st-global
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], r "%r"])
    = .accepted := by decide +kernel
-- st-constant
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], n 5])
    = .accepted := by decide +kernel
-- st-negative-constant
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], neg 1])
    = .accepted := by decide +kernel
-- st-float-constant
example : verdict (ins "st" ["global", "f32"] [.brackets [.atom (.ident "g")], dec (3 / 2)])
    = .accepted := by decide +kernel
-- st-integer-constant-float-type
example : verdict (ins "st" ["global", "f32"] [.brackets [.atom (.ident "g")], n 1])
    = .invalid := by decide +kernel
-- st-wider-source: the low bits are stored (9.4.1)
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], r "%d"])
    = .accepted := by decide +kernel
-- st-narrower-source
example : verdict (ins "st" ["global", "u64"] [.brackets [.atom (.ident "g")], r "%r"])
    = .invalid := by decide +kernel
-- st-byte
example : verdict (ins "st" ["global", "u8"] [.brackets [.atom (.ident "g")], r "%r"])
    = .accepted := by decide +kernel
-- st-float
example : verdict (ins "st" ["global", "f32"] [.brackets [.atom (.ident "g")], r "%f"])
    = .accepted := by decide +kernel
-- st-float-bits-register
example : verdict (ins "st" ["global", "f32"] [.brackets [.atom (.ident "g")], r "%br"])
    = .accepted := by decide +kernel
-- st-float-integer-register
example : verdict (ins "st" ["global", "f32"] [.brackets [.atom (.ident "g")], r "%r"])
    = .invalid := by decide +kernel
-- st-integer-float-register
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], r "%f"])
    = .invalid := by decide +kernel
-- st-component-source
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], sel "%v" 0])
    = .accepted := by decide +kernel
-- st-b128
example : verdict (ins "st" ["global", "b128"] [.brackets [.atom (.ident "g")], r "%q"])
    = .accepted := by decide +kernel
-- st-const: stores to constant memory are illegal
example : verdict (ins "st" ["const", "u32"] [.brackets [.atom (.ident "c")], r "%r"])
    = .invalid := by decide +kernel
-- st-generic-const
example : verdict (ins "st" ["u32"] [.brackets [.atom (.ident "c")], r "%r"])
    = .invalid := by decide +kernel
-- st-shared
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "s")], r "%r"])
    = .accepted := by decide +kernel
-- st-local
example : verdict (ins "st" ["local", "u32"] [.brackets [.atom (.ident "l")], r "%r"])
    = .accepted := by decide +kernel
-- st-generic-local
example : verdict (ins "st" ["u32"] [.brackets [.atom (.ident "l")], r "%r"])
    = .accepted := by decide +kernel
-- st-generic-register
example : verdict (ins "st" ["u32"] [.brackets [.atom (.ident "%d")], r "%r"])
    = .accepted := by decide +kernel
-- st-register-offset
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.sum "%d" (.int 4))], r "%r"])
    = .accepted := by decide +kernel
-- st-generic-param
example : verdict (ins "st" ["u32"] [.brackets [.atom (.ident "pbuf")], r "%r"])
    = .invalid := by decide +kernel
-- st-param-of-kernel: a parameter is not written. The decoder does not see that `n` is a
--   parameter; the rules around calls do (`Instructions/Calls.lean`).
example : verdict (ins "st" ["param", "u32"] [.brackets [.atom (.ident "n")], r "%r"])
    = .invalid := by decide +kernel
-- st-space-mismatch
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "s")], r "%r"])
    = .invalid := by decide +kernel
-- st-special-register
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], r "%laneid"])
    = .invalid := by decide +kernel
-- st-pred
example : verdict (ins "st" ["global", "pred"] [.brackets [.atom (.ident "g")], r "%p"])
    = .invalid := by decide +kernel
-- st-bucket
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], .atom .bucket])
    = .invalid := by decide +kernel
-- st-guard
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")], r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- st-release: PART
example : verdict (ins "st" ["release", "cta", "shared", "u32"] [.brackets [.atom (.ident "s")], r "%r"])
    = .undefined := by decide +kernel
-- st-cache-operator: PART
example : verdict (ins "st" ["global", "wb", "u32"] [.brackets [.atom (.ident "g")], r "%r"])
    = .undefined := by decide +kernel
-- st-vector: PART
example : verdict (ins "st" ["global", "v4", "u32"] [.brackets [.atom (.ident "g")], r "%v"])
    = .undefined := by decide +kernel
-- st-operands-swapped
example : verdict (ins "st" ["global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- st-one-operand
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- st-vector-braces: PART
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]])
    = .undefined := by decide +kernel
-- st-acquire: `.acquire` goes with a load
example : verdict (ins "st" ["acquire", "gpu", "global", "u32"] [.brackets [.atom (.ident "g")], r "%r"])
    = .invalid := by decide +kernel
-- st-load-cache-operator
example : verdict (ins "st" ["global", "ca", "u32"] [.brackets [.atom (.ident "g")], r "%r"])
    = .invalid := by decide +kernel
-- st-prefetch-size
example : verdict (ins "st" ["global", "L2::64B", "u32"] [.brackets [.atom (.ident "g")], r "%r"])
    = .invalid := by decide +kernel

end PTX.Tests.Instructions.St
