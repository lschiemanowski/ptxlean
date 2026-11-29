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
-- st-vector
example : verdict (ins "st" ["global", "v4", "u32"] [.brackets [.atom (.ident "g")], r "%v"])
    = .accepted := by decide +kernel
-- st-operands-swapped
example : verdict (ins "st" ["global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- st-one-operand
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- st-vector-braces
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]])
    = .accepted := by decide +kernel
-- st-vector-v2-register
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], r "%w"])
    = .accepted := by decide +kernel
-- st-vector-size-mismatch
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], r "%v"])
    = .invalid := by decide +kernel
-- st-vector-scalar-source
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], r "%r"])
    = .invalid := by decide +kernel
-- st-vector-narrow-type
example : verdict (ins "st" ["global", "v4", "u8"] [.brackets [.atom (.ident "g")], r "%v"])
    = .accepted := by decide +kernel
-- st-vector-bits-register
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], r "%vb"])
    = .accepted := by decide +kernel
-- st-vector-float-type: STRICTER: a scalar store refuses `.f32` for a `.u32` register
example : verdict (ins "st" ["global", "v4", "f32"] [.brackets [.atom (.ident "g")], r "%v"])
    = .invalid := by decide +kernel
-- st-vector-wide-type
example : verdict (ins "st" ["global", "v4", "u64"] [.brackets [.atom (.ident "g")], r "%v"])
    = .invalid := by decide +kernel
-- st-vector-too-wide
example : verdict (ins "st" ["global", "v2", "b128"] [.brackets [.atom (.ident "g")], .braces [.ident "%q", .ident "%q"]])
    = .invalid := by decide +kernel
-- st-vector-256: PART: a store of 256 bits
example : verdict (ins "st" ["global", "v4", "u64"] [.brackets [.atom (.ident "g")], .braces [.ident "%d", .ident "%bd", .ident "%d", .ident "%bd"]])
    = .undefined := by decide +kernel
-- st-vector-256-bucket: PART: a store of 256 bits; the bit bucket stands for an element that is not written
example : verdict (ins "st" ["global", "v4", "u64"] [.brackets [.atom (.ident "g")], .braces [.ident "%d", .bucket, .ident "%bd", .ident "%d"]])
    = .undefined := by decide +kernel
-- st-vector-256-scalar
example : verdict (ins "st" ["global", "v4", "u64"] [.brackets [.atom (.ident "g")], r "%d"])
    = .invalid := by decide +kernel
-- st-vector-256-buckets
example : verdict (ins "st" ["global", "v4", "u64"] [.brackets [.atom (.ident "g")], .braces [.bucket, .bucket, .bucket, .bucket]])
    = .invalid := by decide +kernel
-- st-vector-256-local
example : verdict (ins "st" ["local", "v4", "u64"] [.brackets [.atom (.ident "l")], .braces [.ident "%d", .ident "%bd", .ident "%d", .ident "%bd"]])
    = .invalid := by decide +kernel
-- st-vector-v8: PART: a store of 256 bits
example : verdict (ins "st" ["global", "v8", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2", .ident "%r", .ident "%r2", .ident "%r", .ident "%r2", .ident "%r", .ident "%r2"]])
    = .undefined := by decide +kernel
-- st-vector-v8-narrow: STRICTER: `.v8` goes with a type of 32 bits
example : verdict (ins "st" ["global", "v8", "u8"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2", .ident "%r", .ident "%r2", .ident "%r", .ident "%r2", .ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- st-vector-list-short
example : verdict (ins "st" ["global", "v4", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- st-vector-list-twice
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r"]])
    = .accepted := by decide +kernel
-- st-vector-list-constant
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .imm (.int 7)]])
    = .accepted := by decide +kernel
-- st-vector-list-constants
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.imm (.int 1), .imm (.int 2)]])
    = .accepted := by decide +kernel
-- st-vector-list-float-constant-int-type
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .imm (.float (3/2))]])
    = .invalid := by decide +kernel
-- st-vector-list-mixed
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%s"]])
    = .accepted := by decide +kernel
-- st-vector-list-int-float
example : verdict (ins "st" ["global", "v2", "b32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%f"]])
    = .invalid := by decide +kernel
-- st-vector-list-bits-float
example : verdict (ins "st" ["global", "v2", "b32"] [.brackets [.atom (.ident "g")], .braces [.ident "%br", .ident "%f"]])
    = .accepted := by decide +kernel
-- st-vector-list-chain: STRICTER: every two registers go together; ptxas compares each with the next one only
example : verdict (ins "st" ["global", "v4", "b32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%br", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- st-vector-list-wider
example : verdict (ins "st" ["global", "v2", "u8"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]])
    = .accepted := by decide +kernel
-- st-vector-list-narrower
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%h", .ident "%h"]])
    = .invalid := by decide +kernel
-- st-vector-list-widths
example : verdict (ins "st" ["global", "v2", "u8"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%h"]])
    = .invalid := by decide +kernel
-- st-vector-list-component
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%v" (some 1)]])
    = .accepted := by decide +kernel
-- st-vector-list-b128: DEVICE: D8. The device stores the low bits here, but what it does
--   with a wider register of a bit type depends on what wrote the register.
example : verdict (ins "st" ["global", "v2", "u64"] [.brackets [.atom (.ident "g")], .braces [.ident "%q", .ident "%q"]])
    = .undefined := by decide +kernel
-- st-vector-list-pred
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%p", .ident "%p2"]])
    = .invalid := by decide +kernel
-- st-vector-list-bucket
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .bucket]])
    = .invalid := by decide +kernel
-- st-vector-list-special: PART: a special register in a list
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%laneid"]])
    = .undefined := by decide +kernel
-- st-vector-list-float-type: STRICTER: a scalar store refuses `.f32` for a `.u32` register
example : verdict (ins "st" ["global", "v2", "f32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- st-vector-list-component-constant
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%v" (some 1), .imm (.int 5)]])
    = .invalid := by decide +kernel
-- st-vector-list-int-constant-float
example : verdict (ins "st" ["global", "v2", "b32"] [.brackets [.atom (.ident "g")], .braces [.ident "%f", .imm (.int 5)]])
    = .invalid := by decide +kernel
-- st-vector-list-bits-float-constant
example : verdict (ins "st" ["global", "v2", "b32"] [.brackets [.atom (.ident "g")], .braces [.ident "%br", .imm (.f32Bits 0x3f800000)]])
    = .accepted := by decide +kernel
-- st-vector-list-int-float-constants
example : verdict (ins "st" ["global", "v2", "b32"] [.brackets [.atom (.ident "g")], .braces [.imm (.int 5), .imm (.f32Bits 0x3f800000)]])
    = .invalid := by decide +kernel
-- st-vector-float-wider: DEVICE: D8
example : verdict (ins "st" ["global", "v2", "f32"] [.brackets [.atom (.ident "g")], .braces [.ident "%bd", .ident "%bd"]])
    = .undefined := by decide +kernel
-- st-vector-bits-wider
example : verdict (ins "st" ["global", "v2", "b32"] [.brackets [.atom (.ident "g")], .braces [.ident "%bd", .ident "%bd"]])
    = .accepted := by decide +kernel
-- st-vector-int-from-wider-bits: DEVICE: D8
example : verdict (ins "st" ["global", "v2", "u8"] [.brackets [.atom (.ident "g")], .braces [.ident "%br", .ident "%br"]])
    = .undefined := by decide +kernel
-- st-vector-int-from-bits-vector: DEVICE: D8
example : verdict (ins "st" ["global", "v2", "u8"] [.brackets [.atom (.ident "g")], r "%vb"])
    = .undefined := by decide +kernel
-- st-vector-bits-from-wider-float: a store of a bit type cuts every source
example : verdict (ins "st" ["global", "v2", "b16"] [.brackets [.atom (.ident "g")], .braces [.ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- st-vector-guard
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]] (gd "%p"))
    = .accepted := by decide +kernel
-- st-vector-generic
example : verdict (ins "st" ["v2", "u32"] [.brackets [.atom (.ident "%d")], .braces [.ident "%r", .ident "%r2"]])
    = .accepted := by decide +kernel
-- st-vector-local
example : verdict (ins "st" ["local", "v4", "u32"] [.brackets [.atom (.ident "l")], r "%v"])
    = .accepted := by decide +kernel
-- st-vector-shared
example : verdict (ins "st" ["shared", "v4", "u32"] [.brackets [.atom (.ident "s")], r "%v"])
    = .accepted := by decide +kernel
-- st-vector-const
example : verdict (ins "st" ["const", "v4", "u32"] [.brackets [.atom (.ident "c")], r "%v"])
    = .invalid := by decide +kernel
-- st-vector-relaxed: PART
example : verdict (ins "st" ["relaxed", "gpu", "global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]])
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
