module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `ld`

What the decoder of `PTXLean/Instructions/Ld.lean` says, with one example for each probe
on `ld` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them). What the programs do is compared
with an RTX 5090 by `lake exe instrfuzz`.
-/

namespace PTX.Tests.Instructions.Ld

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

-- ld-global-variable
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-variable-offset
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.sum "g" (.int 4))]])
    = .accepted := by decide +kernel
-- ld-register
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- ld-register-offset
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.sum "%d" (.int 8))]])
    = .accepted := by decide +kernel
-- ld-negative-offset
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.sum "%d" (.un .neg (.int 8)))]])
    = .accepted := by decide +kernel
-- ld-generic-register: without a state space the address is generic
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- ld-generic-global
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-generic-shared
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- ld-generic-local
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.ident "l")]])
    = .accepted := by decide +kernel
-- ld-generic-const
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.ident "c")]])
    = .invalid := by decide +kernel
-- ld-generic-param
example : verdict (ins "ld" ["u64"] [r "%d", .brackets [.atom (.ident "pbuf")]])
    = .invalid := by decide +kernel
-- ld-const
example : verdict (ins "ld" ["const", "u32"] [r "%r", .brackets [.atom (.ident "c")]])
    = .accepted := by decide +kernel
-- ld-shared
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- ld-shared-cta
example : verdict (ins "ld" ["shared::cta", "u32"] [r "%r", .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- ld-local
example : verdict (ins "ld" ["local", "u32"] [r "%r", .brackets [.atom (.ident "l")]])
    = .accepted := by decide +kernel
-- ld-param
example : verdict (ins "ld" ["param", "u64"] [r "%d", .brackets [.atom (.ident "pbuf")]])
    = .accepted := by decide +kernel
-- ld-param-entry
example : verdict (ins "ld" ["param::entry", "u64"] [r "%d", .brackets [.atom (.ident "pbuf")]])
    = .accepted := by decide +kernel
-- ld-param-func-of-kernel: COARSE: `.param::func` is valid for a variable of a device function;
--   the decoder does not see that `pbuf` is a kernel parameter
example : verdict (ins "ld" ["param::func", "u64"] [r "%d", .brackets [.atom (.ident "pbuf")]])
    = .undefined := by decide +kernel
-- ld-param-register: PART
example : verdict (ins "ld" ["param", "u64"] [r "%d", .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-space-mismatch: the state space must be that of the variable (6.4.1)
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-space-mismatch-shared
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-space-mismatch-param
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "pbuf")]])
    = .invalid := by decide +kernel
-- ld-address-bits-register
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "%bd")]])
    = .accepted := by decide +kernel
-- ld-address-float-register
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "%fd")]])
    = .invalid := by decide +kernel
-- ld-address-32-bit: the spec extends a narrower address register with zeros (6.4.1);
--   `ptxas` rejects one of 32 bits with global memory under 64-bit addressing
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "%r2")]])
    = .invalid := by decide +kernel
-- ld-address-16-bit: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "%h")]])
    = .undefined := by decide +kernel
-- ld-constant-address: PART
example : verdict (ins "ld" ["local", "u32"] [r "%r", .brackets [.atom (.imm (.int 16))]])
    = .undefined := by decide +kernel
-- ld-array-element: PART
example : verdict (ins "ld" ["global", "u32"] [r "%r", .index (.ident "g") (.imm (.int 4))])
    = .undefined := by decide +kernel
-- ld-no-brackets
example : verdict (ins "ld" ["global", "u32"] [r "%r", r "g"]) = .invalid := by decide +kernel
-- ld-wider-destination: the value is extended (9.4.1)
example : verdict (ins "ld" ["global", "u32"] [r "%d", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-narrower-destination
example : verdict (ins "ld" ["global", "u64"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-signed-byte
example : verdict (ins "ld" ["global", "s8"] [r "%s", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-float
example : verdict (ins "ld" ["global", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-float-bits-register
example : verdict (ins "ld" ["global", "f32"] [r "%br", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-float-wider-bits-register
example : verdict (ins "ld" ["global", "f32"] [r "%bd", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-float-integer-register
example : verdict (ins "ld" ["global", "f32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-b128
example : verdict (ins "ld" ["global", "b128"] [r "%q", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-pred
example : verdict (ins "ld" ["global", "pred"] [r "%p", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-f16
example : verdict (ins "ld" ["global", "f16"] [r "%h", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-bucket
example : verdict (ins "ld" ["global", "u32"] [.atom .bucket, .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-component-destination: DEVICE. `ptxas` crashes on the next one, so no load into a
--   component is defined (docs/deviations.md, A10).
example : verdict (ins "ld" ["global", "u32"] [sel "%v" 0, .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-shared-component: `ptxas` crashes.
example : verdict (ins "ld" ["shared", "u32"] [sel "%v" 1, .brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- ld-signed-into-b128: DEVICE. Table 28 says sign-extended; the device extends to 64 bits
--   only (docs/deviations.md, D3).
example : verdict (ins "ld" ["global", "s8"] [r "%q", .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-s64-into-b128
example : verdict (ins "ld" ["global", "s64"] [r "%q", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-unsigned-into-b128
example : verdict (ins "ld" ["global", "u8"] [r "%q", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-guard
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "g")]] (gd "%p"))
    = .accepted := by decide +kernel
-- ld-guard-component: DEVICE
example : verdict (ins "ld" ["global", "u32"] [sel "%v" 1, .brackets [.atom (.ident "g")]] (gd "%p"))
    = .undefined := by decide +kernel
-- ld-vector
example : verdict (ins "ld" ["global", "v4", "u32"] [r "%v", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-weak
example : verdict (ins "ld" ["weak", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-volatile: PART
example : verdict (ins "ld" ["volatile", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-relaxed: PART
example : verdict (ins "ld" ["relaxed", "gpu", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-cache-operator: PART
example : verdict (ins "ld" ["global", "ca", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-cache-hint: PART
example : verdict (ins "ld" ["global", "L1::evict_last", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-cluster (more in `Tests/Instructions/Cluster.lean`)
example : verdict (ins "ld" ["shared::cluster", "u32"] [r "%r", .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- ld-weak-volatile
example : verdict (ins "ld" ["weak", "volatile", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-weak-twice
example : verdict (ins "ld" ["weak", "weak", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-two-spaces
example : verdict (ins "ld" ["global", "shared", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-scope-alone
example : verdict (ins "ld" ["cta", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-two-types
example : verdict (ins "ld" ["global", "u32", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-no-type
example : verdict (ins "ld" ["global"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-one-operand
example : verdict (ins "ld" ["global", "u32"] [r "%r"]) = .invalid := by decide +kernel
-- ld-operands-swapped
example : verdict (ins "ld" ["global", "u32"] [.brackets [.atom (.ident "g")], r "%r"])
    = .invalid := by decide +kernel
-- ld-third-operand
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.ident "g")], n 0])
    = .invalid := by decide +kernel
-- ld-vector-braces
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-braces-without-vector
example : verdict (ins "ld" ["global", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-into-scalar
example : verdict (ins "ld" ["global", "v2", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-v2-register
example : verdict (ins "ld" ["global", "v2", "u32"] [r "%w", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-vector-size-mismatch
example : verdict (ins "ld" ["global", "v2", "u32"] [r "%v", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-narrow-type
example : verdict (ins "ld" ["global", "v4", "u8"] [r "%v", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-vector-signed-type
example : verdict (ins "ld" ["global", "v4", "s8"] [r "%v", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-vector-bits-register
example : verdict (ins "ld" ["global", "v2", "u32"] [r "%vb", .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-vector-float-type: STRICTER: a scalar load refuses `.f32` for a `.u32` register
example : verdict (ins "ld" ["global", "v4", "f32"] [r "%v", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-wide-type
example : verdict (ins "ld" ["local", "v4", "u64"] [r "%v", .brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- ld-vector-too-wide
example : verdict (ins "ld" ["global", "v2", "b128"] [.braces [.ident "%q", .ident "%q"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-256: PART: a load of 256 bits
example : verdict (ins "ld" ["global", "v4", "u64"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-vector-256-scalar
example : verdict (ins "ld" ["global", "v4", "u64"] [r "%d", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-256-register
example : verdict (ins "ld" ["global", "v8", "u32"] [r "%v", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-256-short
example : verdict (ins "ld" ["global", "v4", "u64"] [.braces [.ident "%d", .ident "%bd"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-256-bucket: PART: a load of 256 bits; the bit bucket stands for an element that is not read
example : verdict (ins "ld" ["global", "v4", "u64"] [.braces [.ident "%d", .bucket, .ident "%bd", .ident "%d"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-vector-256-buckets
example : verdict (ins "ld" ["global", "v4", "u64"] [.braces [.bucket, .bucket, .bucket, .bucket], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-256-narrow
example : verdict (ins "ld" ["global", "v4", "u64"] [.braces [.ident "%r", .ident "%r2", .ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-256-float
example : verdict (ins "ld" ["global", "v4", "u64"] [.braces [.ident "%fd", .ident "%fd", .ident "%fd", .ident "%fd"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-256-constant
example : verdict (ins "ld" ["global", "v4", "u64"] [.braces [.ident "%d", .imm (.int 1), .ident "%bd", .ident "%d"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-v8: PART: a load of 256 bits
example : verdict (ins "ld" ["global", "v8", "u32"] [.braces [.ident "%r", .ident "%r2", .ident "%r", .ident "%r2", .ident "%r", .ident "%r2", .ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-vector-v8-narrow: STRICTER: `.v8` goes with a type of 32 bits
example : verdict (ins "ld" ["global", "v8", "u8"] [.braces [.ident "%r", .ident "%r2", .ident "%r", .ident "%r2", .ident "%r", .ident "%r2", .ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-short
example : verdict (ins "ld" ["global", "v4", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-one
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-twice: the same register twice: undefined behaviour when it is executed
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%r"], .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-vector-list-mixed
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%s"], .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-vector-list-float
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%f"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-wider
example : verdict (ins "ld" ["global", "v2", "u8"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-vector-list-narrower
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%h", .ident "%h"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-widths
example : verdict (ins "ld" ["global", "v2", "u8"] [.braces [.ident "%r", .ident "%h"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-bucket: STRICTER: the spec has the bit bucket for the loads of 256 bits only
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .bucket], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-component: PART
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%v" (some 1)], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-vector-list-pred
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%p", .ident "%p2"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-constant
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .imm (.int 1)], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-float-type: STRICTER: a scalar load refuses `.f32` for a `.u32` register
example : verdict (ins "ld" ["global", "v2", "f32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-b128: DEVICE: D7
example : verdict (ins "ld" ["global", "v2", "u64"] [.braces [.ident "%q", .ident "%q"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-vector-list-int-float: `.u32` and `.f32` do not go together
example : verdict (ins "ld" ["global", "v2", "b32"] [.braces [.ident "%r", .ident "%f"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-bits-float: `.b32` goes with both
example : verdict (ins "ld" ["global", "v2", "b32"] [.braces [.ident "%br", .ident "%f"], .brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- ld-vector-list-chain: STRICTER: every two go together, and `.u32` does not go with `.f32`;
--   `ptxas` compares each register with the next one only
example : verdict (ins "ld" ["global", "v4", "b32"] [.braces [.ident "%r", .ident "%br", .ident "%f", .ident "%f"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-vector-list-signed-into-b128: DEVICE: a 128-bit register in a list (D7)
example : verdict (ins "ld" ["global", "v2", "s32"] [.braces [.ident "%q", .ident "%q"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-vector-guard
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]] (gd "%p"))
    = .accepted := by decide +kernel
-- ld-vector-guard-register
example : verdict (ins "ld" ["global", "v4", "u32"] [r "%v", .brackets [.atom (.ident "g")]] (gd "%p"))
    = .accepted := by decide +kernel
-- ld-vector-generic
example : verdict (ins "ld" ["v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- ld-vector-address-among
example : verdict (ins "ld" ["v2", "u64"] [.braces [.ident "%d", .ident "%bd"], .brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- ld-vector-local
example : verdict (ins "ld" ["local", "v4", "u32"] [r "%v", .brackets [.atom (.ident "l")]])
    = .accepted := by decide +kernel
-- ld-vector-shared
example : verdict (ins "ld" ["shared", "v4", "u32"] [r "%v", .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- ld-vector-const
example : verdict (ins "ld" ["const", "v4", "u32"] [r "%v", .brackets [.atom (.ident "c")]])
    = .accepted := by decide +kernel
-- ld-vector-param
example : verdict (ins "ld" ["param", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "pbuf")]])
    = .accepted := by decide +kernel
-- ld-vector-relaxed: PART
example : verdict (ins "ld" ["relaxed", "gpu", "global", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-release: `.release` goes with a store
example : verdict (ins "ld" ["release", "gpu", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-relaxed-without-scope
example : verdict (ins "ld" ["relaxed", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-volatile-scope
example : verdict (ins "ld" ["volatile", "cta", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-volatile-local: PART
example : verdict (ins "ld" ["volatile", "local", "u32"] [r "%r", .brackets [.atom (.ident "l")]])
    = .undefined := by decide +kernel
-- ld-relaxed-local
example : verdict (ins "ld" ["relaxed", "gpu", "local", "u32"] [r "%r", .brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- ld-mmio: PART
example : verdict (ins "ld" ["mmio", "relaxed", "sys", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-mmio-scope
example : verdict (ins "ld" ["mmio", "relaxed", "gpu", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-mmio-alone
example : verdict (ins "ld" ["mmio", "global", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-relaxed-cache-operator
example : verdict (ins "ld" ["relaxed", "gpu", "global", "ca", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-store-cache-operator
example : verdict (ins "ld" ["global", "wb", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-two-cache-operators
example : verdict (ins "ld" ["global", "ca", "cg", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-nc: PART (9.7.10.9)
example : verdict (ins "ld" ["global", "nc", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-nc-shared
example : verdict (ins "ld" ["shared", "nc", "u32"] [r "%r", .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-prefetch-size: PART
example : verdict (ins "ld" ["global", "L2::64B", "u32"] [r "%r", .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-offset-too-big: STRICTER: an offset is a signed 32-bit number (6.4.1)
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.sum "%d" (.int 4294967296))]])
    = .invalid := by decide +kernel
-- ld-offset-2-31: STRICTER
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.sum "%d" (.int 2147483648))]])
    = .invalid := by decide +kernel
-- ld-variable-offset-too-big: STRICTER
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.sum "g" (.int 4294967296))]])
    = .invalid := by decide +kernel
-- ld-offset-largest
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.sum "%d" (.int 2147483647))]])
    = .accepted := by decide +kernel
-- ld-param-entry-local
example : verdict (ins "ld" ["param::entry", "u32"] [r "%r", .brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel

/-! ### What a spelling needs to be available

`.shared::cta` reads what `.shared` reads, and `.param::entry` what `.param` reads for a
kernel parameter, but the sub-qualifiers are newer than the spaces: PTX 7.8 and 8.3
(`ptxas` agrees). A form keeps what its spelling needs, so the check of a module sees it.
The table here has the two features; the feature table of the library is not written
yet. -/

def spellings : FeatureTable := fun f =>
  if f.name == "::cta" then some [{ since := ⟨7, 8⟩, rule := .all }]
  else if f.name == "::entry" then some [{ since := ⟨8, 3⟩, rule := .all }]
  else table f

/-- Whether a kernel with the instruction is valid at a PTX version, on `sm_80`. The
kernel has a `.shared` array `s`, a parameter `n` and a `.u32` register. -/
def validAt (version : Version) (i : Stmt) : Bool :=
  (check spellings PTX.Instructions.decoder
    (modOf [.var (var .shared b8 "s" [some 64]),
            .func { kind := .entry, name := "k", params := [par u32 "n"],
                    body := some [reg u32 "%r", i, ret] }] version 80)).toOption.isSome

def cta : Stmt := ins "ld" ["shared::cta", "u32"] [r "%r", .brackets [.atom (.ident "s")]]
def entry : Stmt := ins "ld" ["param::entry", "u32"] [r "%r", .brackets [.atom (.ident "n")]]
def plain : Stmt := ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.ident "s")]]

example : (validAt ⟨7, 7⟩ cta, validAt ⟨7, 8⟩ cta) = (false, true) := by decide +kernel
example : (validAt ⟨8, 2⟩ entry, validAt ⟨8, 3⟩ entry) = (false, true) := by decide +kernel
example : validAt ⟨7, 7⟩ plain = true := by decide +kernel

/-! A written `.weak` is PTX 6.0 on `sm_70` or higher, and an access that names no state
space is generic addressing, PTX 2.0 on `sm_20` or higher (9.7.10.8, 9.7.10.11). Scalar
and vector loads and stores name both as features. The table here has their rules, and
everything else from PTX 1.0 on, so that the old versions and targets can be tried. -/

def olden : FeatureTable := fun f =>
  if f == PTX.Instructions.weakFeature then some [{ since := ⟨6, 0⟩, rule := .atLeast 70 }]
  else if f == PTX.Instructions.genericFeature then
    some [{ since := ⟨2, 0⟩, rule := .atLeast 20 }]
  else some [{ since := ⟨1, 0⟩, rule := .all }]

/-- Whether a kernel with the instruction is valid at a PTX version on a target. -/
def validOn (version : Version) (sm : Nat) (i : Stmt) : Bool :=
  (check olden PTX.Instructions.decoder
    (modOf [.var (var .shared b8 "s" [some 64]),
            .func { kind := .entry, name := "k", params := [par u32 "n"],
                    body := some [reg u32 "%r", reg u32 "%r2", i, ret] }]
      version sm)).toOption.isSome

def sAddr : Operand := .brackets [.atom (.ident "s")]
def pair : Operand := .braces [.ident "%r", .ident "%r2"]
def weakLd : Stmt := ins "ld" ["weak", "shared", "u32"] [r "%r", sAddr]
def weakVec : Stmt := ins "ld" ["weak", "shared", "v2", "u32"] [pair, sAddr]
def weakSt : Stmt := ins "st" ["weak", "shared", "u32"] [sAddr, r "%r"]
def genericLd : Stmt := ins "ld" ["u32"] [r "%r", sAddr]
def genericVec : Stmt := ins "ld" ["v2", "u32"] [pair, sAddr]
def genericSt : Stmt := ins "st" ["u32"] [sAddr, r "%r"]

-- `.weak`: not at PTX 5.0, not on `sm_62`, at PTX 6.0 on `sm_70`.
example : ([weakLd, weakVec, weakSt].map fun i =>
    (validOn ⟨5, 0⟩ 52 i, validOn ⟨6, 0⟩ 62 i, validOn ⟨6, 0⟩ 70 i))
    = List.replicate 3 (false, false, true) := by decide +kernel
-- Generic addressing: not on `sm_13`, on `sm_20`.
example : ([genericLd, genericVec, genericSt].map fun i =>
    (validOn ⟨3, 1⟩ 13 i, validOn ⟨3, 1⟩ 20 i))
    = List.replicate 3 (false, true) := by decide +kernel
-- An access with a state space and without `.weak` needs neither.
example : (validOn ⟨3, 1⟩ 13 plain, validOn ⟨5, 0⟩ 52 plain) = (true, true) := by
  decide +kernel

/-! ### `.param::entry` at run time

A kernel `k(n)` whose body also declares a `.param` variable `arg`, as for passing an
argument to a call. `n` is in parameter memory and holds 6; `arg` lives in the frame, in
local memory, and holds 19. `ld.param` reads either. `ld.param::entry` reads only a kernel
parameter: for `arg` the behaviour is undefined (9.7.10.8), although `arg` is a `.param`
variable and the decoder accepts the instruction. -/

def prog : List Stmt :=
  [.decl (par u32 "arg"), reg u32 "%r0",
   ins "ld" ["param::entry", "u32"] [r "%r0", .brackets [.atom (.ident "n")]],
   ins "ld" ["param", "u32"] [r "%r0", .brackets [.atom (.ident "arg")]],
   ins "ld" ["param::entry", "u32"] [r "%r0", .brackets [.atom (.ident "arg")]],
   ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[none, none]], funcs := [0x80000000] },
    params := [some ⟨0, 4⟩, none] }

def world : Option (LModule PTX.Instructions.Form × Machine) :=
  (link PTX.Instructions.decoder
    (modOf [.func { kind := .entry, name := "k", params := [par u32 "n"], body := some prog }])
  ).toOption.bind fun m =>
    (Machine.init m launch
      { args := [#[6, 0, 0, 0]], shared := [[]],
        frames := [[[none, some { base := 0, bytes := #[19, 0, 0, 0] }]]] }).map (m, ·)

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- Register `r0` after `k` steps, or why a step stopped. -/
def after (k : Nat) : Option (Except Stop (Option Nat)) :=
  world.map fun (m, M) =>
    (steps m k ⟨M, []⟩).map fun s =>
      ((s.machine.thread? ⟨0, 0⟩).bind fun (t : Thread) => t.readReg ⟨0, ⟨u32, 1⟩⟩).map BitVec.toNat

def shows (k : Nat) : Option (Option Nat) := (after k).bind (·.toOption)

def stops (k : Nat) : Option Stop :=
  (after k).bind fun
    | .ok _    => none
    | .error e => some e

example : world.isSome = true := by decide +kernel
example : shows 1 = some (some 6) := by decide +kernel
example : shows 2 = some (some 19) := by decide +kernel
example : stops 3 = some (.failed (.undefined
    (.violated "ld.param::entry of an address that is not a kernel parameter"))) := by
  decide +kernel

/-! ### Addresses, cache hints and cache policies

The candidates of the audit of 2026-11-29, each under the name of its probe, which is the
instruction spelled out. What makes a load invalid is tested before what makes it not
defined: a constant address or an array element does not hide a destination that does not fit. -/

-- ld-global-u32-r-at-5
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-global-u32-p-at-5
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%p"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-global-u32-bucket-at-5
example : verdict (ins "ld" ["global", "u32"] [.atom (.bucket), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-global-u32-f-at-5
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%f"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-global-f32-r-at-5
example : verdict (ins "ld" ["global", "f32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-global-u32-h-at-5
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%h"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-r: `ptxas` rejects a 32-bit address register with global memory
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- ld-global-u32-p-at-r
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%p"), .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- ld-global-u32-h-at-r-plus-4
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%h"), .brackets [.atom (.sum "%r" (.int 4))]])
    = .invalid := by decide +kernel
-- ld-global-u32-p-g-at-4
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%p"), .index (.ident "g") (.imm (.int 4))])
    = .invalid := by decide +kernel
-- ld-shared-u32-r-g-at-4
example : verdict (ins "ld" ["shared", "u32"] [.atom (.ident "%r"), .index (.ident "g") (.imm (.int 4))])
    = .invalid := by decide +kernel
-- ld-global-u32-r-l-at-4
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .index (.ident "l") (.imm (.int 4))])
    = .invalid := by decide +kernel
-- ld-u32-r-c-at-1
example : verdict (ins "ld" ["u32"] [.atom (.ident "%r"), .index (.ident "c") (.imm (.int 1))])
    = .invalid := by decide +kernel
-- ld-u32-r-g-at-1: PART
example : verdict (ins "ld" ["u32"] [.atom (.ident "%r"), .index (.ident "g") (.imm (.int 1))])
    = .undefined := by decide +kernel
-- ld-global-u32-r-g-at-100: PART
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .index (.ident "g") (.imm (.int 100))])
    = .undefined := by decide +kernel
-- ld-param-u32-r-at-5
example : verdict (ins "ld" ["param", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-param-u32-r-pa-at-0: COARSE: the variable is not an array
example : verdict (ins "ld" ["param", "u32"] [.atom (.ident "%r"), .index (.ident "pa") (.imm (.int 0))])
    = .undefined := by decide +kernel
-- ld-const-u32-r-at-5
example : verdict (ins "ld" ["const", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-local-u32-r-at-5: PART
example : verdict (ins "ld" ["local", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 5))]])
    = .undefined := by decide +kernel
-- ld-shared-u32-r-at-5
example : verdict (ins "ld" ["shared", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-u32-r-at-5
example : verdict (ins "ld" ["u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-param-entry-u32-r-at-5
example : verdict (ins "ld" ["param::entry", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-param-entry-u32-r-at-r: PART
example : verdict (ins "ld" ["param::entry", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%r")]])
    = .undefined := by decide +kernel
-- ld-param-entry-u32-r-at-d: PART
example : verdict (ins "ld" ["param::entry", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-param-entry-u64-d-pbuf-at-0: COARSE: the variable is not an array
example : verdict (ins "ld" ["param::entry", "u64"] [.atom (.ident "%d"), .index (.ident "pbuf") (.imm (.int 0))])
    = .undefined := by decide +kernel
-- ld-global-u32-r-at-f
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%f")]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-p
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%p")]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-v-x
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%v" (some 0))]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-bh: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%bh")]])
    = .undefined := by decide +kernel
-- ld-global-u32-r-at-q
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%q")]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-minus4
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.un .neg (.int 4)))]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-1-5
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.float 1.5))]])
    = .invalid := by decide +kernel
-- ld-global-v2-u32-list-r-r2-at-5
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-global-v2-u32-list-r-p-at-5
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%p"], .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-global-v2-u32-list-r-r2-g-at-4: PART
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .index (.ident "g") (.imm (.int 4))])
    = .undefined := by decide +kernel
-- ld-global-v2-u32-list-r-f-at-r
example : verdict (ins "ld" ["global", "v2", "u32"] [.braces [.ident "%r", .ident "%f"], .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- ld-param-entry-v2-u32-list-v-x-r-at-d: PART
example : verdict (ins "ld" ["param::entry", "v2", "u32"] [.braces [.ident "%v" (some 0), .ident "%r"], .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-param-entry-v2-b64-list-q-q-at-d: PART
example : verdict (ins "ld" ["param::entry", "v2", "b64"] [.braces [.ident "%q", .ident "%q"], .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-param-entry-v2-u32-list-r-r2-at-d: PART
example : verdict (ins "ld" ["param::entry", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g-d: PART
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g-bd: PART
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%bd")])
    = .undefined := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g-r
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g-fd
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g-5: PART
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.imm (.int 5))])
    = .undefined := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g-v
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g-bucket
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.bucket)])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g-at-g
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-u32-r-at-g
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-g-d
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-L2-cache-hint-u32-r-at-g-d: PART
example : verdict (ins "ld" ["L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-shared-L2-cache-hint-u32-r-at-s-d
example : verdict (ins "ld" ["shared", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-local-L2-cache-hint-u32-r-at-l-d
example : verdict (ins "ld" ["local", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "l")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-u32-p-at-g-d
example : verdict (ins "ld" ["global", "L2::cache_hint", "u32"] [.atom (.ident "%p"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-v2-u32-list-r-r2-at-g-d: PART
example : verdict (ins "ld" ["global", "L2::cache_hint", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-global-L2-cache-hint-v2-u32-list-r-p-at-g-d
example : verdict (ins "ld" ["global", "L2::cache_hint", "v2", "u32"] [.braces [.ident "%r", .ident "%p"], .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-L1-evict-last-u32-r-at-g-d: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "ld" ["global", "L2::cache_hint", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-L2-evict-last-u32-r-at-g-d
example : verdict (ins "ld" ["global", "L2::cache_hint", "L2::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-global-L2-cache-hint-L2-64B-u32-r-at-g-d: PART
example : verdict (ins "ld" ["global", "L2::cache_hint", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-global-L2-cache-hint-ca-u32-r-at-g-d: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "ld" ["global", "L2::cache_hint", "ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-relaxed-gpu-global-L2-cache-hint-u32-r-at-g-d: PART
example : verdict (ins "ld" ["relaxed", "gpu", "global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-volatile-global-L2-cache-hint-u32-r-at-g-d
example : verdict (ins "ld" ["volatile", "global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-weak-global-L2-cache-hint-u32-r-at-g-d: PART
example : verdict (ins "ld" ["weak", "global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-global-L1-evict-last-L1-evict-first-u32-r-at-g
example : verdict (ins "ld" ["global", "L1::evict_last", "L1::evict_first", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-L1-no-allocate-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "L1::no_allocate", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-L2-evict-last-u32-r-at-g
example : verdict (ins "ld" ["global", "L2::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-L2-evict-normal-u32-r-at-g
example : verdict (ins "ld" ["global", "L2::evict_normal", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-L1-evict-last-L2-evict-last-u32-r-at-g
example : verdict (ins "ld" ["global", "L1::evict_last", "L2::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-L2-evict-last-v2-u32-list-r-r2-at-g
example : verdict (ins "ld" ["global", "L2::evict_last", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-L2-evict-last-v4-u64-list-d-d-d-d-at-g: PART
example : verdict (ins "ld" ["global", "L2::evict_last", "v4", "u64"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-L2-evict-last-L2-evict-first-v4-u64-list-d-d-d-d-at-g
example : verdict (ins "ld" ["global", "L2::evict_last", "L2::evict_first", "v4", "u64"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-L2-evict-last-v4-u64-list-d-d-d-d-at-g: PART
example : verdict (ins "ld" ["L2::evict_last", "v4", "u64"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-L1-evict-last-v4-u64-list-d-d-d-d-at-g: PART
example : verdict (ins "ld" ["global", "L1::evict_last", "v4", "u64"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-shared-L1-evict-last-u32-r-at-s
example : verdict (ins "ld" ["shared", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-local-L1-evict-last-u32-r-at-l
example : verdict (ins "ld" ["local", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- ld-const-L1-evict-last-u32-r-at-c
example : verdict (ins "ld" ["const", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "c")]])
    = .invalid := by decide +kernel
-- ld-param-L1-evict-last-u32-r-at-pa
example : verdict (ins "ld" ["param", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "pa")]])
    = .invalid := by decide +kernel
-- ld-L1-evict-last-u32-r-at-g: PART
example : verdict (ins "ld" ["L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-ca-L1-evict-last-u32-r-at-g
example : verdict (ins "ld" ["global", "ca", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-ca-L2-64B-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "ca", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-L2-64B-L2-128B-u32-r-at-g
example : verdict (ins "ld" ["global", "L2::64B", "L2::128B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-L2-64B-v2-u32-list-r-r2-at-g: PART
example : verdict (ins "ld" ["global", "L2::64B", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-shared-L2-64B-u32-r-at-s
example : verdict (ins "ld" ["shared", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-local-L2-64B-u32-r-at-l
example : verdict (ins "ld" ["local", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- ld-L2-64B-u32-r-at-g: PART
example : verdict (ins "ld" ["L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-L1-evict-first-L2-64B-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "L1::evict_first", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-volatile-global-L2-64B-u32-r-at-g: PART
example : verdict (ins "ld" ["volatile", "global", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-volatile-global-L1-evict-last-u32-r-at-g
example : verdict (ins "ld" ["volatile", "global", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-volatile-global-ca-u32-r-at-g
example : verdict (ins "ld" ["volatile", "global", "ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-volatile-shared-L2-64B-u32-r-at-s
example : verdict (ins "ld" ["volatile", "shared", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-relaxed-gpu-global-L1-evict-last-u32-r-at-g: PART
example : verdict (ins "ld" ["relaxed", "gpu", "global", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-relaxed-gpu-global-L2-64B-u32-r-at-g: PART
example : verdict (ins "ld" ["relaxed", "gpu", "global", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-relaxed-gpu-shared-L1-evict-last-u32-r-at-s
example : verdict (ins "ld" ["relaxed", "gpu", "shared", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-acquire-sys-global-L1-evict-last-u32-r-at-g: PART
example : verdict (ins "ld" ["acquire", "sys", "global", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-mmio-relaxed-sys-global-L1-evict-last-u32-r-at-g
example : verdict (ins "ld" ["mmio", "relaxed", "sys", "global", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-mmio-relaxed-sys-global-L2-64B-u32-r-at-g
example : verdict (ins "ld" ["mmio", "relaxed", "sys", "global", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-mmio-relaxed-sys-global-v2-u32-list-r-r2-at-g
example : verdict (ins "ld" ["mmio", "relaxed", "sys", "global", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-mmio-relaxed-sys-global-ca-u32-r-at-g
example : verdict (ins "ld" ["mmio", "relaxed", "sys", "global", "ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-cg-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "cg", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-cs-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "cs", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-lu-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "lu", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-cv-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "cv", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-shared-ca-u32-r-at-s: PART
example : verdict (ins "ld" ["shared", "ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- ld-local-ca-u32-r-at-l: PART
example : verdict (ins "ld" ["local", "ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "l")]])
    = .undefined := by decide +kernel
-- ld-const-ca-u32-r-at-c: PART
example : verdict (ins "ld" ["const", "ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "c")]])
    = .undefined := by decide +kernel
-- ld-ca-u32-r-at-g: PART
example : verdict (ins "ld" ["ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-weak-global-ca-u32-r-at-g: PART
example : verdict (ins "ld" ["weak", "global", "ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-nc-ca-u32-r-at-g: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "ld" ["global", "nc", "ca", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-nc-lu-u32-r-at-g
example : verdict (ins "ld" ["global", "nc", "lu", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-nc-L1-evict-last-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "nc", "L1::evict_last", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-nc-L2-64B-u32-r-at-g: PART
example : verdict (ins "ld" ["global", "nc", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-nc-v2-u32-list-r-r2-at-g: PART
example : verdict (ins "ld" ["global", "nc", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-global-nc-L2-cache-hint-u32-r-at-g-d: PART
example : verdict (ins "ld" ["global", "nc", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-weak-global-nc-u32-r-at-g
example : verdict (ins "ld" ["weak", "global", "nc", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-volatile-global-nc-u32-r-at-g
example : verdict (ins "ld" ["volatile", "global", "nc", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-relaxed-gpu-global-nc-u32-r-at-g
example : verdict (ins "ld" ["relaxed", "gpu", "global", "nc", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-nc-u32-r-at-g
example : verdict (ins "ld" ["nc", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-global-u32-proxy-readonly-r-at-g: PART: `.proxy::readonly` is PTX 9.4, which this ptxas does not know
example : verdict (ins "ld" ["global", "u32", "proxy::readonly"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-u32-proxy-readonly-r-at-g: PART: `.proxy::readonly` is PTX 9.4, which this ptxas does not know
example : verdict (ins "ld" ["u32", "proxy::readonly"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- ld-shared-u32-proxy-readonly-r-at-s
example : verdict (ins "ld" ["shared", "u32", "proxy::readonly"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-global-ca-L2-cache-hint-u32-r-at-g-d: PART
example : verdict (ins "ld" ["global", "ca", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-global-L1-evict-last-L2-cache-hint-L2-64B-u32-r-at-g-d: PART
example : verdict (ins "ld" ["global", "L1::evict_last", "L2::cache_hint", "L2::64B", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-acquire-gpu-global-L2-cache-hint-u32-r-at-g-d: PART
example : verdict (ins "ld" ["acquire", "gpu", "global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- ld-mmio-relaxed-sys-global-L2-cache-hint-u32-r-at-g-d
example : verdict (ins "ld" ["mmio", "relaxed", "sys", "global", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-const-L2-cache-hint-u32-r-at-c-d
example : verdict (ins "ld" ["const", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "c")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-param-L2-cache-hint-u32-r-at-pa-d
example : verdict (ins "ld" ["param", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "pa")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- ld-local-u32-r-at-minus4: STRICTER: a constant address is unsigned, 32 bits (6.4.1)
example : verdict (ins "ld" ["local", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.un .neg (.int 4)))]])
    = .invalid := by decide +kernel
-- ld-local-u32-r-at-4294967295: PART
example : verdict (ins "ld" ["local", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 4294967295))]])
    = .undefined := by decide +kernel
-- ld-local-u32-r-at-4294967296: STRICTER: a constant address is unsigned, 32 bits (6.4.1)
example : verdict (ins "ld" ["local", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 4294967296))]])
    = .invalid := by decide +kernel
-- ld-local-u32-r-at-1-5
example : verdict (ins "ld" ["local", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.float 1.5))]])
    = .invalid := by decide +kernel
-- ld-local-u32-p-at-5
example : verdict (ins "ld" ["local", "u32"] [.atom (.ident "%p"), .brackets [.atom (.imm (.int 5))]])
    = .invalid := by decide +kernel
-- ld-local-v2-u32-list-r-r2-at-16: PART
example : verdict (ins "ld" ["local", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .brackets [.atom (.imm (.int 16))]])
    = .undefined := by decide +kernel
-- ld-global-u32-r-g-at-r: PART
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .index (.ident "g") (.ident "%r")])
    = .undefined := by decide +kernel
-- ld-global-u32-r-d-at-4
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .index (.ident "%d") (.imm (.int 4))])
    = .invalid := by decide +kernel
-- ld-global-u32-r-g-at-minus1: PART
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .index (.ident "g") (.imm (.un .neg (.int 1)))])
    = .undefined := by decide +kernel
-- ld-global-u32-r-g-at-1-5
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .index (.ident "g") (.imm (.float 1.5))])
    = .invalid := by decide +kernel
-- ld-global-u32-r-k-at-1
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .index (.ident "k") (.imm (.int 1))])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-q-plus-4
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.sum "%q" (.int 4))]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-h-plus-4: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.sum "%h" (.int 4))]])
    = .undefined := by decide +kernel
-- ld-global-u32-r-at-s: `ptxas` rejects a 32-bit address register with global memory
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%s")]])
    = .invalid := by decide +kernel
-- ld-global-u32-r-at-b: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%b")]])
    = .undefined := by decide +kernel
-- ld-param-entry-u64-d-at-pbuf-plus-4
example : verdict (ins "ld" ["param::entry", "u64"] [.atom (.ident "%d"), .brackets [.atom (.sum "pbuf" (.int 4))]])
    = .accepted := by decide +kernel
-- ld-param-entry-u32-r-at-pa
example : verdict (ins "ld" ["param::entry", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "pa")]])
    = .invalid := by decide +kernel
-- ld-param-entry-u32-r-at-g
example : verdict (ins "ld" ["param::entry", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-param-u32-r-at-d: PART
example : verdict (ins "ld" ["param", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-param-func-u32-r-at-d: COARSE: `.param::func` in a kernel
example : verdict (ins "ld" ["param::func", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel


/-! ### An address register of less than 64 bits

The cases of `scripts/probes/instructions.sh` under the same names. A register of 32, 16
or 8 bits is extended with zeros (6.4.1); `ptxas` rejects one of 32 bits with global memory
and with a generic address under 64-bit addressing, and the decoder follows it. What the
loads do is in `Tests/Instructions/LdAddr.lean`. -/

-- ld-shared-r32
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.ident "%r2")]])
    = .accepted := by decide +kernel
-- ld-shared-b32-r32
example : verdict (ins "ld" ["shared", "b32"] [r "%r", .brackets [.atom (.ident "%r2")]])
    = .accepted := by decide +kernel
-- ld-shared-cta-r32-offset
example : verdict (ins "ld" ["shared::cta", "u32"] [r "%r", .brackets [.atom (.sum "%r2" (.int 8))]])
    = .accepted := by decide +kernel
-- ld-shared-cluster-r32
example : verdict (ins "ld" ["shared::cluster", "u32"] [r "%r", .brackets [.atom (.ident "%r2")]])
    = .accepted := by decide +kernel
-- ld-local-s32-negative
example : verdict (ins "ld" ["local", "u32"] [r "%r", .brackets [.atom (.sum "%s" (.un .neg (.int 4)))]])
    = .accepted := by decide +kernel
-- ld-const-b32-offset
example : verdict (ins "ld" ["const", "u32"] [r "%r", .brackets [.atom (.sum "%br" (.int 8))]])
    = .accepted := by decide +kernel
-- ld-shared-r32-offset-max
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.sum "%r2" (.int 2147483647))]])
    = .accepted := by decide +kernel
-- ld-shared-r32-offset-min
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.sum "%r2" (.un .neg (.int 2147483648)))]])
    = .accepted := by decide +kernel
-- ld-shared-r32-offset-too-large: STRICTER: an offset outside the signed 32-bit range
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.sum "%r2" (.int 2147483648))]])
    = .invalid := by decide +kernel
-- ld-param-r32: PART: `ld.param` through a register
example : verdict (ins "ld" ["param", "u32"] [r "%r", .brackets [.atom (.ident "%r2")]])
    = .undefined := by decide +kernel
-- ld-param-entry-r32: PART: `ld.param` through a register
example : verdict (ins "ld" ["param::entry", "u32"] [r "%r", .brackets [.atom (.sum "%r2" (.int 8))]])
    = .undefined := by decide +kernel
-- ld-generic-r32: `ptxas` rejects a 32-bit address register with a generic address
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.ident "%r2")]])
    = .invalid := by decide +kernel
-- ld-generic-s32-offset
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.sum "%s" (.int 4))]])
    = .invalid := by decide +kernel
-- ld-global-b32-offset
example : verdict (ins "ld" ["global", "u32"] [r "%r", .brackets [.atom (.sum "%br" (.int 4))]])
    = .invalid := by decide +kernel
-- ld-shared-v4-r32
example : verdict (ins "ld" ["shared", "v4", "u32"] [r "%v", .brackets [.atom (.sum "%r2" (.int 16))]])
    = .accepted := by decide +kernel
-- ld-local-v2-r32
example : verdict (ins "ld" ["local", "v2", "u32"] [r "%w", .brackets [.atom (.ident "%r2")]])
    = .accepted := by decide +kernel
-- ld-global-v2-r32
example : verdict (ins "ld" ["global", "v2", "u32"] [r "%w", .brackets [.atom (.ident "%r2")]])
    = .invalid := by decide +kernel
-- ld-shared-cluster-v2-r32: PART: a vector with `.shared::cluster`
example : verdict (ins "ld" ["shared::cluster", "v2", "u32"] [r "%w", .brackets [.atom (.ident "%r2")]])
    = .undefined := by decide +kernel
-- ld-shared-u16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.sum "%h" (.int 8))]])
    = .undefined := by decide +kernel
-- ld-shared-s16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.ident "%sh")]])
    = .undefined := by decide +kernel
-- ld-shared-b16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.ident "%bh")]])
    = .undefined := by decide +kernel
-- ld-generic-u16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.ident "%h")]])
    = .undefined := by decide +kernel
-- ld-const-u8: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["const", "u32"] [r "%r", .brackets [.atom (.sum "%b" (.int 8))]])
    = .undefined := by decide +kernel
-- ld-generic-u8: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "ld" ["u32"] [r "%r", .brackets [.atom (.ident "%b")]])
    = .undefined := by decide +kernel
-- ld-shared-float-register
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.ident "%f")]])
    = .invalid := by decide +kernel
-- ld-shared-b128-register
example : verdict (ins "ld" ["shared", "u32"] [r "%r", .brackets [.atom (.ident "%q")]])
    = .invalid := by decide +kernel

-- ld-proxy-readonly-shared: "may only be used with global state space or with generic addressing"
example : verdict (ins "ld" ["shared", "u32", "proxy::readonly"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-proxy-readonly-vector: the syntax has no vector with it
example : verdict (ins "ld" ["global", "v2", "u32", "proxy::readonly"] [r "%w", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-proxy-readonly-weak
example : verdict (ins "ld" ["weak", "global", "u32", "proxy::readonly"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel

-- ld-l2-evict-cache-operator: STRICTER: the syntax has the cache operator and the eviction
--   priorities on different lines
example : verdict (ins "ld" ["global", "L2::evict_last", "ca", "v8", "u32"]
      [.braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r"],
       .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-l1-evict-cache-operator
example : verdict (ins "ld" ["global", "L1::evict_last", "ca", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-param-entry-v8-u16: STRICTER: `.v8` goes with a 32-bit type and global memory
example : verdict (ins "ld" ["param::entry", "v8", "u16"]
      [.braces [.ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h"],
       .brackets [.atom (.ident "pbuf")]])
    = .invalid := by decide +kernel
-- ld-global-v8-u16
example : verdict (ins "ld" ["global", "v8", "u16"]
      [.braces [.ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h"],
       .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-param-func-cg-in-function: PART: `.param::func`
example : verdictInCallee [ins "ld" ["param::func", "cg", "u32"] [r "%x", .brackets [.atom (.ident "a")]]]
    = .undefined := by decide +kernel
-- ld-param-func-register-in-function: PART: `.param::func`
example : verdictInCallee [reg u64 "%rd", ins "ld" ["param::func", "u32"] [r "%x", .brackets [.atom (.ident "%rd")]]]
    = .undefined := by decide +kernel

-- ld-l2-evict-v8-u32: PART: a load of 256 bits
example : verdict (ins "ld" ["global", "L2::evict_last", "v8", "u32"] [.braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r"], .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-l2-evict-v8-u32-wide: STRICTER: "Operand d is vector of 8 registers with type specified with .type"
example : verdict (ins "ld" ["global", "L2::evict_last", "v8", "u32"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d", .ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-v8-u32-wide: PART: a load of 256 bits; without an eviction priority a wider register is taken
example : verdict (ins "ld" ["global", "v8", "u32"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d", .ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel

-- ld-cache-hint-generic-shared-var: STRICTER: ".level::cache_hint ... only supported for .global state space and for generic addressing where the address points to the .global state space"
example : verdict (ins "ld" ["L2::cache_hint", "u32"] [r "%r", .brackets [.atom (.ident "s")], r "%d"])
    = .invalid := by decide +kernel
-- ld-prefetch-generic-local-var: STRICTER: a prefetch size "with generic addressing where the address points to .global state space"
example : verdict (ins "ld" ["L2::64B", "u32"] [r "%r", .brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- ld-cache-hint-generic-global-var: PART: cache operators and hints
example : verdict (ins "ld" ["L2::cache_hint", "u32"] [r "%r", .brackets [.atom (.ident "g")], r "%d"])
    = .undefined := by decide +kernel
-- ld-relaxed-generic-local-var: STRICTER: .relaxed "with generic addressing where the address points to .global or .shared space"
example : verdict (ins "ld" ["relaxed", "cta", "u32"] [r "%r", .brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- ld-mmio-generic-shared-var: STRICTER: .mmio "with generic addressing where the address points to .global space"
example : verdict (ins "ld" ["mmio", "relaxed", "sys", "u32"] [r "%r", .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-relaxed-cache-hint-b128-shared-var: STRICTER: review, round 1; with `ptxas -O0` it fails with an internal error (C7907)
example : verdict (ins "ld" ["relaxed", "cta", "L1::no_allocate", "L2::cache_hint", "b128"] [r "%q", .brackets [.atom (.ident "s")], r "%d"])
    = .invalid := by decide +kernel

-- ld-type-first: STRICTER: the type is last in every syntax line
example : verdict (ins "ld" ["u32", "global"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-cop-before-space: STRICTER: `{.ss}{.cop}`
example : verdict (ins "ld" ["ca", "global", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-vector-before-cop: STRICTER: `{.cop}...{.vec}.type`
example : verdict (ins "ld" ["global", "v4", "ca", "u32"] [r "%v", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-prefetch-after-type: STRICTER: the type is last
example : verdict (ins "ld" ["global", "v4", "u32", "L2::64B"] [r "%v", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-space-before-relaxed: PART: a synchronization other than `.weak`; the order of an example of the section
example : verdict (ins "ld" ["global", "relaxed", "gpu", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-relaxed-before-space: PART: a synchronization other than `.weak`
example : verdict (ins "ld" ["relaxed", "gpu", "global", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-space-before-volatile: PART: a synchronization other than `.weak`; the order of an example of the section
example : verdict (ins "ld" ["local", "volatile", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-space-before-mmio: PART: a synchronization other than `.weak`; the order of an example of the section
example : verdict (ins "ld" ["global", "mmio", "relaxed", "sys", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-mmio-in-order: PART: a synchronization other than `.weak`
example : verdict (ins "ld" ["mmio", "relaxed", "sys", "global", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-v4-u64-generic-shared-var: STRICTER: a load of 256 bits "with generic addressing where address points to .global state space"
example : verdict (ins "ld" ["v4", "u64"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-v4-u64-generic-shared-var-offset: PART: a load of 256 bits; the sum of a name and an offset can be of another space
example : verdict (ins "ld" ["v4", "u64"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.sum "s" (.int 32))]])
    = .undefined := by decide +kernel
-- ld-l1-evict-generic-shared-var: STRICTER: an eviction priority is for global memory, as `ptxas` has it for a named space
example : verdict (ins "ld" ["L1::evict_last", "u32"] [r "%r", .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-cache-hint-generic-shared-var-offset: PART: cache operators and hints; the rule is on the name, and the sum can be of another space
example : verdict (ins "ld" ["L2::cache_hint", "u32"] [r "%r", .brackets [.atom (.sum "s" (.int 4))], r "%d"])
    = .undefined := by decide +kernel
-- ld-l2-evict-v4-u64-b128-list: STRICTER: the registers have the type of the instruction, asked before a 128-bit register in a list
example : verdict (ins "ld" ["global", "L2::evict_last", "v4", "u64"] [.braces [.ident "%q", .ident "%q", .ident "%q", .ident "%q"], .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel

-- ld-acquire-before-mmio: PART: `.acquire` with `.mmio` is PTX 9.3, which this ptxas does not know; the order of an example of the section
example : verdict (ins "ld" ["global", "acquire", "mmio", "sys", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-l2-before-l1-evict: PART: a load of 256 bits; the order of an example of the section
example : verdict (ins "ld" ["global", "L2::evict_last", "L1::evict_last", "v4", "u64"]
      [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- ld-relaxed-space-scope: STRICTER: neither the lines nor the examples put the space between the synchronization and its scope
example : verdict (ins "ld" ["relaxed", "global", "gpu", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- ld-space-before-weak: STRICTER: the examples put the space first only before another synchronization than `.weak`
example : verdict (ins "ld" ["global", "weak", "u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel

end PTX.Tests.Instructions.Ld
