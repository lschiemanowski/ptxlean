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
-- st-vector-list-constant: STRICTER: a constant is not an element of a source list (6.4.3, Notes), which `ptxas` takes
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .imm (.int 7)]])
    = .invalid := by decide +kernel
-- st-vector-list-constants: STRICTER: a constant is not an element of a source list (6.4.3, Notes), which `ptxas` takes
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.imm (.int 1), .imm (.int 2)]])
    = .invalid := by decide +kernel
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
-- st-vector-list-special: STRICTER: "Operand b must be in the .reg state space"; a special
--   register is in `.sreg`
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%laneid"]])
    = .invalid := by decide +kernel
-- st-vector-list-float-type: STRICTER: a scalar store refuses `.f32` for a `.u32` register
example : verdict (ins "st" ["global", "v2", "f32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- st-vector-list-component-constant
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%v" (some 1), .imm (.int 5)]])
    = .invalid := by decide +kernel
-- st-vector-list-int-constant-float
example : verdict (ins "st" ["global", "v2", "b32"] [.brackets [.atom (.ident "g")], .braces [.ident "%f", .imm (.int 5)]])
    = .invalid := by decide +kernel
-- st-vector-list-bits-float-constant: STRICTER: a constant is not an element of a source list (6.4.3, Notes), which `ptxas` takes
example : verdict (ins "st" ["global", "v2", "b32"] [.brackets [.atom (.ident "g")], .braces [.ident "%br", .imm (.f32Bits 0x3f800000)]])
    = .invalid := by decide +kernel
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

/-! ### Addresses, cache hints and cache policies

The candidates of the audit of 2026-11-29, each under the name of its probe, which is the
instruction spelled out. -/

-- st-global-u32-at-5-r
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-u32-at-5-p
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- st-global-u32-at-5-bucket
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.bucket)])
    = .invalid := by decide +kernel
-- st-global-u32-at-5-h
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- st-const-u32-at-5-r
example : verdict (ins "st" ["const", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-param-entry-u32-at-5-r
example : verdict (ins "st" ["param::entry", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-u32-g-at-4-r: PART
example : verdict (ins "st" ["global", "u32"] [.index (.ident "g") (.imm (.int 4)), .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-global-u32-g-at-4-p
example : verdict (ins "st" ["global", "u32"] [.index (.ident "g") (.imm (.int 4)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- st-shared-u32-g-at-4-r
example : verdict (ins "st" ["shared", "u32"] [.index (.ident "g") (.imm (.int 4)), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-u32-at-r-r: `ptxas` rejects a 32-bit address register with global memory
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "%r")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-u32-at-r-fd
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "%r")], .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- st-global-u32-at-r-h
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "%r")], .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- st-param-u32-at-5-r
example : verdict (ins "st" ["param", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-param-u32-g-at-4-r
example : verdict (ins "st" ["param", "u32"] [.index (.ident "g") (.imm (.int 4)), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-param-u32-pa-at-0-r: COARSE: the variable is not an array
example : verdict (ins "st" ["param", "u32"] [.index (.ident "pa") (.imm (.int 0)), .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-param-u32-at-pa-d: PART
example : verdict (ins "st" ["param", "u32"] [.brackets [.atom (.ident "pa")], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- st-global-v2-u32-at-5-list-r-r2
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.imm (.int 5))], .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- st-global-v2-u32-at-5-list-r-p
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.imm (.int 5))], .braces [.ident "%r", .ident "%p"]])
    = .invalid := by decide +kernel
-- st-global-v2-u32-g-at-4-list-r-laneid: STRICTER: a special register is not a source
example : verdict (ins "st" ["global", "v2", "u32"] [.index (.ident "g") (.imm (.int 4)), .braces [.ident "%r", .ident "%laneid"]])
    = .invalid := by decide +kernel
-- st-global-v2-u32-at-r-list-r-f
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "%r")], .braces [.ident "%r", .ident "%f"]])
    = .invalid := by decide +kernel
-- st-global-L2-cache-hint-u32-at-g-r-d: PART
example : verdict (ins "st" ["global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- st-global-L2-cache-hint-u32-at-g-r-r
example : verdict (ins "st" ["global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-L2-cache-hint-u32-at-g-r
example : verdict (ins "st" ["global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-L2-cache-hint-u32-at-g-p-d
example : verdict (ins "st" ["global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%p"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- st-global-L2-cache-hint-v2-u32-at-g-list-r-r2-d: PART
example : verdict (ins "st" ["global", "L2::cache_hint", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- st-shared-L2-cache-hint-u32-at-s-r-d
example : verdict (ins "st" ["shared", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "s")], .atom (.ident "%r"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- st-global-L2-cache-hint-L1-evict-last-u32-at-g-r-d: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["global", "L2::cache_hint", "L1::evict_last", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- st-global-L1-evict-last-u32-at-g-r: PART
example : verdict (ins "st" ["global", "L1::evict_last", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-global-L1-no-allocate-u32-at-g-r: PART
example : verdict (ins "st" ["global", "L1::no_allocate", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-global-L2-evict-last-u32-at-g-r
example : verdict (ins "st" ["global", "L2::evict_last", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-L2-evict-last-v4-u64-at-g-list-d-d-d-d: PART
example : verdict (ins "st" ["global", "L2::evict_last", "v4", "u64"] [.brackets [.atom (.ident "g")], .braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"]])
    = .undefined := by decide +kernel
-- st-shared-L1-evict-last-u32-at-s-r
example : verdict (ins "st" ["shared", "L1::evict_last", "u32"] [.brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-local-L1-evict-last-u32-at-l-r
example : verdict (ins "st" ["local", "L1::evict_last", "u32"] [.brackets [.atom (.ident "l")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-L1-evict-last-u32-at-g-r: PART
example : verdict (ins "st" ["L1::evict_last", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-global-wb-L1-evict-last-u32-at-g-r
example : verdict (ins "st" ["global", "wb", "L1::evict_last", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-cg-u32-at-g-r: PART
example : verdict (ins "st" ["global", "cg", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-global-cs-u32-at-g-r: PART
example : verdict (ins "st" ["global", "cs", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-global-wt-u32-at-g-r: PART
example : verdict (ins "st" ["global", "wt", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-shared-wb-u32-at-s-r: PART
example : verdict (ins "st" ["shared", "wb", "u32"] [.brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-local-wb-u32-at-l-r: PART
example : verdict (ins "st" ["local", "wb", "u32"] [.brackets [.atom (.ident "l")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-wb-u32-at-g-r: PART
example : verdict (ins "st" ["wb", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-volatile-global-wb-u32-at-g-r
example : verdict (ins "st" ["volatile", "global", "wb", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-volatile-global-L1-evict-last-u32-at-g-r
example : verdict (ins "st" ["volatile", "global", "L1::evict_last", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-relaxed-gpu-global-L1-evict-last-u32-at-g-r: PART
example : verdict (ins "st" ["relaxed", "gpu", "global", "L1::evict_last", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-relaxed-gpu-global-wb-u32-at-g-r
example : verdict (ins "st" ["relaxed", "gpu", "global", "wb", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-release-gpu-global-L2-cache-hint-u32-at-g-r-d: PART
example : verdict (ins "st" ["release", "gpu", "global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- st-volatile-global-L2-cache-hint-u32-at-g-r-d
example : verdict (ins "st" ["volatile", "global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- st-mmio-relaxed-sys-global-L1-evict-last-u32-at-g-r
example : verdict (ins "st" ["mmio", "relaxed", "sys", "global", "L1::evict_last", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-mmio-relaxed-sys-global-v2-u32-at-g-list-r-r2
example : verdict (ins "st" ["mmio", "relaxed", "sys", "global", "v2", "u32"] [.brackets [.atom (.ident "g")], .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- st-global-wb-L2-cache-hint-u32-at-g-r-d: PART
example : verdict (ins "st" ["global", "wb", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- st-L2-cache-hint-u32-at-g-r-d: PART
example : verdict (ins "st" ["L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- st-local-L2-cache-hint-u32-at-l-r-d
example : verdict (ins "st" ["local", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "l")], .atom (.ident "%r"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- st-global-L2-cache-hint-u32-at-g-r-5: PART
example : verdict (ins "st" ["global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.imm (.int 5))])
    = .undefined := by decide +kernel
-- st-global-L2-cache-hint-u32-at-g-r-bd: PART
example : verdict (ins "st" ["global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%bd")])
    = .undefined := by decide +kernel
-- st-global-L2-cache-hint-u32-at-g-r-fd
example : verdict (ins "st" ["global", "L2::cache_hint", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- st-local-u32-at-5-r: PART
example : verdict (ins "st" ["local", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- st-local-u32-at-5-p
example : verdict (ins "st" ["local", "u32"] [.brackets [.atom (.imm (.int 5))], .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- st-global-u32-at-q-r
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "%q")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- st-global-u32-at-h-r: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "%h")], .atom (.ident "%r")])
    = .undefined := by decide +kernel

/-! ### An address register of less than 64 bits

The cases of `scripts/probes/instructions.sh` under the same names. A register of 32, 16
or 8 bits is extended with zeros (6.4.1); `ptxas` rejects one of 32 bits with global memory
and with a generic address under 64-bit addressing, and the decoder follows it. What the
stores do is in `Tests/Instructions/StAddr.lean`. -/

-- st-shared-r32
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "%r2")], r "%r"])
    = .accepted := by decide +kernel
-- st-shared-b32-r32
example : verdict (ins "st" ["shared", "b32"] [.brackets [.atom (.ident "%br")], r "%r"])
    = .accepted := by decide +kernel
-- st-shared-cta-r32-offset
example : verdict (ins "st" ["shared::cta", "u32"] [.brackets [.atom (.sum "%r2" (.int 8))], r "%r"])
    = .accepted := by decide +kernel
-- st-shared-cluster-r32-offset
example : verdict (ins "st" ["shared::cluster", "u32"] [.brackets [.atom (.sum "%r2" (.int 8))], r "%r"])
    = .accepted := by decide +kernel
-- st-local-s32-negative
example : verdict (ins "st" ["local", "u32"] [.brackets [.atom (.sum "%s" (.un .neg (.int 4)))], r "%r"])
    = .accepted := by decide +kernel
-- st-local-r32-constant
example : verdict (ins "st" ["local", "u32"] [.brackets [.atom (.ident "%r2")], n 5])
    = .accepted := by decide +kernel
-- st-shared-r32-offset-max
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.sum "%r2" (.int 2147483647))], r "%r"])
    = .accepted := by decide +kernel
-- st-shared-r32-offset-min
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.sum "%r2" (.un .neg (.int 2147483648)))], r "%r"])
    = .accepted := by decide +kernel
-- st-shared-r32-offset-too-large: STRICTER: an offset outside the signed 32-bit range
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.sum "%r2" (.int 2147483648))], r "%r"])
    = .invalid := by decide +kernel
-- st-const-r32: stores to constant memory are illegal
example : verdict (ins "st" ["const", "u32"] [.brackets [.atom (.ident "%r2")], r "%r"])
    = .invalid := by decide +kernel
-- st-generic-r32: `ptxas` rejects a 32-bit address register with a generic address
example : verdict (ins "st" ["u32"] [.brackets [.atom (.ident "%r2")], r "%r"])
    = .invalid := by decide +kernel
-- st-generic-s32-offset
example : verdict (ins "st" ["u32"] [.brackets [.atom (.sum "%s" (.int 4))], r "%r"])
    = .invalid := by decide +kernel
-- st-global-b32-offset: `ptxas` rejects a 32-bit address register with global memory
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.sum "%br" (.int 4))], r "%r"])
    = .invalid := by decide +kernel
-- st-shared-v4-r32
example : verdict (ins "st" ["shared", "v4", "u32"] [.brackets [.atom (.sum "%r2" (.int 16))], r "%v"])
    = .accepted := by decide +kernel
-- st-shared-v4-r32-list
example : verdict (ins "st" ["shared", "v4", "u32"] [.brackets [.atom (.sum "%r2" (.int 16))], .braces [.ident "%r", .ident "%r", .ident "%r2", .ident "%r"]])
    = .accepted := by decide +kernel
-- st-local-v2-r32
example : verdict (ins "st" ["local", "v2", "u32"] [.brackets [.atom (.ident "%r2")], r "%w"])
    = .accepted := by decide +kernel
-- st-global-v2-r32
example : verdict (ins "st" ["global", "v2", "u32"] [.brackets [.atom (.ident "%r2")], r "%w"])
    = .invalid := by decide +kernel
-- st-generic-v2-r32
example : verdict (ins "st" ["v2", "u32"] [.brackets [.atom (.ident "%r2")], r "%w"])
    = .invalid := by decide +kernel
-- st-shared-cluster-v2-r32: PART: a vector with `.shared::cluster`
example : verdict (ins "st" ["shared::cluster", "v2", "u32"] [.brackets [.atom (.ident "%r2")], r "%w"])
    = .undefined := by decide +kernel
-- st-shared-u16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.sum "%h" (.int 8))], r "%r"])
    = .undefined := by decide +kernel
-- st-shared-s16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "%sh")], r "%r"])
    = .undefined := by decide +kernel
-- st-shared-b16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "%bh")], r "%r"])
    = .undefined := by decide +kernel
-- st-shared-v2-u16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["shared", "v2", "u32"] [.brackets [.atom (.sum "%h" (.int 8))], r "%w"])
    = .undefined := by decide +kernel
-- st-generic-u16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["u32"] [.brackets [.atom (.ident "%h")], r "%r"])
    = .undefined := by decide +kernel
-- st-global-u16: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["global", "u32"] [.brackets [.atom (.ident "%h")], r "%r"])
    = .undefined := by decide +kernel
-- st-shared-u8: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.sum "%b" (.int 8))], r "%r"])
    = .undefined := by decide +kernel
-- st-generic-u8: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["u32"] [.brackets [.atom (.ident "%b")], r "%r"])
    = .undefined := by decide +kernel
-- st-shared-float-register
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "%f")], r "%r"])
    = .invalid := by decide +kernel
-- st-shared-b128-register
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "%q")], r "%r"])
    = .invalid := by decide +kernel
-- st-shared-r32-predicate-source
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "%r2")], r "%p"])
    = .invalid := by decide +kernel
-- st-shared-r32-guard
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "%r2")], r "%r"] (gd "%p"))
    = .accepted := by decide +kernel

/-! ### The first sweep of the pilot's `st` (`units/9.7.10.11.marks`) -/

-- st-function-source: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "st" ["global", "u64"] [.brackets [.atom (.ident "g")], r "inc"])
    = .invalid := by decide +kernel
-- st-kernel-source: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "st" ["global", "u64"] [.brackets [.atom (.ident "g")], r "k"])
    = .invalid := by decide +kernel
-- st-variable-offset-source: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "st" ["global", "u64"] [.brackets [.atom (.ident "g")], .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- st-f64-single-constant: STRICTER: a single-precision constant keeps its 32-bit value (4.5.2)
example : verdict (ins "st" ["global", "f64"] [.brackets [.atom (.ident "g")], .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- st-l2-evict-cache-operator: STRICTER: the syntax has the cache operator and the eviction
--   priorities on different lines
example : verdict (ins "st" ["global", "L2::evict_last", "wb", "v8", "u32"] [.brackets [.atom (.ident "%d")], .braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r"]])
    = .invalid := by decide +kernel
-- st-l1-evict-cache-operator
example : verdict (ins "st" ["global", "L1::evict_last", "wb", "u32"] [.brackets [.atom (.ident "%d")], r "%r"])
    = .invalid := by decide +kernel
-- st-shared-v8-u16: STRICTER: `.v8` goes with a 32-bit type
example : verdict (ins "st" ["shared", "v8", "u16"] [.brackets [.atom (.ident "s")], .braces [.ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h", .ident "%h"]])
    = .invalid := by decide +kernel
-- st-global-v8-b8: STRICTER: `.v8` goes with a 32-bit type
example : verdict (ins "st" ["global", "v8", "b8"] [.brackets [.atom (.ident "g")], .braces [.ident "%b", .ident "%b", .ident "%b", .ident "%b", .ident "%b", .ident "%b", .ident "%b", .ident "%b"]])
    = .invalid := by decide +kernel
-- st-param-register-in-function: PART: `st.param` through a register
example : verdictInCallee [reg u64 "%rd", ins "st" ["param", "u32"] [.brackets [.atom (.ident "%rd")], r "%x"]]
    = .undefined := by decide +kernel
-- st-param-func-register-in-function: PART: `.param::func`
example : verdictInCallee [reg u64 "%rd", ins "st" ["param::func", "u32"] [.brackets [.atom (.ident "%rd")], r "%x"]]
    = .undefined := by decide +kernel
-- st-param-func-register-in-kernel: COARSE: `.param::func` in a kernel
example : verdict (ins "st" ["param::func", "u32"] [.brackets [.atom (.ident "%d")], r "%r"])
    = .undefined := by decide +kernel
-- st-param-register-in-kernel: COARSE: `st.param` through a register in a kernel
example : verdict (ins "st" ["param", "u32"] [.brackets [.atom (.ident "%d")], r "%r"])
    = .undefined := by decide +kernel
-- st-cache-hint-generic-shared: the cache hint goes with a generic address that points to
--   global memory, and `s` is `.shared` (`Quals.genericTo`); `ptxas` fails with an internal error
example : verdict (ins "st" ["L2::cache_hint", "b32"] [.brackets [.atom (.ident "s")], r "%r", r "%d"])
    = .invalid := by decide +kernel

/-! ### Review round 1 -/

-- st-cache-policy-component: PART: a component of a 64-bit vector register as the cache
--   policy (6.4.3)
example : verdict (ins "st" ["global", "L2::cache_hint", "b32"] [.brackets [.atom (.ident "g")], r "%r", sel "%vd" 0])
    = .undefined := by decide +kernel
-- st-cache-policy-component-32
example : verdict (ins "st" ["global", "L2::cache_hint", "b32"] [.brackets [.atom (.ident "g")], r "%r", sel "%w" 0])
    = .invalid := by decide +kernel
-- st-l2-evict-b128-list: STRICTER: with an L2 eviction priority the sources are registers
--   of the type
example : verdict (ins "st" ["global", "L2::evict_last", "v4", "u64"] [.brackets [.atom (.ident "g")], .braces [.ident "%q", .ident "%q", .ident "%q", .ident "%q"]])
    = .invalid := by decide +kernel
-- st-l2-evict-constant: STRICTER: registers, not a constant
example : verdict (ins "st" ["global", "L2::evict_last", "v4", "u64"] [.brackets [.atom (.ident "g")], .braces [.ident "%d", .imm (.int 1), .ident "%d", .ident "%d"]])
    = .invalid := by decide +kernel
-- st-l2-evict-sink: PART: a store of 256 bits
example : verdict (ins "st" ["global", "L2::evict_last", "v4", "u64"] [.brackets [.atom (.ident "g")], .braces [.ident "%d", .bucket, .ident "%d", .ident "%bd"]])
    = .undefined := by decide +kernel
-- st-v4-u64-b128-list: PART: a store of 256 bits
example : verdict (ins "st" ["global", "v4", "u64"] [.brackets [.atom (.ident "g")], .braces [.ident "%q", .ident "%q", .ident "%q", .ident "%q"]])
    = .undefined := by decide +kernel
-- st-shared-u8-offset: DEVICE: D31, an address register of 16 or 8 bits
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.sum "%b" (.int 1024))], r "%r"])
    = .undefined := by decide +kernel

/-! ### Review round 1: the order of the qualifiers, and qualifiers for global memory on a
generic address formed from `s` -/

def atv (x : String) : Operand := .brackets [.atom (.ident x)]
def r8 : Operand := .braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r", .ident "%r"]

-- st-type-first: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["u32", "global"] [atv "%d", r "%r"])
    = .invalid := by decide +kernel
-- st-cop-before-space: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["wb", "global", "u32"] [atv "%d", r "%r"])
    = .invalid := by decide +kernel
-- st-vector-before-cop: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["global", "v4", "wb", "u32"] [atv "%d", r "%v"])
    = .invalid := by decide +kernel
-- st-type-before-cop: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["global", "u32", "wb"] [atv "%d", r "%r"])
    = .invalid := by decide +kernel
-- st-scope-before-relaxed: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["gpu", "relaxed", "global", "u32"] [atv "%d", r "%r"])
    = .invalid := by decide +kernel
-- st-space-before-weak: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["global", "weak", "u32"] [atv "%d", r "%r"])
    = .invalid := by decide +kernel
-- st-space-before-relaxed: PART: a synchronization other than `.weak`; the order of an example of the section
example : verdict (ins "st" ["global", "relaxed", "sys", "u32"] [atv "%d", r "%r"])
    = .undefined := by decide +kernel
-- st-space-before-release: PART: a synchronization other than `.weak`; the order of an example of the section
example : verdict (ins "st" ["shared", "release", "cta", "u32"] [atv "%d", r "%r"])
    = .undefined := by decide +kernel
-- st-space-before-volatile: PART: a synchronization other than `.weak`; the order of an example of the section
example : verdict (ins "st" ["local", "volatile", "u32"] [atv "%d", r "%r"])
    = .undefined := by decide +kernel
-- st-space-before-mmio: PART: a synchronization other than `.weak`; the order of an example of the section
example : verdict (ins "st" ["global", "mmio", "relaxed", "sys", "u32"] [atv "%d", r "%r"])
    = .undefined := by decide +kernel
-- st-l2-before-l1: STRICTER: the syntax of `st` has the L1 eviction priority before the L2
--   one, and no example of 9.7.10.11 the other order
example : verdict (ins "st" ["global", "L2::evict_last", "L1::evict_first", "v8", "u32"] [atv "%d", r8])
    = .invalid := by decide +kernel
-- st-cache-hint-before-cop: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["global", "L2::cache_hint", "wb", "u32"] [atv "%d", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- st-vector-before-cache-hint: STRICTER: not in the order of the syntax lines, which `ptxas` takes
example : verdict (ins "st" ["global", "v2", "L2::cache_hint", "u32"] [atv "%d", r "%w", r "%d"])
    = .invalid := by decide +kernel
-- st-relaxed-space-scope: STRICTER: the space between the synchronization and its scope
example : verdict (ins "st" ["relaxed", "global", "gpu", "u32"] [atv "%d", r "%r"])
    = .invalid := by decide +kernel
-- st-release-before-mmio: PART: `.release` with `.mmio` is PTX 9.3, which this ptxas does not
--   know; the order of an example of the section
example : verdict (ins "st" ["global", "release", "mmio", "sys", "u32"] [atv "%d", r "%r"])
    = .undefined := by decide +kernel
-- st-weak-in-order
example : verdict (ins "st" ["weak", "global", "u32"] [atv "%d", r "%r"])
    = .accepted := by decide +kernel
-- st-relaxed-in-order: PART: a synchronization other than `.weak`
example : verdict (ins "st" ["relaxed", "gpu", "global", "u32"] [atv "%d", r "%r"])
    = .undefined := by decide +kernel
-- st-mmio-in-order: PART: a synchronization other than `.weak`
example : verdict (ins "st" ["mmio", "relaxed", "sys", "global", "u32"] [atv "%d", r "%r"])
    = .undefined := by decide +kernel
-- st-mmio-generic-shared: STRICTER: the qualifier goes with a generic address that points to global memory, and `s` is `.shared`
example : verdict (ins "st" ["mmio", "relaxed", "sys", "u32"] [atv "s", r "%r"])
    = .invalid := by decide +kernel
-- st-l1-evict-generic-shared: STRICTER: the qualifier goes with a generic address that points to global memory, and `s` is `.shared`
example : verdict (ins "st" ["L1::evict_last", "u32"] [atv "s", r "%r"])
    = .invalid := by decide +kernel
-- st-l2-evict-v8-generic-shared: STRICTER: the qualifier goes with a generic address that points to global memory, and `s` is `.shared`
example : verdict (ins "st" ["L2::evict_last", "v8", "u32"] [atv "s", r8])
    = .invalid := by decide +kernel
-- st-v8-generic-shared: STRICTER: the qualifier goes with a generic address that points to global memory, and `s` is `.shared`
example : verdict (ins "st" ["v8", "u32"] [atv "s", r8])
    = .invalid := by decide +kernel
-- st-v4-u64-generic-shared: STRICTER: the qualifier goes with a generic address that points to global memory, and `s` is `.shared`
example : verdict (ins "st" ["v4", "u64"] [atv "s", .braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"]])
    = .invalid := by decide +kernel
-- st-relaxed-generic-shared: PART: a synchronization other than `.weak`; `.relaxed` goes with `.shared`
example : verdict (ins "st" ["relaxed", "gpu", "u32"] [atv "s", r "%r"])
    = .undefined := by decide +kernel

/-! ### Review round 2 -/

-- st-shared-v4-list-constants: STRICTER: a constant is not an element of a source list
--   (6.4.3, Notes), which `ptxas` takes
example : verdict (ins "st" ["shared", "v4", "u32"] [atv "s", .braces [.ident "%r", .imm (.int 1), .ident "%r", .imm (.int 2)]])
    = .invalid := by decide +kernel
-- st-release-generic-local: STRICTER: `.release` goes with a generic address that points to
--   `.global` or `.shared` memory, and `l` is `.local` (`Quals.genericTo`)
example : verdict (ins "st" ["release", "gpu", "u32"] [atv "l", r "%r"])
    = .invalid := by decide +kernel
-- st-release-generic-shared: PART: a synchronization other than `.weak`
example : verdict (ins "st" ["release", "gpu", "u32"] [atv "s", r "%r"])
    = .undefined := by decide +kernel
-- st-shared-component-address: a component of a vector register as the address; `ptxas`:
--   "Parsing error near '.x': syntax error"
example : verdict (ins "st" ["shared", "u32"] [.brackets [.atom (.ident "%w" (some 0))], r "%r"])
    = .invalid := by decide +kernel

end PTX.Tests.Instructions.St
