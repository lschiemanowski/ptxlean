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
-- mov-function-address-b64: PART: "only `.u32` or `.u64` instruction types are allowed";
-- `ptxas` takes `.b64`
example : verdict (ins "mov" ["b64"] [r "%bd", r "inc"]) = .undefined := by decide +kernel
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

/-! ### Vectors and addresses: the forms that are not defined, and their neighbours

The candidates of the audit of 2026-11-29, each under the name of its probe, which is the
instruction spelled out. `mov.vN.type` moves a vector to a vector (6.4.3); `mov` with a
bit type packs a vector into one value or unpacks it (9.7.10.4); none of these is defined,
and the decoder says which of them are PTX. -/

-- mov-v4-u32-v-v: PART
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .undefined := by decide +kernel
-- mov-v4-u32-v-r: STRICTER
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- mov-v4-u32-v-w
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-v2-u32-w-w: PART
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .atom (.ident "%w")])
    = .undefined := by decide +kernel
-- mov-v2-u32-w-v
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-v4-f32-v-v: STRICTER
example : verdict (ins "mov" ["v4", "f32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-v4-s32-v-v: PART
example : verdict (ins "mov" ["v4", "s32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .undefined := by decide +kernel
-- mov-v4-b32-v-v: PART
example : verdict (ins "mov" ["v4", "b32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .undefined := by decide +kernel
-- mov-v4-u32-v-1: STRICTER
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mov-v4-u32-v-list-r-r-r-r: PART
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r"]])
    = .undefined := by decide +kernel
-- mov-v4-u32-v-ntid: PART
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%ntid")])
    = .undefined := by decide +kernel
-- mov-v2-u32-w-tid
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .atom (.ident "%tid")])
    = .invalid := by decide +kernel
-- mov-v3-u32-v-tid
example : verdict (ins "mov" ["v3", "u32"] [.atom (.ident "%v"), .atom (.ident "%tid")])
    = .invalid := by decide +kernel
-- mov-v4-u16-v-tid
example : verdict (ins "mov" ["v4", "u16"] [.atom (.ident "%v"), .atom (.ident "%tid")])
    = .invalid := by decide +kernel
-- mov-v4-u32-tid-v
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%tid"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-v2-b32-vb-w: PART
example : verdict (ins "mov" ["v2", "b32"] [.atom (.ident "%vb"), .atom (.ident "%w")])
    = .undefined := by decide +kernel
-- mov-v2-u32-vb-w: PART
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%vb"), .atom (.ident "%w")])
    = .undefined := by decide +kernel
-- mov-v2-u32-w-vb: PART
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .atom (.ident "%vb")])
    = .undefined := by decide +kernel
-- mov-v2-u64-vd-vd: PART
example : verdict (ins "mov" ["v2", "u64"] [.atom (.ident "%vd"), .atom (.ident "%vd")])
    = .undefined := by decide +kernel
-- mov-v2-b64-vd-vd: PART
example : verdict (ins "mov" ["v2", "b64"] [.atom (.ident "%vd"), .atom (.ident "%vd")])
    = .undefined := by decide +kernel
-- mov-v2-b16-vh-vh: PART
example : verdict (ins "mov" ["v2", "b16"] [.atom (.ident "%vh"), .atom (.ident "%vh")])
    = .undefined := by decide +kernel
-- mov-v2-u8-w-w
example : verdict (ins "mov" ["v2", "u8"] [.atom (.ident "%w"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-v4-u32-v-laneid: STRICTER
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- mov-v4-u32-bucket-v
example : verdict (ins "mov" ["v4", "u32"] [.atom (.bucket), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- if-p-mov-v4-u32-v-v: PART
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%v")] (gd "%p"))
    = .undefined := by decide +kernel
-- mov-v4-u32-v-v-x: STRICTER
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%v" (some 0))])
    = .invalid := by decide +kernel
-- mov-u32-v-v
example : verdict (ins "mov" ["u32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-u32-w-r
example : verdict (ins "mov" ["u32"] [.atom (.ident "%w"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- mov-b64-bd-w: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%bd"), .atom (.ident "%w")])
    = .undefined := by decide +kernel
-- mov-b64-fd-w: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%fd"), .atom (.ident "%w")])
    = .undefined := by decide +kernel
-- mov-b64-d-v
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-b32-r-w
example : verdict (ins "mov" ["b32"] [.atom (.ident "%r"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-b32-r-vh: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%r"), .atom (.ident "%vh")])
    = .undefined := by decide +kernel
-- mov-b32-br-vh: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%br"), .atom (.ident "%vh")])
    = .undefined := by decide +kernel
-- mov-b64-w-d: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%w"), .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- mov-b64-vb-d: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%vb"), .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- mov-b128-q-vd: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.ident "%vd")])
    = .undefined := by decide +kernel
-- mov-b128-q-v: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.ident "%v")])
    = .undefined := by decide +kernel
-- mov-b128-vd-q: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%vd"), .atom (.ident "%q")])
    = .undefined := by decide +kernel
-- mov-u64-d-w
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-f64-fd-w
example : verdict (ins "mov" ["f64"] [.atom (.ident "%fd"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-b64-d-list-r-r2-r
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .ident "%r2", .ident "%r"]])
    = .invalid := by decide +kernel
-- mov-b64-d-list-h-h
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%h", .ident "%h"]])
    = .invalid := by decide +kernel
-- mov-b64-d-list-h-h-h-h: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%h", .ident "%h", .ident "%h", .ident "%h"]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-d: STRICTER
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%d"]])
    = .invalid := by decide +kernel
-- mov-b32-r-list-h-h: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%r"), .braces [.ident "%h", .ident "%h"]])
    = .undefined := by decide +kernel
-- mov-b32-br-list-h-sh: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%br"), .braces [.ident "%h", .ident "%sh"]])
    = .undefined := by decide +kernel
-- mov-b32-br-list-h-bh: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%br"), .braces [.ident "%h", .ident "%bh"]])
    = .undefined := by decide +kernel
-- mov-b32-br-list-fh-fh: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%br"), .braces [.ident "%fh", .ident "%fh"]])
    = .undefined := by decide +kernel
-- mov-b32-r-list-b-b-b-b: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%r"), .braces [.ident "%b", .ident "%b", .ident "%b", .ident "%b"]])
    = .undefined := by decide +kernel
-- mov-b32-f-list-h-h: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%f"), .braces [.ident "%h", .ident "%h"]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-f-f: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-r-f
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .ident "%f"]])
    = .invalid := by decide +kernel
-- mov-b64-d-list-r-s: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .ident "%s"]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-r-1: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .imm (.int 1)]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-1-2: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.imm (.int 1), .imm (.int 2)]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-r-bucket
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .bucket]])
    = .invalid := by decide +kernel
-- mov-b64-d-list-v-x-v-y: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%v" (some 0), .ident "%v" (some 1)]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-r-laneid: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .ident "%laneid"]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-p-p2
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%p", .ident "%p2"]])
    = .invalid := by decide +kernel
-- mov-b64-p-list-r-r2
example : verdict (ins "mov" ["b64"] [.atom (.ident "%p"), .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-b64-bucket-list-r-r2
example : verdict (ins "mov" ["b64"] [.atom (.bucket), .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-b64-r-list-r-r2
example : verdict (ins "mov" ["b64"] [.atom (.ident "%r"), .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-b64-list-r-f-d
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%f"], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-bucket-d: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .bucket], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- mov-b64-list-bucket-bucket-d
example : verdict (ins "mov" ["b64"] [.braces [.bucket, .bucket], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-r2-5: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.imm (.int 5))])
    = .undefined := by decide +kernel
-- mov-b64-list-r-r2-r
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-r2-fd: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%fd")])
    = .undefined := by decide +kernel
-- mov-b64-list-r-r2-w
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-r2-list-r-r2
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-b64-list-h-h-h-h-d: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%h", .ident "%h", .ident "%h", .ident "%h"], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- mov-b64-list-v-x-v-y-d: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%v" (some 0), .ident "%v" (some 1)], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- mov-b64-list-r-r-d: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r"], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- mov-b32-list-h-h-r: PART
example : verdict (ins "mov" ["b32"] [.braces [.ident "%h", .ident "%h"], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- mov-b32-list-b-b-b-b-r: PART
example : verdict (ins "mov" ["b32"] [.braces [.ident "%b", .ident "%b", .ident "%b", .ident "%b"], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- mov-b128-q-list-d-d: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .braces [.ident "%d", .ident "%d"]])
    = .undefined := by decide +kernel
-- mov-b128-q-list-r-r-r-r: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r"]])
    = .undefined := by decide +kernel
-- mov-b128-list-d-d-q: PART
example : verdict (ins "mov" ["b128"] [.braces [.ident "%d", .ident "%d"], .atom (.ident "%q")])
    = .undefined := by decide +kernel
-- mov-b16-bh-list-b-b: PART
example : verdict (ins "mov" ["b16"] [.atom (.ident "%bh"), .braces [.ident "%b", .ident "%b"]])
    = .undefined := by decide +kernel
-- mov-b16-h-list-b-b: PART
example : verdict (ins "mov" ["b16"] [.atom (.ident "%h"), .braces [.ident "%b", .ident "%b"]])
    = .undefined := by decide +kernel
-- mov-u64-d-list-r-r2
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-u32-r-list-h-h
example : verdict (ins "mov" ["u32"] [.atom (.ident "%r"), .braces [.ident "%h", .ident "%h"]])
    = .invalid := by decide +kernel
-- mov-f64-fd-list-r-r2
example : verdict (ins "mov" ["f64"] [.atom (.ident "%fd"), .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-s64-d-list-r-r2
example : verdict (ins "mov" ["s64"] [.atom (.ident "%d"), .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-b8-b-list-b
example : verdict (ins "mov" ["b8"] [.atom (.ident "%b"), .braces [.ident "%b"]])
    = .invalid := by decide +kernel
-- if-p-mov-b64-d-list-r-r2: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .ident "%r2"]] (gd "%p"))
    = .undefined := by decide +kernel
-- if-p-mov-b64-list-r-r2-d: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%d")] (gd "%p"))
    = .undefined := by decide +kernel
-- mov-b64-d-list-g-g
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "g", .ident "g"]])
    = .invalid := by decide +kernel
-- mov-b64-d-list-r
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r"]])
    = .invalid := by decide +kernel
-- mov-b128-q-d
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mov-b128-q-1: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.imm (.int 1))])
    = .undefined := by decide +kernel
-- mov-b128-d-q
example : verdict (ins "mov" ["b128"] [.atom (.ident "%d"), .atom (.ident "%q")])
    = .invalid := by decide +kernel
-- mov-b128-q-tid: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.ident "%tid")])
    = .undefined := by decide +kernel
-- if-p-mov-b128-q-q: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.ident "%q")] (gd "%p"))
    = .undefined := by decide +kernel
-- mov-u32-v-x-k: PART
example : verdict (ins "mov" ["u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "k")])
    = .undefined := by decide +kernel
-- mov-u8-b-k
example : verdict (ins "mov" ["u8"] [.atom (.ident "%b"), .atom (.ident "k")])
    = .invalid := by decide +kernel
-- mov-b128-q-k: STRICTER
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.ident "k")])
    = .invalid := by decide +kernel
-- mov-u32-r-g: PART: valid with 32-bit addressing, which the target of the probe does not have
example : verdict (ins "mov" ["u32"] [.atom (.ident "%r"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-f32-f-g
example : verdict (ins "mov" ["f32"] [.atom (.ident "%f"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-u64-d-l: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "l")])
    = .undefined := by decide +kernel
-- mov-u64-d-pa: COARSE: a `.param` variable that is not a parameter
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "pa")])
    = .undefined := by decide +kernel
-- mov-u64-d-s: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "s")])
    = .undefined := by decide +kernel
-- mov-u64-d-c: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "c")])
    = .undefined := by decide +kernel
-- mov-u64-d-pbuf: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "pbuf")])
    = .undefined := by decide +kernel
-- mov-pred-p-g
example : verdict (ins "mov" ["pred"] [.atom (.ident "%p"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-u16-h-g: PART
example : verdict (ins "mov" ["u16"] [.atom (.ident "%h"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-u64-bucket-g
example : verdict (ins "mov" ["u64"] [.atom (.bucket), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-u64-v-x-g
example : verdict (ins "mov" ["u64"] [.atom (.ident "%v" (some 0)), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-v4-u32-list-r-r2-r-r2-v: PART
example : verdict (ins "mov" ["v4", "u32"] [.braces [.ident "%r", .ident "%r2", .ident "%r", .ident "%r2"], .atom (.ident "%v")])
    = .undefined := by decide +kernel
-- mov-v4-f32-list-f-f-f-f-v: STRICTER
example : verdict (ins "mov" ["v4", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-v4-u32-list-r-r2-v
example : verdict (ins "mov" ["v4", "u32"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-v2-u32-list-r-r2-w: PART
example : verdict (ins "mov" ["v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%w")])
    = .undefined := by decide +kernel
-- mov-v2-u32-list-r-bucket-w: PART
example : verdict (ins "mov" ["v2", "u32"] [.braces [.ident "%r", .bucket], .atom (.ident "%w")])
    = .undefined := by decide +kernel
-- mov-v2-u32-list-r-r2-list-r-r2: PART
example : verdict (ins "mov" ["v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .braces [.ident "%r", .ident "%r2"]])
    = .undefined := by decide +kernel
-- mov-v2-u32-w-list-r-r2: PART
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .braces [.ident "%r", .ident "%r2"]])
    = .undefined := by decide +kernel
-- mov-v2-u32-w-list-r-1: PART
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .braces [.ident "%r", .imm (.int 1)]])
    = .undefined := by decide +kernel
-- mov-v2-u32-w-list-r-f
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .braces [.ident "%r", .ident "%f"]])
    = .invalid := by decide +kernel
-- mov-v2-u32-w-list-h-h
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .braces [.ident "%h", .ident "%h"]])
    = .invalid := by decide +kernel
-- mov-v2-u32-w-list-r-r2-r-r2
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .braces [.ident "%r", .ident "%r2", .ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-v2-u32-list-r-r2-d
example : verdict (ins "mov" ["v2", "u32"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mov-v2-u32-r-w
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%r"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-v2-u32-d-w
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%d"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-v2-u32-w-d
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mov-v2-u32-w-1-5
example : verdict (ins "mov" ["v2", "u32"] [.atom (.ident "%w"), .atom (.imm (.float 1.5))])
    = .invalid := by decide +kernel
-- mov-v2-f32-w-w: STRICTER
example : verdict (ins "mov" ["v2", "f32"] [.atom (.ident "%w"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-v2-f32-vb-vb: PART
example : verdict (ins "mov" ["v2", "f32"] [.atom (.ident "%vb"), .atom (.ident "%vb")])
    = .undefined := by decide +kernel
-- mov-v2-u64-w-w
example : verdict (ins "mov" ["v2", "u64"] [.atom (.ident "%w"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-v2-u64-vd-w
example : verdict (ins "mov" ["v2", "u64"] [.atom (.ident "%vd"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-v2-pred-w-w
example : verdict (ins "mov" ["v2", "pred"] [.atom (.ident "%w"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-v4-u32-v-nctaid: PART
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%nctaid")])
    = .undefined := by decide +kernel
-- mov-v4-u16-list-h-h-h-h-tid: PART
example : verdict (ins "mov" ["v4", "u16"] [.braces [.ident "%h", .ident "%h", .ident "%h", .ident "%h"], .atom (.ident "%tid")])
    = .undefined := by decide +kernel
-- mov-v4-u32-v-g
example : verdict (ins "mov" ["v4", "u32"] [.atom (.ident "%v"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-v4-v4-u32-v-v
example : verdict (ins "mov" ["v4", "v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-v2-v4-u32-v-v
example : verdict (ins "mov" ["v2", "v4", "u32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-v8-u32-v-v
example : verdict (ins "mov" ["v8", "u32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- mov-v2-b128-vd-vd
example : verdict (ins "mov" ["v2", "b128"] [.atom (.ident "%vd"), .atom (.ident "%vd")])
    = .invalid := by decide +kernel
-- mov-b64-d-list-1-0-2-0
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.imm (.float 1.0), .imm (.float 2.0)]])
    = .invalid := by decide +kernel
-- mov-b64-d-list-r-1-0
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .imm (.float 1.0)]])
    = .invalid := by decide +kernel
-- mov-b64-d-list-r-0x100000000: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .imm (.int 0x100000000)]])
    = .undefined := by decide +kernel
-- mov-b32-r-list-h-0x10000: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%r"), .braces [.ident "%h", .imm (.int 0x10000)]])
    = .undefined := by decide +kernel
-- mov-b32-r-list-h-65535: PART
example : verdict (ins "mov" ["b32"] [.atom (.ident "%r"), .braces [.ident "%h", .imm (.int 65535)]])
    = .undefined := by decide +kernel
-- mov-b64-d-list-r-minus1: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%r", .imm (.un .neg (.int 1))]])
    = .undefined := by decide +kernel
-- mov-b64-list-r-r2-1-5: PART
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.imm (.float 1.5))])
    = .undefined := by decide +kernel
-- mov-b64-list-r-r2-laneid
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-r2-tid
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "%tid")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-laneid-d: STRICTER
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%laneid"], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-1-d
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .imm (.int 1)], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mov-b64-d-tid
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .atom (.ident "%tid")])
    = .invalid := by decide +kernel
-- mov-b128-q-ntid: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.ident "%ntid")])
    = .undefined := by decide +kernel
-- mov-b64-d-list-w-x-w-y: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "%w" (some 0), .ident "%w" (some 1)]])
    = .undefined := by decide +kernel
-- mov-b64-w-w
example : verdict (ins "mov" ["b64"] [.atom (.ident "%w"), .atom (.ident "%w")])
    = .invalid := by decide +kernel
-- mov-b64-w-list-r-r2
example : verdict (ins "mov" ["b64"] [.atom (.ident "%w"), .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- mov-b64-vd-d
example : verdict (ins "mov" ["b64"] [.atom (.ident "%vd"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mov-b128-vd-vd
example : verdict (ins "mov" ["b128"] [.atom (.ident "%vd"), .atom (.ident "%vd")])
    = .invalid := by decide +kernel
-- mov-b128-q-list-d
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .braces [.ident "%d"]])
    = .invalid := by decide +kernel
-- mov-b128-q-list-d-bd: PART
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .braces [.ident "%d", .ident "%bd"]])
    = .undefined := by decide +kernel
-- mov-b128-q-list-d-fd
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .braces [.ident "%d", .ident "%fd"]])
    = .invalid := by decide +kernel
-- mov-b128-list-d-bucket-q: PART
example : verdict (ins "mov" ["b128"] [.braces [.ident "%d", .bucket], .atom (.ident "%q")])
    = .undefined := by decide +kernel
-- mov-b128-list-r-r-r-r-q: PART
example : verdict (ins "mov" ["b128"] [.braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r"], .atom (.ident "%q")])
    = .undefined := by decide +kernel
-- mov-b128-list-h-h-q
example : verdict (ins "mov" ["b128"] [.braces [.ident "%h", .ident "%h"], .atom (.ident "%q")])
    = .invalid := by decide +kernel
-- mov-b128-list-d-d-5: PART
example : verdict (ins "mov" ["b128"] [.braces [.ident "%d", .ident "%d"], .atom (.imm (.int 5))])
    = .undefined := by decide +kernel
-- mov-b8-b-b
example : verdict (ins "mov" ["b8"] [.atom (.ident "%b"), .atom (.ident "%b")])
    = .invalid := by decide +kernel
-- mov-b16-bh-vh
example : verdict (ins "mov" ["b16"] [.atom (.ident "%bh"), .atom (.ident "%vh")])
    = .invalid := by decide +kernel
-- mov-b16-list-b-b-bh: PART
example : verdict (ins "mov" ["b16"] [.braces [.ident "%b", .ident "%b"], .atom (.ident "%bh")])
    = .undefined := by decide +kernel
-- mov-b16-list-b-b-h: PART
example : verdict (ins "mov" ["b16"] [.braces [.ident "%b", .ident "%b"], .atom (.ident "%h")])
    = .undefined := by decide +kernel
-- mov-b32-list-b-b-b-b-f: PART
example : verdict (ins "mov" ["b32"] [.braces [.ident "%b", .ident "%b", .ident "%b", .ident "%b"], .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- mov-b32-vb-r
example : verdict (ins "mov" ["b32"] [.atom (.ident "%vb"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-r2-g: STRICTER
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-b64-list-r-r2-k: STRICTER
example : verdict (ins "mov" ["b64"] [.braces [.ident "%r", .ident "%r2"], .atom (.ident "k")])
    = .invalid := by decide +kernel
-- mov-b64-d-list-k-k
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.ident "k", .ident "k"]])
    = .invalid := by decide +kernel
-- mov-b64-d-list-not-p-not-p
example : verdict (ins "mov" ["b64"] [.atom (.ident "%d"), .braces [.not "%p", .not "%p"]])
    = .invalid := by decide +kernel
-- mov-f64-fd-g
example : verdict (ins "mov" ["f64"] [.atom (.ident "%fd"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-b64-bd-g: PART
example : verdict (ins "mov" ["b64"] [.atom (.ident "%bd"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-s64-d-g: PART
example : verdict (ins "mov" ["s64"] [.atom (.ident "%d"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-b32-br-g: PART: valid with 32-bit addressing, which the target of the probe does not have
example : verdict (ins "mov" ["b32"] [.atom (.ident "%br"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-s32-s-g: PART: valid with 32-bit addressing, which the target of the probe does not have
example : verdict (ins "mov" ["s32"] [.atom (.ident "%s"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-b16-bh-g: PART
example : verdict (ins "mov" ["b16"] [.atom (.ident "%bh"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-u64-d-g-at-5: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .index (.ident "g") (.imm (.int 5))])
    = .undefined := by decide +kernel
-- mov-u64-d-g-at-100: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .index (.ident "g") (.imm (.int 100))])
    = .undefined := by decide +kernel
-- mov-u32-r-g-at-5: PART: valid with 32-bit addressing, which the target of the probe does not have
example : verdict (ins "mov" ["u32"] [.atom (.ident "%r"), .index (.ident "g") (.imm (.int 5))])
    = .undefined := by decide +kernel
-- mov-u64-d-pf: COARSE: a `.param` variable that is not a parameter
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "pf")])
    = .undefined := by decide +kernel
-- mov-u64-d-big: COARSE: a `.param` variable that is not a parameter
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "big")])
    = .undefined := by decide +kernel
-- mov-u64-d-n: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "n")])
    = .undefined := by decide +kernel
-- mov-u64-d-l-plus-4: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.sum "l" (.int 4))])
    = .undefined := by decide +kernel
-- mov-u64-d-g-plus-100: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.sum "g" (.int 100))])
    = .undefined := by decide +kernel
-- mov-u64-d-s-plus-4: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.sum "s" (.int 4))])
    = .undefined := by decide +kernel
-- mov-u64-bd-g: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%bd"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-u64-fd-g
example : verdict (ins "mov" ["u64"] [.atom (.ident "%fd"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-u64-r-g
example : verdict (ins "mov" ["u64"] [.atom (.ident "%r"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- if-p-mov-u64-d-g: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "g")] (gd "%p"))
    = .undefined := by decide +kernel
-- mov-b128-q-g: STRICTER
example : verdict (ins "mov" ["b128"] [.atom (.ident "%q"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-u64-d-at-g
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- mov-pred-p-r
example : verdict (ins "mov" ["pred"] [.atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- mov-u64-d-p
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- mov-u64-d-g-at-r: PART
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .index (.ident "g") (.ident "%r")])
    = .undefined := by decide +kernel
-- mov-u64-d-d-at-4
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .index (.ident "%d") (.imm (.int 4))])
    = .invalid := by decide +kernel
-- mov-u64-d-k-at-1
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .index (.ident "k") (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mov-u64-p-g-at-4
example : verdict (ins "mov" ["u64"] [.atom (.ident "%p"), .index (.ident "g") (.imm (.int 4))])
    = .invalid := by decide +kernel
-- mov-f64-fd-g-at-4
example : verdict (ins "mov" ["f64"] [.atom (.ident "%fd"), .index (.ident "g") (.imm (.int 4))])
    = .invalid := by decide +kernel
-- mov-u64-bucket-g-at-4
example : verdict (ins "mov" ["u64"] [.atom (.bucket), .index (.ident "g") (.imm (.int 4))])
    = .invalid := by decide +kernel

end PTX.Tests.Instructions.Mov
