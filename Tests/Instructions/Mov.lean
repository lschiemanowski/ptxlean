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
-- mov-nan-double-const: a double constant with `.f32` (also in `Tests/Instructions/Setp.lean`)
example : verdict (ins "mov" ["f32"] [r "%f", .const (.f64Bits 0x7ff8000000000000)])
    = .accepted := by decide +kernel
-- mov-f64-single-constant: STRICTER
example : verdict (ins "mov" ["f64"] [r "%fd", .const (.f32Bits 0x3f800000)]) = .invalid := by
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
-- mov-address
example : verdict (ins "mov" ["u64"] [r "%d", r "g"]) = .accepted := by decide +kernel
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
-- mov-address-offset
example : verdict (ins "mov" ["u64"] [r "%d", .atom (.sum "g" (.int 4))])
    = .accepted := by decide +kernel
-- mov-function-address
example : verdict (ins "mov" ["u64"] [r "%d", r "k"]) = .accepted := by decide +kernel
-- mov-function-address-s64: a signed type is allowed, with a warning
example : verdict (ins "mov" ["s64"] [r "%d", r "inc"]) = .accepted := by decide +kernel
-- mov-function-address-b64: STRICTER: "only `.u32` or `.u64` instruction types are
-- allowed"; `ptxas` takes `.b64`
example : verdict (ins "mov" ["b64"] [r "%bd", r "inc"]) = .invalid := by decide +kernel
-- mov-function-address-b32: STRICTER
example : verdict (ins "mov" ["b32"] [r "%br", r "inc"]) = .invalid := by decide +kernel
-- mov-function-address-u32: PART: a 32-bit type for a 64-bit address
example : verdict (ins "mov" ["u32"] [r "%r", r "k"]) = .undefined := by decide +kernel
-- mov-function-address-s32: PART
example : verdict (ins "mov" ["s32"] [r "%s", r "inc"]) = .undefined := by decide +kernel
-- mov-function-address-s16: PART: a signed type is allowed, and 16 bits are narrower than
-- an address
example : verdict (ins "mov" ["s16"] [r "%sh", r "inc"]) = .undefined := by decide +kernel
-- mov-function-address-f64: STRICTER
example : verdict (ins "mov" ["f64"] [r "%fd", r "k"]) = .invalid := by decide +kernel
-- mov-function-address-pred: STRICTER
example : verdict (ins "mov" ["pred"] [r "%p", r "k"]) = .invalid := by decide +kernel
-- Under `.address_size 32` a function's address with `.u32` is not defined either: the
-- model defines no 32-bit addressing.
example : verdictOn { moduleOf (ins "mov" ["u32"] [r "%r", r "k"]) with addressSize := some .a32 }
    = .undefined := by decide +kernel
-- mov-function-offset: rejected in linking
example : verdict (ins "mov" ["u64"] [r "%d", .atom (.sum "inc" (.int 4))])
    = .unlinked := by decide +kernel

/-! ### The address of a variable

The cases of `scripts/probes/instructions.sh` for the rules of the decoder on the address
of a variable, under the same names. -/

-- mov-u32-r-s: a 32-bit type for a space other than global memory
example : verdict (ins "mov" ["u32"] [r "%r", r "s"]) = .accepted := by decide +kernel
-- mov-s32-s-c
example : verdict (ins "mov" ["s32"] [r "%s", r "c"]) = .accepted := by decide +kernel
-- mov-b32-br-l
example : verdict (ins "mov" ["b32"] [r "%br", r "l"]) = .accepted := by decide +kernel
-- mov-u32-r-pbuf
example : verdict (ins "mov" ["u32"] [r "%r", r "pbuf"]) = .accepted := by decide +kernel
-- mov-u32-r-s-plus-4
example : verdict (ins "mov" ["u32"] [r "%r", .atom (.sum "s" (.int 4))]) = .accepted := by
  decide +kernel
-- mov-u32-r-g-plus-4: PART: a `.global` address does not fit 32 bits
example : verdict (ins "mov" ["u32"] [r "%r", .atom (.sum "g" (.int 4))]) = .undefined := by
  decide +kernel
-- mov-u32-r-g-plus-0: PART: the decoder does not tell `g+0` from `g`
example : verdict (ins "mov" ["u32"] [r "%r", .atom (.sum "g" (.int 0))]) = .undefined := by
  decide +kernel
-- mov-u16-h-s: PART: an address does not fit 16 bits
example : verdict (ins "mov" ["u16"] [r "%h", r "s"]) = .undefined := by decide +kernel
-- mov-u64-d-g-plus-2-32: an offset beyond 32 bits
example : verdict (ins "mov" ["u64"] [r "%d", .atom (.sum "g" (.int 4294967296))])
    = .accepted := by decide +kernel
-- mov-u64-d-s-minus-8
example : verdict (ins "mov" ["u64"] [r "%d", .atom (.sum "s" (.un .neg (.int 8)))])
    = .accepted := by decide +kernel
-- mov-u64-d-l-plus-2-40
example : verdict (ins "mov" ["u64"] [r "%d", .atom (.sum "l" (.int 1099511627792))])
    = .accepted := by decide +kernel
-- mov-u64-d-g-plus-float
example : verdict (ins "mov" ["u64"] [r "%d", .atom (.sum "g" (.float (3 / 2)))])
    = .invalid := by decide +kernel
-- mov-u32-r-s-at-1: PART: an array element
example : verdict (ins "mov" ["u32"] [r "%r", .index (.ident "s") (.imm (.int 1))])
    = .undefined := by decide +kernel
-- mov-callee-param: the address of a parameter of a device function
example : verdictInCallee [ins "mov" ["u32"] [r "%x", r "a"]] = .accepted := by decide +kernel
-- mov-callee-return-param
example : verdictInCallee [ins "mov" ["u32"] [r "%x", r "res"]] = .accepted := by
  decide +kernel
-- mov-texref: the decoder accepts it; it is refused when it runs (`Kernels`, below)
example : verdictWith [.var (tex .global "tx")] [ins "mov" ["u64"] [r "%d", r "tx"]]
    = .accepted := by decide +kernel
-- mov-surfref
example : verdictWith [.var { tex .global "sf" with type := .surfref }]
      [ins "mov" ["u64"] [r "%d", r "sf"]]
    = .accepted := by decide +kernel
-- mov-texref-u32: COARSE: the decoder does not see that the variable is opaque
example : verdictWith [.var (tex .global "tx")] [ins "mov" ["u32"] [r "%r", r "tx"]]
    = .undefined := by decide +kernel
-- Under 32-bit addressing the address of a variable is not defined.
example : verdictOn { moduleOf (ins "mov" ["u32"] [r "%r", r "s"]) with addressSize := some .a32 }
    = .undefined := by decide +kernel
-- A guarded `mov` of an address, and one into a component of a vector register: D1.
example : verdict (ins "mov" ["u32"] [r "%r", r "s"] (gd "%p")) = .accepted := by
  decide +kernel
example : verdict (ins "mov" ["u64"] [sel "%vd" 1, r "s"] (gd "%p")) = .undefined := by
  decide +kernel
example : verdict (ins "mov" ["u64"] [sel "%vd" 1, r "s"]) = .accepted := by decide +kernel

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
-- mov-u32-r-g: COARSE: ptxas rejects it under `.address_size 64`; the decoder cannot tell
-- `g` from `g+0`, which ptxas takes (`mov-u32-r-g-plus-0`), and says not defined of both
example : verdict (ins "mov" ["u32"] [.atom (.ident "%r"), .atom (.ident "g")])
    = .undefined := by decide +kernel
-- mov-f32-f-g
example : verdict (ins "mov" ["f32"] [.atom (.ident "%f"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-u64-d-l
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "l")])
    = .accepted := by decide +kernel
-- mov-u64-d-pa: a `.param` variable declared in the body: ptxas "Illegal to take address of parameter"; the rules around calls make the module invalid
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "pa")])
    = .invalid := by decide +kernel
-- mov-u64-d-s
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "s")])
    = .accepted := by decide +kernel
-- mov-u64-d-c
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "c")])
    = .accepted := by decide +kernel
-- mov-u64-d-pbuf
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "pbuf")])
    = .accepted := by decide +kernel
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
-- mov-b64-bd-g
example : verdict (ins "mov" ["b64"] [.atom (.ident "%bd"), .atom (.ident "g")])
    = .accepted := by decide +kernel
-- mov-s64-d-g
example : verdict (ins "mov" ["s64"] [.atom (.ident "%d"), .atom (.ident "g")])
    = .accepted := by decide +kernel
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
-- mov-u32-r-g-at-5: ptxas rejects a 32-bit address of an element of a `.global` array
-- under `.address_size 64`, and the decoder sees the form
example : verdict (ins "mov" ["u32"] [.atom (.ident "%r"), .index (.ident "g") (.imm (.int 5))])
    = .invalid := by decide +kernel
-- Under `.address_size 32` the form is PTX, and not defined.
example : verdictOn { moduleOf (ins "mov" ["u32"] [.atom (.ident "%r"), .index (.ident "g") (.imm (.int 5))])
      with addressSize := some .a32 }
    = .undefined := by decide +kernel
-- An element of a `.global` array with `.u64` stays not defined (array elements).
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .index (.ident "g") (.imm (.int 5))])
    = .undefined := by decide +kernel
-- mov-u64-d-pf: a `.param` variable declared in the body: ptxas "Illegal to take address of parameter"; the rules around calls make the module invalid
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "pf")])
    = .invalid := by decide +kernel
-- mov-u64-d-big: a `.param` variable declared in the body: ptxas "Illegal to take address of parameter"; the rules around calls make the module invalid
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "big")])
    = .invalid := by decide +kernel
-- mov-u64-d-n
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "n")])
    = .accepted := by decide +kernel
-- mov-u64-d-l-plus-4
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.sum "l" (.int 4))])
    = .accepted := by decide +kernel
-- mov-u64-d-g-plus-100
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.sum "g" (.int 100))])
    = .accepted := by decide +kernel
-- mov-u64-d-s-plus-4
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.sum "s" (.int 4))])
    = .accepted := by decide +kernel
-- mov-u64-bd-g
example : verdict (ins "mov" ["u64"] [.atom (.ident "%bd"), .atom (.ident "g")])
    = .accepted := by decide +kernel
-- mov-u64-fd-g
example : verdict (ins "mov" ["u64"] [.atom (.ident "%fd"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- mov-u64-r-g
example : verdict (ins "mov" ["u64"] [.atom (.ident "%r"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- if-p-mov-u64-d-g
example : verdict (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "g")] (gd "%p"))
    = .accepted := by decide +kernel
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


/-! ### Kernels

The kernels of `scripts/probes/mov.py` whose names begin with `model:`, run by the model,
under the same names. The probe checks relations between the addresses on the device; here
the layout is the model's (the windows of `Tests/Core/Variables.lean`): `g` at `0x100000`
in global memory, `c` at 0 in constant memory, `s` at `0x40` in shared memory, the
kernel's `l` at `0x100` and `__local_depot1` at `0x180` in local memory, the kernel
parameter `pbuf` at `0x10` in parameter memory, which holds the address of a host buffer
at `0x200000`. One thread. The registers `%a`, `%b`, `%o`, `%x`, `%y`, `%z`, `%t`, `%SP`,
`%SPL` are `.u64`, numbers 0 to 8; `%buf` holds the pointer, `%w` and `%r19` are `.u32`,
`%p` and `%q` `.pred`. -/

namespace Kernels

abbrev IForm := PTX.Instructions.Form

/-- The bytes of the constant array: 1, 8, 15, ... -/
def constBytes : List Nat := (List.range 64).map fun k => (7 * k + 1) % 256

def arr (space : StateSpace) (name : String) (size : Nat := 64) (init : List InitItem := []) :
    VarDecl :=
  { space, align := some 16, type := .data ⟨b8, 1⟩, name, dims := [some size], init }

def regNames : List String := ["%a", "%b", "%o", "%x", "%y", "%z", "%t", "%SP", "%SPL", "%buf"]

def items (body : List Stmt) : List Item :=
  [.var (arr .global "g"),
   .var (arr .const "c" (init := br (constBytes.map fun k => val (.int k)))),
   .var (arr .shared "s"), .var (tex .global "tx"),
   .func { kind := .entry, name := "k", params := [par u64 "pbuf"],
           body := some ([.decl (arr .local "l"), .decl (arr .local "__local_depot1" 32)] ++
             regNames.map (reg u64 ·) ++
             [reg u32 "%w", reg u32 "%r19", reg pred "%p", reg pred "%q",
              ins "ld" ["param", "u64"] [r "%buf", mem "pbuf"]] ++ body ++ [ret]) }]

def kernelVars (m : LModule IForm) : List LVar := (m.funcs.getLast?.map (·.vars)).getD []

/-- Where the model has the frame variables of the kernel. -/
def frameAt (v : LVar) : Option Region :=
  if v.name == "l" then some (Region.zeros 0x100 64)
  else if v.name == "__local_depot1" then some (Region.zeros 0x180 32)
  else none

def launch (m : LModule IForm) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [some ⟨0x100000, 64⟩, some ⟨0, 64⟩, some ⟨0x40, 64⟩, none],
                funcVars := [(kernelVars m).map fun _ => none], funcs := [0x80000000] },
    params := (kernelVars m).map fun v => if v.name == "pbuf" then some ⟨0x10, 8⟩ else none }

def start (m : LModule IForm) : Option Start :=
  ((launch m).layout.image m).bind fun img =>
    (img.global.alloc (Region.zeros 0x200000 64)).map fun global =>
      { args := [((List.range 8).map fun i => BitVec.ofNat 8 (0x200000 / 2 ^ (8 * i))).toArray],
        global, const := img.const, shared := [[Region.zeros 0x40 64]],
        frames := [[(kernelVars m).map frameAt]] }

/-- The run of the kernel by its thread as far as its `ret`: why it stopped, or the
registers `%a` to `%SPL`. -/
def run (body : List Stmt) : Option (Stop ⊕ List (Option Nat)) :=
  (link PTX.Instructions.decoder (modOf (items body))).toOption.bind fun m =>
    (start m).bind fun st => (Machine.init m (launch m) st).map fun M =>
      let steps := 1 + (body.filter fun s => match s with | .instr _ => true | _ => false).length
      match Run.exec PTX.Instructions.semantics m (List.replicate steps ⟨0, 0⟩) ⟨M, []⟩ with
      | .error e => .inl e
      | .ok s    =>
        .inr ((List.range 9).map fun i => (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨i, ⟨u64, 1⟩⟩).map BitVec.toNat)

def name (v : String) (off : Int := 0) : Operand :=
  if off == 0 then r v
  else if off > 0 then .atom (.sum v (.int off.toNat))
  else .atom (.sum v (.un .neg (.int (-off).toNat)))
def at' (reg : String) (off : Nat) : Operand := .brackets [.atom (.sum reg (.int off))]
def movA (t dst v : String) (off : Int := 0) (g : Option Guard := none) : Stmt :=
  ins "mov" [t] [r dst, name v off] g
def widen (dst : String) : Stmt := ins "cvt" ["u64", "u32"] [r dst, r "%w"]

/-- `model: SPACE` of the probe: the address with `.u64`, `.s64`, `.b64`, a load naming the
space through it; for global memory a load naming none; for the others `.u32`, `.s32`,
`.b32` widened, and a load through the first. -/
def spaceBody (space var : String) (stored : Option Nat) (load : Bool := true) : List Stmt :=
  (stored.map fun v => [ins "st" [space, "u64"] [at' var 8, n v]]).getD [] ++
  [movA "u64" "%a" var, movA "s64" "%x" var, movA "b64" "%y" var] ++
  (if load then [ins "ld" [space, "u64"] [r "%z", at' "%a" 8]] else []) ++
  (if space == "global" then [ins "ld" ["u64"] [r "%t", at' "%a" 8]]
   else [movA "u32" "%w" var, widen "%t", movA "s32" "%w" var, widen "%o",
         movA "b32" "%w" var, widen "%b"] ++
        (if load then [ins "ld" [space, "u64"] [r "%SP", at' "%t" 8]] else []))

-- model: global
example : run (spaceBody "global" "g" (some 0x1122334455667788))
    = some (.inr [some 0x100000, none, none, some 0x100000, some 0x100000,
        some 0x1122334455667788, some 0x1122334455667788, none, none]) := by decide +kernel
-- model: const: the bytes 8 to 15 of the initializer
example : run (spaceBody "const" "c" none)
    = some (.inr [some 0, some 0, some 0, some 0, some 0, some 0x6a635c554e474039, some 0,
        some 0x6a635c554e474039, none]) := by decide +kernel
-- model: shared
example : run (spaceBody "shared" "s" (some 0x0102030405060708))
    = some (.inr [some 0x40, some 0x40, some 0x40, some 0x40, some 0x40, some 0x0102030405060708,
        some 0x40, some 0x0102030405060708, none]) := by decide +kernel
-- model: local
example : run (spaceBody "local" "l" (some 0x7766554433221100))
    = some (.inr [some 0x100, some 0x100, some 0x100, some 0x100, some 0x100,
        some 0x7766554433221100, some 0x100, some 0x7766554433221100, none]) := by decide +kernel
-- model: param: the place of the kernel parameter in parameter memory
example : run (spaceBody "param" "pbuf" none (load := false))
    = some (.inr [some 0x10, some 0x10, some 0x10, some 0x10, some 0x10, none, some 0x10,
        none, none]) := by decide +kernel

/-- `model: offsets of VAR`: the address, then the address plus each offset with `.u64` and,
except for `g`, with `.u32` widened. Here only the registers `%a` (plain), `%b` and `%t`
(an offset), so one example for each offset. -/
def offsetBody (var : String) (off : Int) : List Stmt :=
  [movA "u64" "%a" var, movA "u64" "%b" var off] ++
  (if var == "g" then [] else [movA "u32" "%w" var off, widen "%t"])

/-- What the model gives for `var+off` with `.u64` and with `.u32`. -/
def offsetOf (var : String) (off : Int) : Option (Option Nat × Option Nat) :=
  match run (offsetBody var off) with
  | some (.inr regs) => some (regs[1]?.join, regs[6]?.join)
  | _ => none

def offsets : List Int :=
  [16, -8, 64, 2 ^ 32, -2 ^ 32, 2 ^ 40 + 16, 2 ^ 31, 2 ^ 32 - 8]

-- model: offsets of g: all 64 bits of the offset are added
example : offsets.map (offsetOf "g")
    = offsets.map fun k => some (some ((0x100000 + k) % 2 ^ 64).toNat, none) := by decide +kernel
-- model: offsets of s: the sum modulo 2^32, and `.u32` gives the same
example : offsets.map (offsetOf "s")
    = offsets.map fun k => some (some ((0x40 + k) % 2 ^ 32).toNat, some ((0x40 + k) % 2 ^ 32).toNat) := by
  decide +kernel
-- model: offsets of c
example : offsets.map (offsetOf "c")
    = offsets.map fun k => some (some (k % 2 ^ 32).toNat, some (k % 2 ^ 32).toNat) := by
  decide +kernel
-- model: offsets of l
example : offsets.map (offsetOf "l")
    = offsets.map fun k => some (some ((0x100 + k) % 2 ^ 32).toNat, some ((0x100 + k) % 2 ^ 32).toNat) := by
  decide +kernel
-- model: offsets of pbuf
example : offsets.map (offsetOf "pbuf")
    = offsets.map fun k => some (some ((0x10 + k) % 2 ^ 32).toNat, some ((0x10 + k) % 2 ^ 32).toNat) := by
  decide +kernel

-- model: compiled kernels: `mov.b32` of a `.shared` array widened and loaded through;
-- `mov.b64` of the local depot and a store through it; `mov.u64` of a `.global` variable
-- and a load through it.
example : run [ins "st" ["shared", "u64"] [at' "s" 8, n 77], ins "mov" ["b32"] [r "%r19", r "s"],
      ins "cvt" ["u64", "u32"] [r "%a", r "%r19"], ins "ld" ["shared", "u64"] [r "%x", at' "%a" 8],
      ins "mov" ["b64"] [r "%SPL", r "__local_depot1"],
      ins "st" ["local", "u64"] [at' "%SPL" 8, n 99],
      ins "ld" ["local", "u64"] [r "%y", at' "__local_depot1" 8],
      ins "st" ["global", "u64"] [at' "g" 16, n 55], movA "u64" "%b" "g",
      ins "ld" ["global", "u64"] [r "%t", at' "%b" 16]]
    = some (.inr [some 0x40, some 0x100000, none, some 77, some 99, none, some 55, none,
        some 0x180]) := by decide +kernel

-- model: guards: `%buf` is not zero
example : run [ins "setp" ["eq", "u64"] [r "%p", r "%buf", n 0],
      ins "setp" ["ne", "u64"] [r "%q", r "%buf", n 0],
      ins "mov" ["u64"] [r "%a", n 7], movA "u64" "%a" "s" 0 (gd "%p"),
      ins "mov" ["u64"] [r "%b", n 7], movA "u64" "%b" "s" 8 (gd "%q"), movA "u64" "%x" "s"]
    = some (.inr [some 7, some 0x48, none, some 0x40, none, none, none, none, none]) := by
  decide +kernel

/-- `cvta.SPACE.u64` of the address `mov` gives for the variable, into `%b`, and of the
variable itself, into `%x`: the generic address of the variable both times. -/
def cvtaBody (space var : String) : List Stmt :=
  [movA "u64" "%a" var, ins "cvta" [space, "u64"] [r "%b", r "%a"],
   ins "cvta" [space, "u64"] [r "%x", r var]]

/-- The two generic addresses of `cvtaBody`. -/
def cvtaOf (space var : String) : Option (Option Nat × Option Nat) :=
  match run (cvtaBody space var) with
  | some (.inr regs) => some (regs[1]?.join, regs[3]?.join)
  | _ => none

-- `cvta.space` of what `mov` gives is `cvta.space` of the variable, for each space with a
-- window (`const` at `0x10000`, `local` at `0x20000`, `shared` at `0x30000`, the kernel
-- parameters at `0x40000`, `Tests/Core/Variables.lean`).
example : [cvtaOf "const" "c", cvtaOf "local" "l", cvtaOf "shared" "s", cvtaOf "param" "pbuf"]
    = [some (some 0x10000, some 0x10000), some (some 0x20100, some 0x20100),
       some (some 0x30040, some 0x30040), some (some 0x40010, some 0x40010)] := by
  decide +kernel

-- The address of an opaque variable has no meaning in the model: the decoder cannot see
-- that `tx` is a `.texref`, and the instruction refuses when it runs.
example : run [movA "u64" "%a" "tx"]
    = some (.inl (.failed (.unsupported
        "mov: the address of an opaque variable (.texref, .samplerref, .surfref)"))) := by
  decide +kernel

end Kernels

end PTX.Tests.Instructions.Mov
