module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `or` (9.7.9.2)

What the decoder of `PTXLean/Instructions/Or.lean` says, with one example for each probe
on `or` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from
which version and on which targets they are there; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/OrVectors.lean`, which
`scripts/probes/or-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Or

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .pred, .b16, .b32, .b64 }`, and no other modifier. -/

-- or-pred: an example of the section, `or.pred p,q,r;`
example : verdict (ins "or" ["pred"] [r "%p", r "%p", r "%p2"]) = .accepted := by decide +kernel
-- or-b16
example : verdict (ins "or" ["b16"] [r "%bh", r "%bh", r "%bh"]) = .accepted := by decide +kernel
-- or-b32
example : verdict (ins "or" ["b32"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- or-b64
example : verdict (ins "or" ["b64"] [r "%bd", r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- or-b8
example : verdict (ins "or" ["b8"] [r "%b", r "%b", r "%b"]) = .invalid := by decide +kernel
-- or-b128
example : verdict (ins "or" ["b128"] [r "%q", r "%q", r "%q"]) = .invalid := by decide +kernel
-- or-u16
example : verdict (ins "or" ["u16"] [r "%h", r "%h", r "%h"]) = .invalid := by decide +kernel
-- or-u32
example : verdict (ins "or" ["u32"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- or-s32
example : verdict (ins "or" ["s32"] [r "%s", r "%s", r "%s"]) = .invalid := by decide +kernel
-- or-u64
example : verdict (ins "or" ["u64"] [r "%d", r "%d", r "%d"]) = .invalid := by decide +kernel
-- or-f32
example : verdict (ins "or" ["f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
-- or-u8x4
example : verdict (ins "or" ["u8x4"] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- or-no-type
example : verdict (ins "or" [] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- or-type-twice
example : verdict (ins "or" ["b32", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- or-two-types
example : verdict (ins "or" ["b32", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- or-pred-modifier: `ptxas` takes `.pred` as a modifier of `add` and `sub`, and not of `or`
example : verdict (ins "or" ["pred", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- or-sat
example : verdict (ins "or" ["sat", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- or-rounded
example : verdict (ins "or" ["rn", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- or-ftz
example : verdict (ins "or" ["ftz", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- or-cc
example : verdict (ins "or" ["cc", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- or-vector-modifier
example : verdict (ins "or" ["v2", "b32"] [r "%w", r "%w", r "%w"]) = .invalid := by decide +kernel
-- or-not-a-type
example : verdict (ins "or" ["sync"] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel

/-! ### Registers

"The size of the operands must match, but not necessarily the type": a register of any
fundamental type of the size, and for `.pred` a predicate register. -/

-- or-unsigned-registers
example : verdict (ins "or" ["b32"] [r "%r", r "%r", r "%r2"]) = .accepted := by decide +kernel
-- or-mixed-registers
example : verdict (ins "or" ["b32"] [r "%s", r "%r", r "%br"]) = .accepted := by decide +kernel
-- or-float-registers
example : verdict (ins "or" ["b32"] [r "%f", r "%f", n 0x80000000])
    = .accepted := by decide +kernel
-- or-half-registers
example : verdict (ins "or" ["b16"] [r "%fh", r "%sh", r "%h"]) = .accepted := by decide +kernel
-- or-half-pair-register
example : verdict (ins "or" ["b32"] [r "%hx", r "%hx", r "%br"]) = .accepted := by decide +kernel
-- or-double-registers
example : verdict (ins "or" ["b64"] [r "%fd", r "%d", r "%bd"]) = .accepted := by decide +kernel
-- or-component-source
example : verdict (ins "or" ["b32"] [r "%r", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- or-component-destination
example : verdict (ins "or" ["b32"] [sel "%v" 0, r "%r", r "%r2"]) = .accepted := by decide +kernel
-- or-component-bits
example : verdict (ins "or" ["b32"] [sel "%vb" 0, r "%f", sel "%vb" 1])
    = .accepted := by decide +kernel
-- or-component-last: the third and the fourth component of a `.v4` register
example : verdict (ins "or" ["b32"] [sel "%v" 2, r "%r", sel "%v" 3])
    = .accepted := by decide +kernel
-- or-float-component
example : verdict (ins "or" ["b32"] [sel "%vf" 0, sel "%vf" 1, .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- or-wider-source
example : verdict (ins "or" ["b32"] [r "%r", r "%d", r "%r"]) = .invalid := by decide +kernel
-- or-wider-destination
example : verdict (ins "or" ["b32"] [r "%d", r "%r", r "%r"]) = .invalid := by decide +kernel
-- or-narrower-type
example : verdict (ins "or" ["b16"] [r "%bh", r "%r", r "%bh"]) = .invalid := by decide +kernel
-- or-narrower-source
example : verdict (ins "or" ["b32"] [r "%r", r "%b", r "%r"]) = .invalid := by decide +kernel
-- or-predicate-source: predicates go with predicates only
example : verdict (ins "or" ["b32"] [r "%r", r "%p", r "%r"]) = .invalid := by decide +kernel
-- or-predicate-destination
example : verdict (ins "or" ["b32"] [r "%p", r "%r", r "%r"]) = .invalid := by decide +kernel
-- or-pred-integer-source
example : verdict (ins "or" ["pred"] [r "%p", r "%r", r "%p"]) = .invalid := by decide +kernel
-- or-pred-integer-destination
example : verdict (ins "or" ["pred"] [r "%r", r "%p", r "%p"]) = .invalid := by decide +kernel
-- or-vector-register
example : verdict (ins "or" ["b32"] [r "%w", r "%w", r "%w"]) = .invalid := by decide +kernel
-- or-special-register: special registers are "accessed through mov or cvt instructions" (chapter 10)
example : verdict (ins "or" ["b32"] [r "%r", r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- or-pred-special-register
example : verdict (ins "or" ["pred"] [r "%p", r "%p", r "%is_explicit_cluster"])
    = .invalid := by decide +kernel
-- or-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'or'"
example : verdict (ins "or" ["b32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- or-pred-bucket
example : verdict (ins "or" ["pred"] [.atom .bucket, r "%p", r "%p"])
    = .invalid := by decide +kernel
-- or-pred-not: STRICTER: the syntax of 9.7.9.2 has no `{!}` before a source, which the
--   spec writes where a complement is an operand (`setp`, `vote`).
example : verdict (ins "or" ["pred"] [r "%p", .atom (.not "%p"), r "%p2"])
    = .invalid := by decide +kernel
-- or-pred-not-second: STRICTER
example : verdict (ins "or" ["pred"] [r "%p", r "%p", .atom (.not "%p2")])
    = .invalid := by decide +kernel
-- or-pred-not-both: STRICTER
example : verdict (ins "or" ["pred"] [r "%p", .atom (.not "%p"), .atom (.not "%p2")])
    = .invalid := by decide +kernel
-- or-not-bits: the complement of a predicate is no source of a bit-size type for `ptxas` either
example : verdict (ins "or" ["b32"] [r "%r", .atom (.not "%p"), r "%r"])
    = .invalid := by decide +kernel
-- or-not-destination: `ptxas`: "Result register required for instruction 'or'"
example : verdict (ins "or" ["pred"] [.atom (.not "%p"), r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- or-constant-destination
example : verdict (ins "or" ["b32"] [n 1, r "%r", r "%r"]) = .invalid := by decide +kernel

/-! ### Constants

An integer constant is cut to the type, and for a predicate it is true if it is not zero.
A floating-point constant goes with the bit-size type of its size. -/

-- or-example-mask: an example of the section, `or.b32 mask,mask,0x00010001;`
example : verdict (ins "or" ["b32"] [r "%br", r "%br", n 0x00010001])
    = .accepted := by decide +kernel
-- or-constant
example : verdict (ins "or" ["b32"] [r "%br", r "%br", n 1]) = .accepted := by decide +kernel
-- or-constants
example : verdict (ins "or" ["b32"] [r "%br", n 1, n 2]) = .accepted := by decide +kernel
-- or-negative-constant
example : verdict (ins "or" ["b32"] [r "%br", r "%br", neg 1]) = .accepted := by decide +kernel
-- or-constant-too-big: a constant is cut to the type
example : verdict (ins "or" ["b16"] [r "%bh", r "%bh", n 70000]) = .accepted := by decide +kernel
-- or-warp-size
example : verdict (ins "or" ["b32"] [r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- or-single-constant
example : verdict (ins "or" ["b32"] [r "%br", r "%br", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- or-single-constants
example : verdict (ins "or" ["b32"] [r "%br", .const (.f32Bits 0x3F800000), .const (.f32Bits 0xBF800000)])
    = .accepted := by decide +kernel
-- or-double-constant
example : verdict (ins "or" ["b64"] [r "%bd", r "%bd", .const (.f64Bits 0x3FF0000000000000)])
    = .accepted := by decide +kernel
-- or-decimal-constant
example : verdict (ins "or" ["b64"] [r "%bd", r "%bd", dec 1.5]) = .accepted := by decide +kernel
-- or-decimal-constant-b32: a double is not of the size of `.b32`
example : verdict (ins "or" ["b32"] [r "%br", r "%br", dec 1.5]) = .invalid := by decide +kernel
-- or-double-constant-b32
example : verdict (ins "or" ["b32"] [r "%br", r "%br", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- or-single-constant-b64
example : verdict (ins "or" ["b64"] [r "%bd", r "%bd", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- or-single-constant-b16
example : verdict (ins "or" ["b16"] [r "%bh", r "%bh", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- or-half-decimal-constant: no floating-point constant is of the size of `.b16`
example : verdict (ins "or" ["b16"] [r "%bh", r "%bh", dec 1.5]) = .invalid := by decide +kernel
-- or-pred-constant
example : verdict (ins "or" ["pred"] [r "%p", r "%p", n 1]) = .accepted := by decide +kernel
-- or-pred-constants
example : verdict (ins "or" ["pred"] [r "%p", n 0, n 2]) = .accepted := by decide +kernel
-- or-pred-negative-constant
example : verdict (ins "or" ["pred"] [r "%p", r "%p", neg 1]) = .accepted := by decide +kernel
-- or-pred-wide-constant
example : verdict (ins "or" ["pred"] [r "%p", r "%p", n 0x100000000])
    = .accepted := by decide +kernel
-- or-pred-decimal-constant
example : verdict (ins "or" ["pred"] [r "%p", r "%p", dec 1.5]) = .invalid := by decide +kernel
-- or-pred-single-constant
example : verdict (ins "or" ["pred"] [r "%p", r "%p", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- or-two-operands
example : verdict (ins "or" ["b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- or-four-operands
example : verdict (ins "or" ["b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- or-address-operand
example : verdict (ins "or" ["b32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- or-vector-operand
example : verdict (ins "or" ["b32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- or-variable
example : verdict (ins "or" ["b64"] [r "%d", r "%d", r "g"]) = .invalid := by decide +kernel
-- or-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "or" ["b64"] [r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- or-variable-offset-first: STRICTER
example : verdict (ins "or" ["b64"] [r "%d", .atom (.sum "g" (.int 4)), r "%d"])
    = .invalid := by decide +kernel
-- or-variable-offset-b32: STRICTER: `ptxas` takes the address with a type that is narrower
--   than an address
example : verdict (ins "or" ["b32"] [r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- or-variable-offset-b16: STRICTER
example : verdict (ins "or" ["b16"] [r "%bh", r "%bh", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- or-pred-variable-offset: with `.pred`, `ptxas` rejects it
example : verdict (ins "or" ["pred"] [r "%p", r "%p", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- or-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "or" ["b64"] [r "%d", r "%d", r "inc"]) = .invalid := by decide +kernel
-- or-function-first: STRICTER
example : verdict (ins "or" ["b64"] [r "%d", r "inc", r "%d"]) = .invalid := by decide +kernel
-- or-function-b32: STRICTER
example : verdict (ins "or" ["b32"] [r "%r", r "%r", r "inc"]) = .invalid := by decide +kernel
-- or-function-b16: STRICTER
example : verdict (ins "or" ["b16"] [r "%bh", r "%bh", r "inc"]) = .invalid := by decide +kernel
-- or-pred-function: STRICTER: `ptxas` takes the name of a function where a predicate is read
example : verdict (ins "or" ["pred"] [r "%p", r "%p", r "inc"]) = .invalid := by decide +kernel
-- or-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3).
--   `k` is the kernel the instruction is in.
example : verdict (ins "or" ["b64"] [r "%d", r "%d", r "k"]) = .invalid := by decide +kernel
-- or-kernel-first: STRICTER
example : verdict (ins "or" ["b64"] [r "%d", r "k", r "%d"]) = .invalid := by decide +kernel
-- or-kernel-b32: STRICTER
example : verdict (ins "or" ["b32"] [r "%r", r "%r", r "k"]) = .invalid := by decide +kernel
-- or-kernel-b16: STRICTER
example : verdict (ins "or" ["b16"] [r "%bh", r "%bh", r "k"]) = .invalid := by decide +kernel
-- or-pred-kernel: STRICTER
example : verdict (ins "or" ["pred"] [r "%p", r "%p", r "k"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- or-guard
example : verdict (ins "or" ["b32"] [r "%r", r "%r", n 1] (gd "%p"))
    = .accepted := by decide +kernel
-- or-guard-negated
example : verdict (ins "or" ["pred"] [r "%p2", r "%p2", r "%p"] (gd "%p" true))
    = .accepted := by decide +kernel
-- or-guard-component: DEVICE: D1. Where the guard is false the second component gets the
--   value of the first (`scripts/probes/or.py`, with a `.v2` register).
example : verdict (ins "or" ["b32"] [sel "%v" 1, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel
-- or-guard-first-component: DEVICE: D1. The first component keeps its value on the device,
--   as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "or" ["b32"] [sel "%v" 0, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel

-- or-guard-third-component: DEVICE: D1. Where the guard is false the third component of a
--   `.v4` register gets the value of the first (`scripts/probes/or.py`).
example : verdict (ins "or" ["b32"] [sel "%v" 2, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel
-- or-guard-last-component: DEVICE: D1. The same for the fourth component.
example : verdict (ins "or" ["b32"] [sel "%v" 3, r "%r", n 1] (gd "%p" true))
    = .undefined := by decide +kernel

-- or-guard-components: a guarded write to any component is refused, and without a guard
--   a component is a destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "or" ["b32"] [sel "%v" i, r "%r", n 1] (gd "%p")),
       verdict (ins "or" ["b32"] [sel "%v" i, r "%r", n 1])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- The same for the other bit-size types, with a `.v2` register of the type.
example : (verdict (ins "or" ["b16"] [sel "%vh" 1, r "%bh", n 1] (gd "%p" true)),
    verdict (ins "or" ["b64"] [sel "%vd" 1, r "%bd", n 1] (gd "%p")),
    verdict (ins "or" ["b16"] [sel "%vh" 1, r "%bh", n 1]),
    verdict (ins "or" ["b64"] [sel "%vd" 0, r "%bd", sel "%vd" 1]))
    = (.undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined.
example : (verdict (ins "or" ["u32"] [sel "%v" 1, r "%r", n 1] (gd "%p")),
    verdict (ins "or" ["b32"] [sel "%v" 1, r "%d", n 1] (gd "%p")),
    verdict (ins "or" ["b32"] [sel "%v" 1, r "%r"] (gd "%p")))
    = (.invalid, .invalid, .invalid) := by decide +kernel

/-! ### What the forms compute

"d = a | b": the bits that are set in either. -/

open PTX.Instructions.Or in
example : (value b16 (0x0f0f : BitVec 16) 0x3c50, value b32 (0xf0f0ff00 : BitVec 32) 0x0ff0f0f0,
    value b64 (0x0123456789abcdef : BitVec 64) 0xfedcba9876543210,
    value b32 (0xffffffff : BitVec 32) 0, value b32 (0 : BitVec 32) 0,
    value b64 (0 : BitVec 64) 0x8000000000000001, value b16 (0x8000 : BitVec 16) 0x0001)
    = (0x3f5f, 0xfff0fff0, 0xffffffffffffffff, 0xffffffff, 0, 0x8000000000000001, 0x8001) := by
  decide +kernel
-- The example of the section, `or.b32 mask,mask,0x00010001;`: a mask that has neither
-- bit, and one that has both already.
open PTX.Instructions.Or in
example : (value b32 (0xf0f00000 : BitVec 32) 0x00010001, value b32 (0x00010001 : BitVec 32) 0x00010001)
    = (0xf0f10001, 0x00010001) := by decide +kernel
-- The sign of 1.0, set: the bits of -1.0.
open PTX.Instructions.Or in
example : value b32 (0x3f800000 : BitVec 32) 0x80000000 = 0xbf800000 := by decide +kernel
-- A predicate is one bit: true where either is true.
open PTX.Instructions.Or in
example : (value pred (0 : BitVec 1) 0, value pred (0 : BitVec 1) 1, value pred (1 : BitVec 1) 0,
    value pred (1 : BitVec 1) 1) = (0, 1, 1, 1) := by decide +kernel
-- Bit by bit: bit `i` of the result is set where it is set in either source, for 16 by 16
-- patterns of 16 bits.
open PTX.Instructions.Or in
example : ((List.range 16).all fun a => (List.range 16).all fun b =>
      (List.range 16).all fun i =>
        (value b16 (BitVec.ofNat 16 (a * 4369)) (BitVec.ofNat 16 (b * 3855 + a))).getLsbD i
          == ((BitVec.ofNat 16 (a * 4369)).getLsbD i || (BitVec.ofNat 16 (b * 3855 + a)).getLsbD i))
    = true := by decide +kernel
-- It is not `and` and not `xor`: the three differ on a pair of bits that are both set
-- and on one where one is.
open PTX.Instructions.Or in
example : (value b16 (0x0003 : BitVec 16) 0x0005, value pred (1 : BitVec 1) 1, value pred (1 : BitVec 1) 0)
    = (0x0007, 1, 1) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "supported on all target architectures": a form
names its type and nothing else. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `or` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", ins "or" [t.name?.getD ""] [r "%x", r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([pred, b16, b32, b64].map fun t => Or.features ⟨t, .bucket, .bucket, .bucket⟩)
    = [[⟨".pred"⟩], [⟨".b16"⟩], [⟨".b32"⟩], [⟨".b64"⟩]] := by decide +kernel
example : ([pred, b16, b32, b64].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### The decoder is that of the group, with the types of `or`

`PTXLean/Instructions/LogicShift.lean` is used as it is. The types of `or` are those of
`and`, and the decoder names the opcode in what it says. -/

open PTX.Instructions in
example : Or.types = [pred, b16, b32, b64] := by decide +kernel
open PTX.Instructions.LogicShift in
example : ([["pred"], ["b64"], ["b8"], ["b128"], ["s32"], [], ["b32", "b32"]].map fun mods =>
      (typeOf "or" PTX.Instructions.Or.types mods).toOption)
    = [some pred, some b64, none, none, none, none, none] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %x, 0xf0f0ff00
1  mov.b32 %y, 0x0ff0f0f0
2  or.b32 %z, %x, %y               // 0xfff0fff0
3  or.b32 %x, %x, 0x00010001       // the example of the section: the destination is a source
4  mov.f32 %f, 0f3F800000          // 1.0
5  or.b32 %s, %f, 0x80000000       // the sign, set: the bits of -1.0, into a `.u32` register
6  or.b16 %h, 0x1000f, -256        // two constants, each cut to 16 bits
7  or.b64 %d, 1, 1.5               // the bits of the double, and the lowest
8  setp.eq.u32 %p, %s, 0           // false
9  or.pred %q, 0, 0x100000000      // a constant that is zero and one that is not: true
10 or.pred %t, %p, 0               // false or false
11 or.pred %u, %p, %q              // false or true
12 @%p or.b32 %y, %y, -1           // not executed
13 @%q or.b32 %w, %y, 0f3F800000   // executed: with the bits of 1.0
``` -/

def regs : List (String × DataType) :=
  [("%x", b32), ("%y", b32), ("%z", b32), ("%f", f32), ("%s", u32), ("%h", b16), ("%d", b64),
   ("%p", pred), ("%q", pred), ("%t", pred), ("%u", pred), ("%w", b32)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%x", n 0xf0f0ff00], ins "mov" ["b32"] [r "%y", n 0x0ff0f0f0],
   ins "or" ["b32"] [r "%z", r "%x", r "%y"],
   ins "or" ["b32"] [r "%x", r "%x", n 0x00010001],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0x3F800000)],
   ins "or" ["b32"] [r "%s", r "%f", n 0x80000000],
   ins "or" ["b16"] [r "%h", n 0x1000f, neg 256],
   ins "or" ["b64"] [r "%d", n 1, dec 1.5],
   ins "setp" ["eq", "u32"] [r "%p", r "%s", n 0],
   ins "or" ["pred"] [r "%q", n 0, n 0x100000000],
   ins "or" ["pred"] [r "%t", r "%p", n 0],
   ins "or" ["pred"] [r "%u", r "%p", r "%q"],
   ins "or" ["b32"] [r "%y", r "%y", neg 1] (gd "%p"),
   ins "or" ["b32"] [r "%w", r "%y", .const (.f32Bits 0x3F800000)] (gd "%q")]

def kernelModule : Module :=
  modOf [kernel (regs.map (fun (name, t) => reg t name) ++ body ++ [ret])]

/-- The registers after the body, run by one thread; nothing if the module is not valid or
a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range regs.length).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨(regs.map (·.2))[k]?.getD b32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0xf0f1ff01, some 0x0ff0f0f0, some 0xfff0fff0, some 0x3f800000,
    some 0xbf800000, some 0xff0f, some 0x3ff8000000000001, some 0, some 1, some 0, some 1,
    some 0x3ff0f0f0] := by
  decide +kernel

end PTX.Tests.Instructions.Or
