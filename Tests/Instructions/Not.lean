module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `not` (9.7.9.4)

What the decoder of `PTXLean/Instructions/Not.lean` says, with one example for each probe
on `not` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from
which version and on which targets they are there; what the form with one source of
`PTXLean/Instructions/LogicShift.lean` (`Unary`) says for another list of types; and a
kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/NotVectors.lean`, which
`scripts/probes/not-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Not

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .pred, .b16, .b32, .b64 }`, and no other modifier. -/

-- not-pred: an example of the section, `not.pred p,q;`
example : verdict (ins "not" ["pred"] [r "%p", r "%p2"]) = .accepted := by decide +kernel
-- not-b16
example : verdict (ins "not" ["b16"] [r "%bh", r "%bh"]) = .accepted := by decide +kernel
-- not-b32: an example of the section, `not.b32 mask,mask;`
example : verdict (ins "not" ["b32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- not-b64
example : verdict (ins "not" ["b64"] [r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- not-b8
example : verdict (ins "not" ["b8"] [r "%b", r "%b"]) = .invalid := by decide +kernel
-- not-b128
example : verdict (ins "not" ["b128"] [r "%q", r "%q"]) = .invalid := by decide +kernel
-- not-u16
example : verdict (ins "not" ["u16"] [r "%h", r "%h"]) = .invalid := by decide +kernel
-- not-u32
example : verdict (ins "not" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- not-s32
example : verdict (ins "not" ["s32"] [r "%s", r "%s"]) = .invalid := by decide +kernel
-- not-u64
example : verdict (ins "not" ["u64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- not-f32
example : verdict (ins "not" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- not-u8x4
example : verdict (ins "not" ["u8x4"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- not-no-type
example : verdict (ins "not" [] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- not-type-twice
example : verdict (ins "not" ["b32", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- not-two-types
example : verdict (ins "not" ["b32", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- not-pred-modifier
example : verdict (ins "not" ["pred", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- not-sat
example : verdict (ins "not" ["sat", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- not-rounded
example : verdict (ins "not" ["rn", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- not-ftz
example : verdict (ins "not" ["ftz", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- not-cc
example : verdict (ins "not" ["cc", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- not-vector-modifier
example : verdict (ins "not" ["v2", "b32"] [r "%w", r "%w"]) = .invalid := by decide +kernel
-- not-not-a-type
example : verdict (ins "not" ["sync"] [r "%br", r "%br"]) = .invalid := by decide +kernel

/-! ### Registers

"The size of the operands must match, but not necessarily the type": a register of any
fundamental type of the size, and for `.pred` a predicate register. -/

-- not-unsigned-registers
example : verdict (ins "not" ["b32"] [r "%r", r "%r2"]) = .accepted := by decide +kernel
-- not-mixed-registers
example : verdict (ins "not" ["b32"] [r "%s", r "%r"]) = .accepted := by decide +kernel
-- not-float-registers
example : verdict (ins "not" ["b32"] [r "%f", r "%r"]) = .accepted := by decide +kernel
-- not-half-registers
example : verdict (ins "not" ["b16"] [r "%fh", r "%sh"]) = .accepted := by decide +kernel
-- not-half-pair-register
example : verdict (ins "not" ["b32"] [r "%hx", r "%br"]) = .accepted := by decide +kernel
-- not-double-registers
example : verdict (ins "not" ["b64"] [r "%fd", r "%d"]) = .accepted := by decide +kernel
-- not-component-source
example : verdict (ins "not" ["b32"] [r "%r", sel "%v" 0]) = .accepted := by decide +kernel
-- not-component-destination
example : verdict (ins "not" ["b32"] [sel "%v" 1, r "%r"]) = .accepted := by decide +kernel
-- not-component-bits
example : verdict (ins "not" ["b32"] [sel "%vb" 0, sel "%vb" 1]) = .accepted := by decide +kernel
-- not-wider-source
example : verdict (ins "not" ["b32"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- not-wider-destination
example : verdict (ins "not" ["b32"] [r "%d", r "%r"]) = .invalid := by decide +kernel
-- not-narrower-type
example : verdict (ins "not" ["b16"] [r "%bh", r "%r"]) = .invalid := by decide +kernel
-- not-narrower-source
example : verdict (ins "not" ["b32"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- not-predicate-source: predicates go with predicates only
example : verdict (ins "not" ["b32"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- not-predicate-destination
example : verdict (ins "not" ["b32"] [r "%p", r "%r"]) = .invalid := by decide +kernel
-- not-pred-integer-source
example : verdict (ins "not" ["pred"] [r "%p", r "%r"]) = .invalid := by decide +kernel
-- not-pred-integer-destination
example : verdict (ins "not" ["pred"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- not-vector-register
example : verdict (ins "not" ["b32"] [r "%w", r "%w"]) = .invalid := by decide +kernel
-- not-vector-source
example : verdict (ins "not" ["b32"] [r "%br", r "%vb"]) = .invalid := by decide +kernel
-- not-special-register: special registers are "accessed through mov or cvt instructions" (chapter 10)
example : verdict (ins "not" ["b32"] [r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- not-pred-special-register
example : verdict (ins "not" ["pred"] [r "%p", r "%is_explicit_cluster"])
    = .invalid := by decide +kernel
-- not-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'not'"
example : verdict (ins "not" ["b32"] [.atom .bucket, r "%r"]) = .invalid := by decide +kernel
-- not-pred-bucket
example : verdict (ins "not" ["pred"] [.atom .bucket, r "%p"]) = .invalid := by decide +kernel
-- not-constant-destination
example : verdict (ins "not" ["b32"] [n 0, r "%r"]) = .invalid := by decide +kernel
-- not-pred-not: STRICTER: the syntax of 9.7.9.4 has no `{!}` before the source, which the
--   spec writes where a complement is an operand (`setp`, `vote`).
example : verdict (ins "not" ["pred"] [r "%p", .atom (.not "%p2")]) = .invalid := by decide +kernel

/-! ### Constants

An integer constant is cut to the type, and for a predicate it is true if it is not zero.
A floating-point constant goes with the bit-size type of its size. -/

-- not-constant
example : verdict (ins "not" ["b32"] [r "%br", n 1]) = .accepted := by decide +kernel
-- not-negative-constant
example : verdict (ins "not" ["b32"] [r "%br", neg 1]) = .accepted := by decide +kernel
-- not-constant-too-big: a constant is cut to the type
example : verdict (ins "not" ["b16"] [r "%bh", n 70000]) = .accepted := by decide +kernel
-- not-sign-constant
example : verdict (ins "not" ["b32"] [r "%r", n 0x80000000]) = .accepted := by decide +kernel
-- not-warp-size
example : verdict (ins "not" ["b32"] [r "%r", .const .warpSize]) = .accepted := by decide +kernel
-- not-single-constant
example : verdict (ins "not" ["b32"] [r "%br", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- not-double-constant
example : verdict (ins "not" ["b64"] [r "%bd", .const (.f64Bits 0x3FF0000000000000)])
    = .accepted := by decide +kernel
-- not-decimal-constant
example : verdict (ins "not" ["b64"] [r "%bd", dec 1.5]) = .accepted := by decide +kernel
-- not-negative-decimal-constant
example : verdict (ins "not" ["b64"] [r "%bd", .const (.un .neg (.float 2.5))])
    = .accepted := by decide +kernel
-- not-decimal-constant-b32: a double is not of the size of `.b32`
example : verdict (ins "not" ["b32"] [r "%br", dec 1.5]) = .invalid := by decide +kernel
-- not-double-constant-b32
example : verdict (ins "not" ["b32"] [r "%br", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- not-single-constant-b64
example : verdict (ins "not" ["b64"] [r "%bd", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- not-single-constant-b16
example : verdict (ins "not" ["b16"] [r "%bh", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- not-pred-constant
example : verdict (ins "not" ["pred"] [r "%p", n 1]) = .accepted := by decide +kernel
-- not-pred-zero
example : verdict (ins "not" ["pred"] [r "%p", n 0]) = .accepted := by decide +kernel
-- not-pred-negative-constant
example : verdict (ins "not" ["pred"] [r "%p", neg 1]) = .accepted := by decide +kernel
-- not-pred-wide-constant
example : verdict (ins "not" ["pred"] [r "%p", n 0x100000000]) = .accepted := by decide +kernel
-- not-pred-decimal-constant
example : verdict (ins "not" ["pred"] [r "%p", dec 1.5]) = .invalid := by decide +kernel
-- not-pred-single-constant
example : verdict (ins "not" ["pred"] [r "%p", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- not-one-operand
example : verdict (ins "not" ["b32"] [r "%r"]) = .invalid := by decide +kernel
-- not-three-operands
example : verdict (ins "not" ["b32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- not-address-operand
example : verdict (ins "not" ["b32"] [r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- not-vector-operand
example : verdict (ins "not" ["b32"] [r "%r", .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- not-variable
example : verdict (ins "not" ["b64"] [r "%d", r "g"]) = .invalid := by decide +kernel
-- not-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "not" ["b64"] [r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- not-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "not" ["b64"] [r "%d", r "inc"]) = .invalid := by decide +kernel
-- not-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3).
--   `k` is the kernel the instruction is in.
example : verdict (ins "not" ["b64"] [r "%d", r "k"]) = .invalid := by decide +kernel
-- not-kernel-b32: STRICTER
example : verdict (ins "not" ["b32"] [r "%r", r "k"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- not-guard
example : verdict (ins "not" ["b32"] [r "%r", r "%r"] (gd "%p")) = .accepted := by decide +kernel
-- not-guard-negated
example : verdict (ins "not" ["pred"] [r "%p2", r "%p"] (gd "%p" true))
    = .accepted := by decide +kernel
-- not-guard-component: DEVICE: D1. Where the guard is false the second component gets the
--   value of the first (`scripts/probes/not.py`).
example : verdict (ins "not" ["b32"] [sel "%v" 1, r "%r"] (gd "%p")) = .undefined := by decide +kernel
-- not-guard-first-component: DEVICE: D1. The first component keeps its value on the device,
--   as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "not" ["b32"] [sel "%v" 0, r "%r"] (gd "%p")) = .undefined := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "not" ["b32"] [sel "%v" i, r "%r"] (gd "%p")),
       verdict (ins "not" ["b32"] [sel "%v" i, r "%r"])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- The same for the other bit-size types, with a `.v2` register of the type.
example : (verdict (ins "not" ["b16"] [sel "%vh" 1, r "%bh"] (gd "%p" true)),
    verdict (ins "not" ["b64"] [sel "%vd" 1, r "%bd"] (gd "%p")),
    verdict (ins "not" ["b16"] [sel "%vh" 1, r "%bh"]),
    verdict (ins "not" ["b64"] [sel "%vd" 0, sel "%vd" 1]))
    = (.undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined.
example : (verdict (ins "not" ["u32"] [sel "%v" 1, r "%r"] (gd "%p")),
    verdict (ins "not" ["b32"] [sel "%v" 1, r "%d"] (gd "%p")),
    verdict (ins "not" ["b32"] [sel "%v" 1] (gd "%p")))
    = (.invalid, .invalid, .invalid) := by decide +kernel

/-! ### What the forms compute

"d = ~a": every bit inverted. -/

open PTX.Instructions.Not in
example : (value b16 (0xff0f : BitVec 16), value b32 (0xf0f0ff00 : BitVec 32),
    value b64 (0x0123456789abcdef : BitVec 64), value b32 (0 : BitVec 32),
    value b64 (0xffffffffffffffff : BitVec 64), value b16 (0x8000 : BitVec 16))
    = (0x00f0, 0x0f0f00ff, 0xfedcba9876543210, 0xffffffff, 0, 0x7fff) := by
  decide +kernel
-- The bits of a float: -1.0 inverted.
open PTX.Instructions.Not in
example : value b32 (0xbf800000 : BitVec 32) = 0x407fffff := by decide +kernel
-- A predicate is one bit: true where the source is false.
open PTX.Instructions.Not in
example : (value pred (0 : BitVec 1), value pred (1 : BitVec 1)) = (1, 0) := by decide +kernel
-- Bit by bit: bit `i` of the result is set where it is clear in the source, for 256
-- patterns of 16 bits.
open PTX.Instructions.Not in
example : ((List.range 256).all fun a =>
      (List.range 16).all fun i =>
        (value b16 (BitVec.ofNat 16 (a * 257 + a / 3))).getLsbD i
          == !(BitVec.ofNat 16 (a * 257 + a / 3)).getLsbD i)
    = true := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "supported on all target architectures": a form
names its type and nothing else. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `not` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", ins "not" [t.name?.getD ""] [r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([pred, b16, b32, b64].map fun t => Not.features ⟨t, .bucket, .bucket⟩)
    = [[⟨".pred"⟩], [⟨".b16"⟩], [⟨".b32"⟩], [⟨".b64"⟩]] := by decide +kernel
example : ([pred, b16, b32, b64].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### The form with one source (`LogicShift.Unary`)

`not` uses it with its own types. Here its decoder for another opcode and the list of
types without `.pred`, which is that of `cnot` (9.7.9.5): the types of the list are
taken and no other, and the operands follow the same rule. -/

open PTX.Instructions LogicShift in
example : ([b16, b32, b64, pred].map fun t =>
      let x : LOperand := .atom (.reg ⟨0, ⟨t, 1⟩⟩)
      (Unary.decode "cnot" bitTypes
        { opcode := "cnot", mods := [t.name?.getD ""], operands := [x, x] }).toOption.map (·.t))
    = [some b16, some b32, some b64, none] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %x, 0xf0f0ff00
1  not.b32 %y, %x                  // 0x0f0f00ff
2  not.b32 %x, %x                  // the destination is the source, the example of the section
3  mov.f32 %f, 0fBF800000          // -1.0
4  not.b32 %s, %f                  // the bits of -1.0 inverted, into a `.u32` register
5  not.b16 %h, 0x1ffff             // a constant cut to 16 bits: 0
6  not.b64 %d, 1.5                 // the bits of the double inverted
7  setp.eq.u32 %p, %s, 0           // false
8  not.pred %q, %p                 // true
9  not.pred %t, 0x100000000        // a constant that is not zero: false
10 not.pred %u, 0                  // true
11 @%p not.b32 %y, 0               // not executed
12 @%q not.b32 %w, 0f3F800000      // executed: with the bits of 1.0
``` -/

def regs : List (String × DataType) :=
  [("%x", b32), ("%y", b32), ("%f", f32), ("%s", u32), ("%h", b16), ("%d", b64),
   ("%p", pred), ("%q", pred), ("%t", pred), ("%u", pred), ("%w", b32)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%x", n 0xf0f0ff00],
   ins "not" ["b32"] [r "%y", r "%x"],
   ins "not" ["b32"] [r "%x", r "%x"],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0xBF800000)],
   ins "not" ["b32"] [r "%s", r "%f"],
   ins "not" ["b16"] [r "%h", n 0x1ffff],
   ins "not" ["b64"] [r "%d", dec 1.5],
   ins "setp" ["eq", "u32"] [r "%p", r "%s", n 0],
   ins "not" ["pred"] [r "%q", r "%p"],
   ins "not" ["pred"] [r "%t", n 0x100000000],
   ins "not" ["pred"] [r "%u", n 0],
   ins "not" ["b32"] [r "%y", n 0] (gd "%p"),
   ins "not" ["b32"] [r "%w", .const (.f32Bits 0x3F800000)] (gd "%q")]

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

example : results = some [some 0x0f0f00ff, some 0x0f0f00ff, some 0xbf800000, some 0x407fffff,
    some 0, some 0xc007ffffffffffff, some 0, some 1, some 0, some 1, some 0xc07fffff] := by
  decide +kernel

end PTX.Tests.Instructions.Not
