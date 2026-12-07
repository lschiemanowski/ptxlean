module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `and` (9.7.9.1)

What the decoder of `PTXLean/Instructions/And.lean` says, with one example for each probe
on `and` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from
which version and on which targets they are there; what the parts of
`PTXLean/Instructions/LogicShift.lean` say that `and` does not reach; and a kernel,
stepped.

What the device gives for the forms is in `Tests/Instructions/AndVectors.lean`, which
`scripts/probes/and-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.And

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .pred, .b16, .b32, .b64 }`, and no other modifier. -/

-- and-pred
example : verdict (ins "and" ["pred"] [r "%p", r "%p", r "%p2"]) = .accepted := by decide +kernel
-- and-b16
example : verdict (ins "and" ["b16"] [r "%bh", r "%bh", r "%bh"]) = .accepted := by decide +kernel
-- and-b32: an example of the section, `and.b32 x,q,r;`
example : verdict (ins "and" ["b32"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- and-b64
example : verdict (ins "and" ["b64"] [r "%bd", r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- and-b8
example : verdict (ins "and" ["b8"] [r "%b", r "%b", r "%b"]) = .invalid := by decide +kernel
-- and-b128
example : verdict (ins "and" ["b128"] [r "%q", r "%q", r "%q"]) = .invalid := by decide +kernel
-- and-u16
example : verdict (ins "and" ["u16"] [r "%h", r "%h", r "%h"]) = .invalid := by decide +kernel
-- and-u32
example : verdict (ins "and" ["u32"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- and-s32
example : verdict (ins "and" ["s32"] [r "%s", r "%s", r "%s"]) = .invalid := by decide +kernel
-- and-u64
example : verdict (ins "and" ["u64"] [r "%d", r "%d", r "%d"]) = .invalid := by decide +kernel
-- and-f32
example : verdict (ins "and" ["f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
-- and-u8x4
example : verdict (ins "and" ["u8x4"] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- and-no-type
example : verdict (ins "and" [] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- and-type-twice
example : verdict (ins "and" ["b32", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- and-two-types
example : verdict (ins "and" ["b32", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- and-pred-modifier: `ptxas` takes `.pred` as a modifier of `add` and `sub`, and not of `and`
example : verdict (ins "and" ["pred", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- and-sat
example : verdict (ins "and" ["sat", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- and-rounded
example : verdict (ins "and" ["rn", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- and-ftz
example : verdict (ins "and" ["ftz", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- and-cc
example : verdict (ins "and" ["cc", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- and-vector-modifier
example : verdict (ins "and" ["v2", "b32"] [r "%w", r "%w", r "%w"]) = .invalid := by decide +kernel
-- and-not-a-type
example : verdict (ins "and" ["sync"] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel

/-! ### Registers

"The size of the operands must match, but not necessarily the type": a register of any
fundamental type of the size, and for `.pred` a predicate register. -/

-- and-unsigned-registers
example : verdict (ins "and" ["b32"] [r "%r", r "%r", r "%r2"]) = .accepted := by decide +kernel
-- and-mixed-registers
example : verdict (ins "and" ["b32"] [r "%s", r "%r", r "%br"]) = .accepted := by decide +kernel
-- and-float-registers: an example of the section, `and.b32 sign,fpvalue,0x80000000;`
example : verdict (ins "and" ["b32"] [r "%f", r "%f", n 0x80000000])
    = .accepted := by decide +kernel
-- and-half-registers
example : verdict (ins "and" ["b16"] [r "%fh", r "%sh", r "%h"]) = .accepted := by decide +kernel
-- and-half-pair-register
example : verdict (ins "and" ["b32"] [r "%hx", r "%hx", r "%br"]) = .accepted := by decide +kernel
-- and-double-registers
example : verdict (ins "and" ["b64"] [r "%fd", r "%d", r "%bd"]) = .accepted := by decide +kernel
-- and-component-source
example : verdict (ins "and" ["b32"] [r "%r", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- and-component-destination
example : verdict (ins "and" ["b32"] [sel "%v" 0, r "%r", r "%r2"]) = .accepted := by decide +kernel
-- and-component-bits
example : verdict (ins "and" ["b32"] [sel "%vb" 0, r "%f", sel "%vb" 1])
    = .accepted := by decide +kernel
-- and-wider-source
example : verdict (ins "and" ["b32"] [r "%r", r "%d", r "%r"]) = .invalid := by decide +kernel
-- and-wider-destination
example : verdict (ins "and" ["b32"] [r "%d", r "%r", r "%r"]) = .invalid := by decide +kernel
-- and-narrower-type
example : verdict (ins "and" ["b16"] [r "%bh", r "%r", r "%bh"]) = .invalid := by decide +kernel
-- and-narrower-source
example : verdict (ins "and" ["b32"] [r "%r", r "%b", r "%r"]) = .invalid := by decide +kernel
-- and-predicate-source: predicates go with predicates only
example : verdict (ins "and" ["b32"] [r "%r", r "%p", r "%r"]) = .invalid := by decide +kernel
-- and-predicate-destination
example : verdict (ins "and" ["b32"] [r "%p", r "%r", r "%r"]) = .invalid := by decide +kernel
-- and-pred-integer-source
example : verdict (ins "and" ["pred"] [r "%p", r "%r", r "%p"]) = .invalid := by decide +kernel
-- and-pred-integer-destination
example : verdict (ins "and" ["pred"] [r "%r", r "%p", r "%p"]) = .invalid := by decide +kernel
-- and-vector-register
example : verdict (ins "and" ["b32"] [r "%w", r "%w", r "%w"]) = .invalid := by decide +kernel
-- and-special-register: special registers are "accessed through mov or cvt instructions" (chapter 10)
example : verdict (ins "and" ["b32"] [r "%r", r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- and-pred-special-register
example : verdict (ins "and" ["pred"] [r "%p", r "%p", r "%is_explicit_cluster"])
    = .invalid := by decide +kernel
-- and-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'and'"
example : verdict (ins "and" ["b32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- and-pred-bucket
example : verdict (ins "and" ["pred"] [.atom .bucket, r "%p", r "%p"])
    = .invalid := by decide +kernel
-- and-pred-not: STRICTER: the syntax of 9.7.9.1 has no `{!}` before a source, which the
--   spec writes where a complement is an operand (`setp`, `vote`). Review round 1, finding 3.
example : verdict (ins "and" ["pred"] [r "%p", .atom (.not "%p"), r "%p2"])
    = .invalid := by decide +kernel
-- and-pred-not-second: STRICTER
example : verdict (ins "and" ["pred"] [r "%p", r "%p", .atom (.not "%p2")])
    = .invalid := by decide +kernel

/-! ### Constants

An integer constant is cut to the type, and for a predicate it is true if it is not zero.
A floating-point constant goes with the bit-size type of its size. -/

-- and-constant
example : verdict (ins "and" ["b32"] [r "%br", r "%br", n 1]) = .accepted := by decide +kernel
-- and-constants
example : verdict (ins "and" ["b32"] [r "%br", n 1, n 2]) = .accepted := by decide +kernel
-- and-negative-constant
example : verdict (ins "and" ["b32"] [r "%br", r "%br", neg 1]) = .accepted := by decide +kernel
-- and-constant-too-big: a constant is cut to the type
example : verdict (ins "and" ["b16"] [r "%bh", r "%bh", n 70000]) = .accepted := by decide +kernel
-- and-warp-size
example : verdict (ins "and" ["b32"] [r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- and-single-constant
example : verdict (ins "and" ["b32"] [r "%br", r "%br", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- and-single-constants
example : verdict (ins "and" ["b32"] [r "%br", .const (.f32Bits 0x3F800000), .const (.f32Bits 0xBF800000)])
    = .accepted := by decide +kernel
-- and-double-constant
example : verdict (ins "and" ["b64"] [r "%bd", r "%bd", .const (.f64Bits 0x3FF0000000000000)])
    = .accepted := by decide +kernel
-- and-decimal-constant
example : verdict (ins "and" ["b64"] [r "%bd", r "%bd", dec 1.5]) = .accepted := by decide +kernel
-- and-decimal-constant-b32: a double is not of the size of `.b32`
example : verdict (ins "and" ["b32"] [r "%br", r "%br", dec 1.5]) = .invalid := by decide +kernel
-- and-double-constant-b32
example : verdict (ins "and" ["b32"] [r "%br", r "%br", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- and-single-constant-b64
example : verdict (ins "and" ["b64"] [r "%bd", r "%bd", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- and-single-constant-b16
example : verdict (ins "and" ["b16"] [r "%bh", r "%bh", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- and-pred-constant
example : verdict (ins "and" ["pred"] [r "%p", r "%p", n 1]) = .accepted := by decide +kernel
-- and-pred-constants
example : verdict (ins "and" ["pred"] [r "%p", n 0, n 2]) = .accepted := by decide +kernel
-- and-pred-negative-constant
example : verdict (ins "and" ["pred"] [r "%p", r "%p", neg 1]) = .accepted := by decide +kernel
-- and-pred-wide-constant
example : verdict (ins "and" ["pred"] [r "%p", r "%p", n 0x100000000])
    = .accepted := by decide +kernel
-- and-pred-decimal-constant
example : verdict (ins "and" ["pred"] [r "%p", r "%p", dec 1.5]) = .invalid := by decide +kernel
-- and-pred-single-constant
example : verdict (ins "and" ["pred"] [r "%p", r "%p", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- and-two-operands
example : verdict (ins "and" ["b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- and-four-operands
example : verdict (ins "and" ["b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- and-address-operand
example : verdict (ins "and" ["b32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- and-vector-operand
example : verdict (ins "and" ["b32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- and-variable
example : verdict (ins "and" ["b64"] [r "%d", r "%d", r "g"]) = .invalid := by decide +kernel
-- and-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "and" ["b64"] [r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- and-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "and" ["b64"] [r "%d", r "%d", r "inc"]) = .invalid := by decide +kernel
-- and-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3).
--   `k` is the kernel the instruction is in. Review round 1, finding 2.
example : verdict (ins "and" ["b64"] [r "%d", r "%d", r "k"]) = .invalid := by decide +kernel
-- The same with `.b32`, and as the first source; `ptxas` takes both.
example : (verdict (ins "and" ["b32"] [r "%r", r "%r", r "k"]),
    verdict (ins "and" ["b64"] [r "%d", r "k", r "%d"]))
    = (.invalid, .invalid) := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- and-guard
example : verdict (ins "and" ["b32"] [r "%r", r "%r", n 1] (gd "%p"))
    = .accepted := by decide +kernel
-- and-guard-negated
example : verdict (ins "and" ["pred"] [r "%p2", r "%p2", r "%p"] (gd "%p" true))
    = .accepted := by decide +kernel
-- and-guard-component: DEVICE: D1. Where the guard is false the second component gets the
--   value of the first (`scripts/probes/and.py`).
example : verdict (ins "and" ["b32"] [sel "%v" 1, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel
-- and-guard-first-component: DEVICE: D1. The first component keeps its value on the device,
--   as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "and" ["b32"] [sel "%v" 0, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel

-- and-guard-components: a guarded write to any component is refused, and without a guard
--   a component is a destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "and" ["b32"] [sel "%v" i, r "%r", n 1] (gd "%p")),
       verdict (ins "and" ["b32"] [sel "%v" i, r "%r", n 1])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- The same for the other bit-size types, with a `.v2` register of the type.
example : (verdict (ins "and" ["b16"] [sel "%vh" 1, r "%bh", n 1] (gd "%p" true)),
    verdict (ins "and" ["b64"] [sel "%vd" 1, r "%bd", n 1] (gd "%p")),
    verdict (ins "and" ["b16"] [sel "%vh" 1, r "%bh", n 1]),
    verdict (ins "and" ["b64"] [sel "%vd" 0, r "%bd", sel "%vd" 1]))
    = (.undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined.
example : (verdict (ins "and" ["u32"] [sel "%v" 1, r "%r", n 1] (gd "%p")),
    verdict (ins "and" ["b32"] [sel "%v" 1, r "%d", n 1] (gd "%p")),
    verdict (ins "and" ["b32"] [sel "%v" 1, r "%r"] (gd "%p")))
    = (.invalid, .invalid, .invalid) := by decide +kernel

/-! ### What the forms compute

"d = a & b": the bits that are set in both. -/

open PTX.Instructions.And in
example : (value b16 (0xff0f : BitVec 16) 0x3cf5, value b32 (0xf0f0ff00 : BitVec 32) 0x0ff0f0f0,
    value b64 (0x0123456789abcdef : BitVec 64) 0xfedcba9876543210,
    value b32 (0xffffffff : BitVec 32) 0, value b64 (0xffffffffffffffff : BitVec 64) 0xffffffffffffffff,
    value b16 (0x8000 : BitVec 16) 0x8000)
    = (0x3c05, 0x00f0f000, 0x0000000000000000, 0, 0xffffffffffffffff, 0x8000) := by
  decide +kernel
-- The example of the section, `and.b32 sign,fpvalue,0x80000000;`: the sign of -1.0 and of 1.0.
open PTX.Instructions.And in
example : (value b32 (0xbf800000 : BitVec 32) 0x80000000, value b32 (0x3f800000 : BitVec 32) 0x80000000)
    = (0x80000000, 0) := by decide +kernel
-- A predicate is one bit: true where both are true.
open PTX.Instructions.And in
example : (value pred (0 : BitVec 1) 0, value pred (0 : BitVec 1) 1, value pred (1 : BitVec 1) 0,
    value pred (1 : BitVec 1) 1) = (0, 0, 0, 1) := by decide +kernel
-- Bit by bit: bit `i` of the result is set where it is set in both sources, for 16 by 16
-- patterns of 16 bits.
open PTX.Instructions.And in
example : ((List.range 16).all fun a => (List.range 16).all fun b =>
      (List.range 16).all fun i =>
        (value b16 (BitVec.ofNat 16 (a * 4369)) (BitVec.ofNat 16 (b * 3855 + a))).getLsbD i
          == ((BitVec.ofNat 16 (a * 4369)).getLsbD i && (BitVec.ofNat 16 (b * 3855 + a)).getLsbD i))
    = true := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "supported on all target architectures": a form
names its type and nothing else. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `and` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", ins "and" [t.name?.getD ""] [r "%x", r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([pred, b16, b32, b64].map fun t => And.features ⟨t, .bucket, .bucket, .bucket⟩)
    = [[⟨".pred"⟩], [⟨".b16"⟩], [⟨".b32"⟩], [⟨".b64"⟩]] := by decide +kernel
example : ([pred, b16, b32, b64].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### What the group shares (`PTXLean/Instructions/LogicShift.lean`)

`and` uses the parts with its own types. Here the type of an instruction for the other
list of types of the group, and the names of the two lists. -/

open PTX.Instructions.LogicShift in
example : (bitTypes, logicTypes) = ([b16, b32, b64], [pred, b16, b32, b64]) := by decide +kernel
open PTX.Instructions.LogicShift in
example : ([["b16"], ["b32"], ["b64"], ["pred"], ["u32"], ["frob"], [], ["b32", "b32"]].map fun mods =>
      (typeOf "shl" bitTypes mods).toOption)
    = [some b16, some b32, some b64, none, none, none, none, none] := by decide +kernel
open PTX.Instructions.LogicShift in
example : ([["pred"], ["b64"], ["b8"], ["b128"], ["s32"]].map fun mods =>
      (typeOf "and" logicTypes mods).toOption)
    = [some pred, some b64, none, none, none] := by decide +kernel
-- Which of the two refusals: a word that is no type, a type the list does not have, and
-- not one modifier are each not PTX.
open PTX.Instructions.LogicShift in
example : ([["frob"], ["u32"], []].map fun mods =>
      match typeOf "and" logicTypes mods with
      | .error (.invalid _) => true
      | _ => false)
    = [true, true, true] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %x, 0xf0f0ff00
1  mov.b32 %y, 0x0ff0f0f0
2  and.b32 %z, %x, %y              // 0x00f0f000
3  and.b32 %x, %x, 0xffff          // the destination is a source
4  mov.f32 %f, 0fBF800000          // -1.0
5  and.b32 %s, %f, 0x80000000      // the example of the section: the sign, into a `.u32` register
6  and.b16 %h, 0x1ffff, -2         // two constants, each cut to 16 bits
7  and.b64 %d, -1, 1.5             // the bits of the double
8  setp.eq.u32 %p, %s, 0           // false
9  and.pred %q, 2, 0x100000000     // two constants that are not zero: true
10 and.pred %t, %q, %p             // true and false
11 and.pred %u, %q, 1              // true and true
12 @%p and.b32 %y, %y, 0           // not executed
13 @%q and.b32 %w, %y, 0f3F800000  // executed: with the bits of 1.0
``` -/

def regs : List (String × DataType) :=
  [("%x", b32), ("%y", b32), ("%z", b32), ("%f", f32), ("%s", u32), ("%h", b16), ("%d", b64),
   ("%p", pred), ("%q", pred), ("%t", pred), ("%u", pred), ("%w", b32)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%x", n 0xf0f0ff00], ins "mov" ["b32"] [r "%y", n 0x0ff0f0f0],
   ins "and" ["b32"] [r "%z", r "%x", r "%y"],
   ins "and" ["b32"] [r "%x", r "%x", n 0xffff],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0xBF800000)],
   ins "and" ["b32"] [r "%s", r "%f", n 0x80000000],
   ins "and" ["b16"] [r "%h", n 0x1ffff, neg 2],
   ins "and" ["b64"] [r "%d", neg 1, dec 1.5],
   ins "setp" ["eq", "u32"] [r "%p", r "%s", n 0],
   ins "and" ["pred"] [r "%q", n 2, n 0x100000000],
   ins "and" ["pred"] [r "%t", r "%q", r "%p"],
   ins "and" ["pred"] [r "%u", r "%q", n 1],
   ins "and" ["b32"] [r "%y", r "%y", n 0] (gd "%p"),
   ins "and" ["b32"] [r "%w", r "%y", .const (.f32Bits 0x3F800000)] (gd "%q")]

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

example : results = some [some 0x0000ff00, some 0x0ff0f0f0, some 0x00f0f000, some 0xbf800000,
    some 0x80000000, some 0xfffe, some 0x3ff8000000000000, some 0, some 1, some 0, some 1,
    some 0x0f800000] := by
  decide +kernel

end PTX.Tests.Instructions.And
