module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `cnot` (9.7.9.5)

What the decoder of `PTXLean/Instructions/Cnot.lean` says, with one example for each probe
on `cnot` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from
which version and on which targets they are there; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/CnotVectors.lean`, which
`scripts/probes/cnot-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Cnot

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .b16, .b32, .b64 }`, and no other modifier. -/

-- cnot-b16
example : verdict (ins "cnot" ["b16"] [r "%bh", r "%bh"]) = .accepted := by decide +kernel
-- cnot-b32: the example of the section is `cnot.b32 d,a;`
example : verdict (ins "cnot" ["b32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- cnot-b64
example : verdict (ins "cnot" ["b64"] [r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- cnot-pred: not a type of `cnot`, unlike `not`
example : verdict (ins "cnot" ["pred"] [r "%p", r "%p2"]) = .invalid := by decide +kernel
-- cnot-b8
example : verdict (ins "cnot" ["b8"] [r "%b", r "%b"]) = .invalid := by decide +kernel
-- cnot-b128
example : verdict (ins "cnot" ["b128"] [r "%q", r "%q"]) = .invalid := by decide +kernel
-- cnot-u16
example : verdict (ins "cnot" ["u16"] [r "%h", r "%h"]) = .invalid := by decide +kernel
-- cnot-u32
example : verdict (ins "cnot" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- cnot-s32
example : verdict (ins "cnot" ["s32"] [r "%s", r "%s"]) = .invalid := by decide +kernel
-- cnot-u64
example : verdict (ins "cnot" ["u64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- cnot-f32
example : verdict (ins "cnot" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- cnot-u8x4
example : verdict (ins "cnot" ["u8x4"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cnot-no-type
example : verdict (ins "cnot" [] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cnot-type-twice
example : verdict (ins "cnot" ["b32", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cnot-two-types
example : verdict (ins "cnot" ["b32", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- cnot-pred-modifier
example : verdict (ins "cnot" ["pred", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cnot-sat
example : verdict (ins "cnot" ["sat", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cnot-rounded
example : verdict (ins "cnot" ["rn", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cnot-ftz
example : verdict (ins "cnot" ["ftz", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cnot-cc
example : verdict (ins "cnot" ["cc", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cnot-vector-modifier
example : verdict (ins "cnot" ["v2", "b32"] [r "%w", r "%w"]) = .invalid := by decide +kernel
-- cnot-not-a-type
example : verdict (ins "cnot" ["sync"] [r "%br", r "%br"]) = .invalid := by decide +kernel

/-! ### Registers

"The size of the operands must match, but not necessarily the type": a register of any
fundamental type of the size, and no predicate. -/

-- cnot-unsigned-registers
example : verdict (ins "cnot" ["b32"] [r "%r", r "%r2"]) = .accepted := by decide +kernel
-- cnot-mixed-registers
example : verdict (ins "cnot" ["b32"] [r "%s", r "%r"]) = .accepted := by decide +kernel
-- cnot-float-registers
example : verdict (ins "cnot" ["b32"] [r "%f", r "%r"]) = .accepted := by decide +kernel
-- cnot-half-registers
example : verdict (ins "cnot" ["b16"] [r "%fh", r "%sh"]) = .accepted := by decide +kernel
-- cnot-half-pair-register
example : verdict (ins "cnot" ["b32"] [r "%hx", r "%br"]) = .accepted := by decide +kernel
-- cnot-double-registers
example : verdict (ins "cnot" ["b64"] [r "%fd", r "%d"]) = .accepted := by decide +kernel
-- cnot-component-source
example : verdict (ins "cnot" ["b32"] [r "%r", sel "%v" 0]) = .accepted := by decide +kernel
-- cnot-component-destination
example : verdict (ins "cnot" ["b32"] [sel "%v" 1, r "%r"]) = .accepted := by decide +kernel
-- cnot-component-bits
example : verdict (ins "cnot" ["b32"] [sel "%vb" 0, sel "%vb" 1]) = .accepted := by decide +kernel
-- cnot-wider-source
example : verdict (ins "cnot" ["b32"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- cnot-wider-destination
example : verdict (ins "cnot" ["b32"] [r "%d", r "%r"]) = .invalid := by decide +kernel
-- cnot-narrower-type
example : verdict (ins "cnot" ["b16"] [r "%bh", r "%r"]) = .invalid := by decide +kernel
-- cnot-narrower-source
example : verdict (ins "cnot" ["b32"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- cnot-narrower-source-b16
example : verdict (ins "cnot" ["b16"] [r "%h", r "%b"]) = .invalid := by decide +kernel
-- cnot-predicate-source
example : verdict (ins "cnot" ["b32"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- cnot-predicate-destination
example : verdict (ins "cnot" ["b32"] [r "%p", r "%r"]) = .invalid := by decide +kernel
-- cnot-not-predicate-source: `ptxas`: "Arguments mismatch for instruction 'cnot'"
example : verdict (ins "cnot" ["b32"] [r "%r", .atom (.not "%p")]) = .invalid := by decide +kernel
-- cnot-not-predicate-source-b16
example : verdict (ins "cnot" ["b16"] [r "%bh", .atom (.not "%p")]) = .invalid := by decide +kernel
-- cnot-vector-register
example : verdict (ins "cnot" ["b32"] [r "%w", r "%w"]) = .invalid := by decide +kernel
-- cnot-vector-source
example : verdict (ins "cnot" ["b32"] [r "%br", r "%vb"]) = .invalid := by decide +kernel
-- cnot-special-register: special registers are "accessed through mov or cvt instructions" (chapter 10)
example : verdict (ins "cnot" ["b32"] [r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- cnot-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'cnot'"
example : verdict (ins "cnot" ["b32"] [.atom .bucket, r "%r"]) = .invalid := by decide +kernel
-- cnot-constant-destination
example : verdict (ins "cnot" ["b32"] [n 0, r "%r"]) = .invalid := by decide +kernel

/-! ### Constants

An integer constant is cut to the type. A floating-point constant goes with the bit-size
type of its size. -/

-- cnot-constant
example : verdict (ins "cnot" ["b32"] [r "%br", n 1]) = .accepted := by decide +kernel
-- cnot-zero
example : verdict (ins "cnot" ["b32"] [r "%br", n 0]) = .accepted := by decide +kernel
-- cnot-negative-constant
example : verdict (ins "cnot" ["b32"] [r "%br", neg 1]) = .accepted := by decide +kernel
-- cnot-constant-too-big: a constant is cut to the type
example : verdict (ins "cnot" ["b16"] [r "%bh", n 70000]) = .accepted := by decide +kernel
-- cnot-constant-cut-to-zero
example : verdict (ins "cnot" ["b16"] [r "%bh", n 65536]) = .accepted := by decide +kernel
-- cnot-sign-constant
example : verdict (ins "cnot" ["b32"] [r "%r", n 0x80000000]) = .accepted := by decide +kernel
-- cnot-warp-size
example : verdict (ins "cnot" ["b32"] [r "%r", .const .warpSize]) = .accepted := by decide +kernel
-- cnot-single-constant
example : verdict (ins "cnot" ["b32"] [r "%br", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- cnot-double-constant
example : verdict (ins "cnot" ["b64"] [r "%bd", .const (.f64Bits 0x3FF0000000000000)])
    = .accepted := by decide +kernel
-- cnot-decimal-constant
example : verdict (ins "cnot" ["b64"] [r "%bd", dec 1.5]) = .accepted := by decide +kernel
-- cnot-negative-decimal-constant
example : verdict (ins "cnot" ["b64"] [r "%bd", .const (.un .neg (.float 2.5))])
    = .accepted := by decide +kernel
-- cnot-negative-zero-constant
example : verdict (ins "cnot" ["b64"] [r "%bd", .const (.un .neg (.float 0))])
    = .accepted := by decide +kernel
-- cnot-decimal-constant-b32: a double is not of the size of `.b32`
example : verdict (ins "cnot" ["b32"] [r "%br", dec 1.5]) = .invalid := by decide +kernel
-- cnot-negative-zero-constant-b32
example : verdict (ins "cnot" ["b32"] [r "%br", .const (.un .neg (.float 0))])
    = .invalid := by decide +kernel
-- cnot-double-constant-b32
example : verdict (ins "cnot" ["b32"] [r "%br", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- cnot-single-constant-b64
example : verdict (ins "cnot" ["b64"] [r "%bd", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- cnot-single-constant-b16
example : verdict (ins "cnot" ["b16"] [r "%bh", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- cnot-one-operand
example : verdict (ins "cnot" ["b32"] [r "%r"]) = .invalid := by decide +kernel
-- cnot-three-operands
example : verdict (ins "cnot" ["b32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- cnot-address-operand
example : verdict (ins "cnot" ["b32"] [r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- cnot-vector-operand
example : verdict (ins "cnot" ["b32"] [r "%r", .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- cnot-variable
example : verdict (ins "cnot" ["b64"] [r "%d", r "g"]) = .invalid := by decide +kernel
-- cnot-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "cnot" ["b64"] [r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- cnot-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "cnot" ["b64"] [r "%d", r "inc"]) = .invalid := by decide +kernel
-- cnot-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3).
--   `k` is the kernel the instruction is in.
example : verdict (ins "cnot" ["b64"] [r "%d", r "k"]) = .invalid := by decide +kernel
-- cnot-kernel-b32: STRICTER
example : verdict (ins "cnot" ["b32"] [r "%r", r "k"]) = .invalid := by decide +kernel
-- cnot-kernel-b16: STRICTER: `ptxas` takes the name of the kernel with a type of 16 bits too
example : verdict (ins "cnot" ["b16"] [r "%h", r "k"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- cnot-guard
example : verdict (ins "cnot" ["b32"] [r "%r", r "%r"] (gd "%p")) = .accepted := by decide +kernel
-- cnot-guard-negated
example : verdict (ins "cnot" ["b64"] [r "%d", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- cnot-guard-component: DEVICE: D1. Where the guard is false the second component gets the
--   value of the first (`scripts/probes/cnot.py`).
example : verdict (ins "cnot" ["b32"] [sel "%v" 1, r "%r"] (gd "%p")) = .undefined := by decide +kernel
-- cnot-guard-first-component: DEVICE: D1. The first component keeps its value on the device,
--   as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "cnot" ["b32"] [sel "%v" 0, r "%r"] (gd "%p")) = .undefined := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "cnot" ["b32"] [sel "%v" i, r "%r"] (gd "%p")),
       verdict (ins "cnot" ["b32"] [sel "%v" i, r "%r"])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- The same for the other types, with a `.v2` register of the type.
example : (verdict (ins "cnot" ["b16"] [sel "%vh" 1, r "%bh"] (gd "%p" true)),
    verdict (ins "cnot" ["b64"] [sel "%vd" 1, r "%bd"] (gd "%p")),
    verdict (ins "cnot" ["b16"] [sel "%vh" 1, r "%bh"]),
    verdict (ins "cnot" ["b64"] [sel "%vd" 0, sel "%vd" 1]))
    = (.undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined.
example : (verdict (ins "cnot" ["pred"] [sel "%v" 1, r "%r"] (gd "%p")),
    verdict (ins "cnot" ["b32"] [sel "%v" 1, r "%d"] (gd "%p")),
    verdict (ins "cnot" ["b32"] [sel "%v" 1] (gd "%p")))
    = (.invalid, .invalid, .invalid) := by decide +kernel

/-! ### What the forms compute

"d = (a==0) ? 1 : 0", in the width of the type. -/

open PTX.Instructions.Cnot in
example : (value b16 (0 : BitVec 16), value b32 (0 : BitVec 32), value b64 (0 : BitVec 64))
    = (1, 1, 1) := by
  decide +kernel
open PTX.Instructions.Cnot in
example : (value b16 (1 : BitVec 16), value b16 (0x8000 : BitVec 16), value b32 (0xf0f0ff00 : BitVec 32),
    value b64 (0xffffffffffffffff : BitVec 64), value b64 (0x8000000000000000 : BitVec 64))
    = (0, 0, 0, 0, 0) := by
  decide +kernel
-- The bits of a negative zero are not zero.
open PTX.Instructions.Cnot in
example : (value b32 (0x80000000 : BitVec 32), value b32 (0x00000000 : BitVec 32))
    = (0, 1) := by decide +kernel
-- For 256 patterns of 16 bits, zero among them: 1 where the pattern is zero, 0 elsewhere.
open PTX.Instructions.Cnot in
example : ((List.range 256).all fun a =>
      (value b16 (BitVec.ofNat 16 (a * 257 + a / 3))).toNat
        == if a * 257 + a / 3 == 0 then 1 else 0)
    = true := by decide +kernel
-- The result is 0 or 1, of any type and for any source.
open PTX.Instructions.Cnot in
example (t : DataType) (x : BitVec t.width) : value t x = 1 ∨ value t x = 0 := by
  unfold value; split <;> simp

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "supported on all target architectures": a form
names its type and nothing else. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `cnot` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", ins "cnot" [t.name?.getD ""] [r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([b16, b32, b64].map fun t => Cnot.features ⟨t, .bucket, .bucket⟩)
    = [[⟨".b16"⟩], [⟨".b32"⟩], [⟨".b64"⟩]] := by decide +kernel
example : ([b16, b32, b64].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel
-- `.pred` is not a type of `cnot`, under any version.
example : validOn ⟨9, 5⟩ ⟨121, .a⟩ pred = false := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %x, 0xf0f0ff00
1  cnot.b32 %y, %x                 // 0
2  cnot.b32 %x, %y                 // 1
3  cnot.b32 %y, %y                 // the destination is the source: 1
4  mov.f32 %f, 0f80000000          // -0.0
5  cnot.b32 %s, %f                 // the bits of -0.0 are not zero: 0, into a `.u32` register
6  cnot.b16 %h, 0x10000            // a constant cut to 16 bits: 0, so 1
7  cnot.b64 %d, 1.5                // 0
8  cnot.b64 %e, %d                 // 1, into a `.u64` register
9  setp.eq.u32 %p, %s, 0           // true
10 @!%p cnot.b32 %x, 0             // not executed
11 @%p cnot.b32 %w, %s             // executed: 1
``` -/

def regs : List (String × DataType) :=
  [("%x", b32), ("%y", b32), ("%f", f32), ("%s", u32), ("%h", b16), ("%d", b64),
   ("%e", u64), ("%p", pred), ("%w", b32)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%x", n 0xf0f0ff00],
   ins "cnot" ["b32"] [r "%y", r "%x"],
   ins "cnot" ["b32"] [r "%x", r "%y"],
   ins "cnot" ["b32"] [r "%y", r "%y"],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0x80000000)],
   ins "cnot" ["b32"] [r "%s", r "%f"],
   ins "cnot" ["b16"] [r "%h", n 0x10000],
   ins "cnot" ["b64"] [r "%d", dec 1.5],
   ins "cnot" ["b64"] [r "%e", r "%d"],
   ins "setp" ["eq", "u32"] [r "%p", r "%s", n 0],
   ins "cnot" ["b32"] [r "%x", n 0] (gd "%p" true),
   ins "cnot" ["b32"] [r "%w", r "%s"] (gd "%p")]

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

example : results = some [some 1, some 1, some 0x80000000, some 0, some 1, some 0, some 1,
    some 1, some 1] := by
  decide +kernel

end PTX.Tests.Instructions.Cnot
