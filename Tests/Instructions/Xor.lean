module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `xor` (9.7.9.3)

What the decoder of `PTXLean/Instructions/Xor.lean` says, with one example for each probe
on `xor` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from
which version and on which targets they are there; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/XorVectors.lean`, which
`scripts/probes/xor-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Xor

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .pred, .b16, .b32, .b64 }`, and no other modifier. -/

-- xor-pred
example : verdict (ins "xor" ["pred"] [r "%p", r "%p", r "%p2"]) = .accepted := by decide +kernel
-- xor-b16
example : verdict (ins "xor" ["b16"] [r "%bh", r "%bh", r "%bh"]) = .accepted := by decide +kernel
-- xor-b32: an example of the section, `xor.b32 d,q,r;`
example : verdict (ins "xor" ["b32"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- xor-b64
example : verdict (ins "xor" ["b64"] [r "%bd", r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- xor-one-register: one register as the destination and as both sources
example : verdict (ins "xor" ["b32"] [r "%r", r "%r", r "%r"]) = .accepted := by decide +kernel
-- xor-b8
example : verdict (ins "xor" ["b8"] [r "%b", r "%b", r "%b"]) = .invalid := by decide +kernel
-- xor-b128
example : verdict (ins "xor" ["b128"] [r "%q", r "%q", r "%q"]) = .invalid := by decide +kernel
-- xor-u16
example : verdict (ins "xor" ["u16"] [r "%h", r "%h", r "%h"]) = .invalid := by decide +kernel
-- xor-u32
example : verdict (ins "xor" ["u32"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- xor-s32
example : verdict (ins "xor" ["s32"] [r "%s", r "%s", r "%s"]) = .invalid := by decide +kernel
-- xor-u64
example : verdict (ins "xor" ["u64"] [r "%d", r "%d", r "%d"]) = .invalid := by decide +kernel
-- xor-f32
example : verdict (ins "xor" ["f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
-- xor-u8x4
example : verdict (ins "xor" ["u8x4"] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- xor-no-type
example : verdict (ins "xor" [] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- xor-type-twice
example : verdict (ins "xor" ["b32", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- xor-two-types
example : verdict (ins "xor" ["b32", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- xor-pred-modifier: `ptxas` takes `.pred` as a modifier of `add` and `sub`, and not of `xor`
example : verdict (ins "xor" ["pred", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- xor-sat
example : verdict (ins "xor" ["sat", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- xor-rounded
example : verdict (ins "xor" ["rn", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- xor-ftz
example : verdict (ins "xor" ["ftz", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- xor-cc
example : verdict (ins "xor" ["cc", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- xor-vector-modifier
example : verdict (ins "xor" ["v2", "b32"] [r "%w", r "%w", r "%w"]) = .invalid := by decide +kernel
-- xor-not-a-type
example : verdict (ins "xor" ["sync"] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel

/-! ### Registers

"The size of the operands must match, but not necessarily the type": a register of any
fundamental type of the size, and for `.pred` a predicate register. -/

-- xor-unsigned-registers
example : verdict (ins "xor" ["b32"] [r "%r", r "%r", r "%r2"]) = .accepted := by decide +kernel
-- xor-mixed-registers
example : verdict (ins "xor" ["b32"] [r "%s", r "%r", r "%br"]) = .accepted := by decide +kernel
-- xor-float-registers
example : verdict (ins "xor" ["b32"] [r "%f", r "%f", n 0x80000000])
    = .accepted := by decide +kernel
-- xor-half-registers
example : verdict (ins "xor" ["b16"] [r "%fh", r "%sh", r "%h"]) = .accepted := by decide +kernel
-- xor-half-pair-register
example : verdict (ins "xor" ["b32"] [r "%hx", r "%hx", r "%br"]) = .accepted := by decide +kernel
-- xor-double-registers
example : verdict (ins "xor" ["b64"] [r "%fd", r "%d", r "%bd"]) = .accepted := by decide +kernel
-- xor-component-source
example : verdict (ins "xor" ["b32"] [r "%r", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- xor-component-destination
example : verdict (ins "xor" ["b32"] [sel "%v" 0, r "%r", r "%r2"]) = .accepted := by decide +kernel
-- xor-component-bits
example : verdict (ins "xor" ["b32"] [sel "%vb" 0, r "%f", sel "%vb" 1])
    = .accepted := by decide +kernel
-- xor-wider-source
example : verdict (ins "xor" ["b32"] [r "%r", r "%d", r "%r"]) = .invalid := by decide +kernel
-- xor-wider-destination
example : verdict (ins "xor" ["b32"] [r "%d", r "%r", r "%r"]) = .invalid := by decide +kernel
-- xor-narrower-type
example : verdict (ins "xor" ["b16"] [r "%bh", r "%r", r "%bh"]) = .invalid := by decide +kernel
-- xor-narrower-source
example : verdict (ins "xor" ["b32"] [r "%r", r "%b", r "%r"]) = .invalid := by decide +kernel
-- xor-predicate-source: predicates go with predicates only
example : verdict (ins "xor" ["b32"] [r "%r", r "%p", r "%r"]) = .invalid := by decide +kernel
-- xor-predicate-destination
example : verdict (ins "xor" ["b32"] [r "%p", r "%r", r "%r"]) = .invalid := by decide +kernel
-- xor-pred-integer-source
example : verdict (ins "xor" ["pred"] [r "%p", r "%r", r "%p"]) = .invalid := by decide +kernel
-- xor-pred-integer-destination
example : verdict (ins "xor" ["pred"] [r "%r", r "%p", r "%p"]) = .invalid := by decide +kernel
-- xor-vector-register
example : verdict (ins "xor" ["b32"] [r "%w", r "%w", r "%w"]) = .invalid := by decide +kernel
-- xor-special-register: special registers are "accessed through mov or cvt instructions" (chapter 10)
example : verdict (ins "xor" ["b32"] [r "%r", r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- xor-pred-special-register
example : verdict (ins "xor" ["pred"] [r "%p", r "%p", r "%is_explicit_cluster"])
    = .invalid := by decide +kernel
-- xor-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'xor'"
example : verdict (ins "xor" ["b32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- xor-pred-bucket
example : verdict (ins "xor" ["pred"] [.atom .bucket, r "%p", r "%p"])
    = .invalid := by decide +kernel
-- xor-pred-not: STRICTER: the syntax of 9.7.9.3 has no `{!}` before a source, which the
--   spec writes where a complement is an operand (`setp`, `vote`).
example : verdict (ins "xor" ["pred"] [r "%p", .atom (.not "%p"), r "%p2"])
    = .invalid := by decide +kernel
-- xor-pred-not-second: STRICTER
example : verdict (ins "xor" ["pred"] [r "%p", r "%p", .atom (.not "%p2")])
    = .invalid := by decide +kernel

/-! ### Constants

An integer constant is cut to the type, and for a predicate it is true if it is not zero.
A floating-point constant goes with the bit-size type of its size. -/

-- xor-constant
example : verdict (ins "xor" ["b32"] [r "%br", r "%br", n 1]) = .accepted := by decide +kernel
-- xor-b16-constant: an example of the section, `xor.b16 d,x,0x0001;`
example : verdict (ins "xor" ["b16"] [r "%bh", r "%bh", n 0x0001]) = .accepted := by decide +kernel
-- xor-constants
example : verdict (ins "xor" ["b32"] [r "%br", n 1, n 2]) = .accepted := by decide +kernel
-- xor-negative-constant
example : verdict (ins "xor" ["b32"] [r "%br", r "%br", neg 1]) = .accepted := by decide +kernel
-- xor-constant-too-big: a constant is cut to the type
example : verdict (ins "xor" ["b16"] [r "%bh", r "%bh", n 70000]) = .accepted := by decide +kernel
-- xor-warp-size
example : verdict (ins "xor" ["b32"] [r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- xor-single-constant
example : verdict (ins "xor" ["b32"] [r "%br", r "%br", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- xor-single-constants
example : verdict (ins "xor" ["b32"] [r "%br", .const (.f32Bits 0x3F800000), .const (.f32Bits 0xBF800000)])
    = .accepted := by decide +kernel
-- xor-double-constant
example : verdict (ins "xor" ["b64"] [r "%bd", r "%bd", .const (.f64Bits 0x3FF0000000000000)])
    = .accepted := by decide +kernel
-- xor-decimal-constant
example : verdict (ins "xor" ["b64"] [r "%bd", r "%bd", dec 1.5]) = .accepted := by decide +kernel
-- xor-decimal-constant-b32: a double is not of the size of `.b32`
example : verdict (ins "xor" ["b32"] [r "%br", r "%br", dec 1.5]) = .invalid := by decide +kernel
-- xor-double-constant-b32
example : verdict (ins "xor" ["b32"] [r "%br", r "%br", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- xor-single-constant-b64
example : verdict (ins "xor" ["b64"] [r "%bd", r "%bd", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- xor-single-constant-b16
example : verdict (ins "xor" ["b16"] [r "%bh", r "%bh", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- xor-pred-constant
example : verdict (ins "xor" ["pred"] [r "%p", r "%p", n 1]) = .accepted := by decide +kernel
-- xor-pred-constants
example : verdict (ins "xor" ["pred"] [r "%p", n 0, n 2]) = .accepted := by decide +kernel
-- xor-pred-negative-constant
example : verdict (ins "xor" ["pred"] [r "%p", r "%p", neg 1]) = .accepted := by decide +kernel
-- xor-pred-wide-constant
example : verdict (ins "xor" ["pred"] [r "%p", r "%p", n 0x100000000])
    = .accepted := by decide +kernel
-- xor-pred-decimal-constant
example : verdict (ins "xor" ["pred"] [r "%p", r "%p", dec 1.5]) = .invalid := by decide +kernel
-- xor-pred-single-constant
example : verdict (ins "xor" ["pred"] [r "%p", r "%p", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- xor-two-operands
example : verdict (ins "xor" ["b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- xor-four-operands
example : verdict (ins "xor" ["b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- xor-address-operand
example : verdict (ins "xor" ["b32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- xor-vector-operand
example : verdict (ins "xor" ["b32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- xor-variable
example : verdict (ins "xor" ["b64"] [r "%d", r "%d", r "g"]) = .invalid := by decide +kernel
-- xor-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "xor" ["b64"] [r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- xor-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "xor" ["b64"] [r "%d", r "%d", r "inc"]) = .invalid := by decide +kernel
-- xor-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3).
--   `k` is the kernel the instruction is in.
example : verdict (ins "xor" ["b64"] [r "%d", r "%d", r "k"]) = .invalid := by decide +kernel
-- xor-kernel-b32: STRICTER
example : verdict (ins "xor" ["b32"] [r "%r", r "%r", r "k"]) = .invalid := by decide +kernel
-- xor-kernel-first: STRICTER
example : verdict (ins "xor" ["b64"] [r "%d", r "k", r "%d"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- xor-guard
example : verdict (ins "xor" ["b32"] [r "%r", r "%r", n 1] (gd "%p"))
    = .accepted := by decide +kernel
-- xor-guard-negated
example : verdict (ins "xor" ["pred"] [r "%p2", r "%p2", r "%p"] (gd "%p" true))
    = .accepted := by decide +kernel
-- xor-guard-component: DEVICE: D1. Where the guard is false the second component gets the
--   value of the first (`scripts/probes/xor.py`).
example : verdict (ins "xor" ["b32"] [sel "%v" 1, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel
-- xor-guard-first-component: DEVICE: D1. The first component keeps its value on the device,
--   as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "xor" ["b32"] [sel "%v" 0, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel

-- xor-guard-components: a guarded write to any component is refused, and without a guard
--   a component is a destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "xor" ["b32"] [sel "%v" i, r "%r", n 1] (gd "%p")),
       verdict (ins "xor" ["b32"] [sel "%v" i, r "%r", n 1])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- The same for the other bit-size types, with a `.v2` register of the type.
example : (verdict (ins "xor" ["b16"] [sel "%vh" 1, r "%bh", n 1] (gd "%p" true)),
    verdict (ins "xor" ["b64"] [sel "%vd" 1, r "%bd", n 1] (gd "%p")),
    verdict (ins "xor" ["b16"] [sel "%vh" 1, r "%bh", n 1]),
    verdict (ins "xor" ["b64"] [sel "%vd" 0, r "%bd", sel "%vd" 1]))
    = (.undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined.
example : (verdict (ins "xor" ["u32"] [sel "%v" 1, r "%r", n 1] (gd "%p")),
    verdict (ins "xor" ["b32"] [sel "%v" 1, r "%d", n 1] (gd "%p")),
    verdict (ins "xor" ["b32"] [sel "%v" 1, r "%r"] (gd "%p")))
    = (.invalid, .invalid, .invalid) := by decide +kernel

/-! ### What the forms compute

"d = a ^ b": the bits that are set in exactly one of the two. -/

open PTX.Instructions.Xor in
example : (value b16 (0xff0f : BitVec 16) 0x3cf5, value b32 (0xf0f0ff00 : BitVec 32) 0x0ff0f0f0,
    value b64 (0x0123456789abcdef : BitVec 64) 0xfedcba9876543210,
    value b32 (0xffffffff : BitVec 32) 0, value b64 (0xffffffffffffffff : BitVec 64) 0xffffffffffffffff,
    value b16 (0x8000 : BitVec 16) 0x8000)
    = (0xc3fa, 0xff000ff0, 0xffffffffffffffff, 0xffffffff, 0, 0) := by
  decide +kernel
-- The second example of the section, `xor.b16 d,x,0x0001;`: the lowest bit is changed.
open PTX.Instructions.Xor in
example : (value b16 (0xfffe : BitVec 16) 0x0001, value b16 (0x0001 : BitVec 16) 0x0001)
    = (0xffff, 0) := by decide +kernel
-- With the bit of the sign, the sign of a single is changed: -1.0 and 1.0.
open PTX.Instructions.Xor in
example : (value b32 (0xbf800000 : BitVec 32) 0x80000000, value b32 (0x3f800000 : BitVec 32) 0x80000000)
    = (0x3f800000, 0xbf800000) := by decide +kernel
-- A predicate is one bit: true where the two differ ("inequality").
open PTX.Instructions.Xor in
example : (value pred (0 : BitVec 1) 0, value pred (0 : BitVec 1) 1, value pred (1 : BitVec 1) 0,
    value pred (1 : BitVec 1) 1) = (0, 1, 1, 0) := by decide +kernel
-- Bit by bit: bit `i` of the result is set where it is set in one source and not in the
-- other, for 16 by 16 patterns of 16 bits.
open PTX.Instructions.Xor in
example : ((List.range 16).all fun a => (List.range 16).all fun b =>
      (List.range 16).all fun i =>
        (value b16 (BitVec.ofNat 16 (a * 4369)) (BitVec.ofNat 16 (b * 3855 + a))).getLsbD i
          == ((BitVec.ofNat 16 (a * 4369)).getLsbD i != (BitVec.ofNat 16 (b * 3855 + a)).getLsbD i))
    = true := by decide +kernel
-- A value with itself is zero, with zero it is itself, with all ones its complement, and
-- the same second source twice gives the first back: for 16 by 16 patterns of 32 bits.
open PTX.Instructions.Xor in
example : ((List.range 16).all fun a => (List.range 16).all fun b =>
      let x := BitVec.ofNat 32 (a * 286331153 + b)
      let y := BitVec.ofNat 32 (b * 252645135 + a * 65536)
      value b32 x x == 0 && value b32 x 0 == x && value b32 x 0xffffffff == ~~~x &&
        value b32 (value b32 x y) y == x && value b32 x y == value b32 y x)
    = true := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "supported on all target architectures": a form
names its type and nothing else. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `xor` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", ins "xor" [t.name?.getD ""] [r "%x", r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([pred, b16, b32, b64].map fun t => Xor.features ⟨t, .bucket, .bucket, .bucket⟩)
    = [[⟨".pred"⟩], [⟨".b16"⟩], [⟨".b32"⟩], [⟨".b64"⟩]] := by decide +kernel
example : ([pred, b16, b32, b64].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### The types, and the opcode

The types of `xor` are those the group has for its logic instructions
(`LogicShift.logicTypes`), and the decoder of the set gives an `xor` the form of `xor`. -/

example : PTX.Instructions.Xor.types = [pred, b16, b32, b64] := by decide +kernel
open PTX.Instructions in
example : (match Instructions.decode { version := ⟨9, 2⟩, arch := ⟨120, .base⟩ }
        { opcode := "xor", mods := ["b32"],
          operands := [.atom (.reg ⟨0, ⟨b32, 1⟩⟩), .atom (.reg ⟨0, ⟨b32, 1⟩⟩),
            .atom (.reg ⟨0, ⟨b32, 1⟩⟩)] } with
      | .ok (.xor f) => f.t == b32
      | _ => false) = true := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %x, 0xf0f0ff00
1  mov.b32 %y, 0x0ff0f0f0
2  xor.b32 %z, %x, %y              // 0xff000ff0
3  xor.b32 %x, %x, 0xffff          // the destination is a source
4  mov.f32 %f, 0fBF800000          // -1.0
5  xor.b32 %s, %f, 0x80000000      // the sign changed: 1.0, into a `.u32` register
6  xor.b16 %h, 0x1ffff, -2         // two constants, each cut to 16 bits
7  xor.b64 %d, -1, 1.5             // the complement of the bits of the double
8  setp.eq.u32 %p, %s, 0           // false
9  xor.pred %q, 2, 0               // a constant that is not zero and one that is: true
10 xor.pred %t, %q, %p             // true and false: true
11 xor.pred %u, 2, 0x100000000     // two constants that are not zero: false
12 @%p xor.b32 %y, %y, %y          // not executed
13 @%q xor.b32 %w, %y, 0f3F800000  // executed: with the bits of 1.0
14 xor.b32 %e, %z, %z              // a register with itself: zero
``` -/

def regs : List (String × DataType) :=
  [("%x", b32), ("%y", b32), ("%z", b32), ("%f", f32), ("%s", u32), ("%h", b16), ("%d", b64),
   ("%p", pred), ("%q", pred), ("%t", pred), ("%u", pred), ("%w", b32), ("%e", b32)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%x", n 0xf0f0ff00], ins "mov" ["b32"] [r "%y", n 0x0ff0f0f0],
   ins "xor" ["b32"] [r "%z", r "%x", r "%y"],
   ins "xor" ["b32"] [r "%x", r "%x", n 0xffff],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0xBF800000)],
   ins "xor" ["b32"] [r "%s", r "%f", n 0x80000000],
   ins "xor" ["b16"] [r "%h", n 0x1ffff, neg 2],
   ins "xor" ["b64"] [r "%d", neg 1, dec 1.5],
   ins "setp" ["eq", "u32"] [r "%p", r "%s", n 0],
   ins "xor" ["pred"] [r "%q", n 2, n 0],
   ins "xor" ["pred"] [r "%t", r "%q", r "%p"],
   ins "xor" ["pred"] [r "%u", n 2, n 0x100000000],
   ins "xor" ["b32"] [r "%y", r "%y", r "%y"] (gd "%p"),
   ins "xor" ["b32"] [r "%w", r "%y", .const (.f32Bits 0x3F800000)] (gd "%q"),
   ins "xor" ["b32"] [r "%e", r "%z", r "%z"]]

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

example : results = some [some 0xf0f000ff, some 0x0ff0f0f0, some 0xff000ff0, some 0xbf800000,
    some 0x3f800000, some 0x0001, some 0xc007ffffffffffff, some 0, some 1, some 1, some 0,
    some 0x3070f0f0, some 0] := by
  decide +kernel

end PTX.Tests.Instructions.Xor
