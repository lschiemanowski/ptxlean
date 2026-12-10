module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `abs` (9.7.1.11)

What the decoder of `PTXLean/Instructions/AbsInt.lean` says, with one example for each probe
on integer `abs` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `abs` is integer `abs`; what
the forms compute, the smallest number of each type among them; when they are there; and a
kernel, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/AbsIntVectors.lean`, which `scripts/probes/abs-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.AbsInt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### What `ptxas` says, and the decoder: the types

`.type = { .s16, .s32, .s64 }`, "only for signed integers", and no other modifier. -/

-- absint-s16
example : verdict (ins "abs" ["s16"] [r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- absint-s32: the example of the section, `abs.s32 r0,a;`
example : verdict (ins "abs" ["s32"] [r "%s", r "%s"])
    = .accepted := by decide +kernel
-- absint-s64
example : verdict (ins "abs" ["s64"] [r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- absint-u16: "only for signed integers"; `ptxas`: "Instruction 'abs' applies only to signed numeric types"
example : verdict (ins "abs" ["u16"] [r "%h", r "%h"])
    = .invalid := by decide +kernel
-- absint-u32
example : verdict (ins "abs" ["u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- absint-u64
example : verdict (ins "abs" ["u64"] [r "%d", r "%d"])
    = .invalid := by decide +kernel
-- absint-b16
example : verdict (ins "abs" ["b16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- absint-b32
example : verdict (ins "abs" ["b32"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- absint-b64
example : verdict (ins "abs" ["b64"] [r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- absint-s8
example : verdict (ins "abs" ["s8"] [r "%b", r "%b"])
    = .invalid := by decide +kernel
-- absint-s128
example : verdict (ins "abs" ["s128"] [r "%q", r "%q"])
    = .invalid := by decide +kernel
-- absint-pred
example : verdict (ins "abs" ["pred"] [r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- absint-s16x2
example : verdict (ins "abs" ["s16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- absint-s8x4
example : verdict (ins "abs" ["s8x4"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- absint-no-type
example : verdict (ins "abs" [] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-type-twice
example : verdict (ins "abs" ["s32", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-two-types
example : verdict (ins "abs" ["s32", "s16"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-sat
example : verdict (ins "abs" ["sat", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-ftz
example : verdict (ins "abs" ["ftz", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-rounded
example : verdict (ins "abs" ["rn", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-cc
example : verdict (ins "abs" ["cc", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-relu
example : verdict (ins "abs" ["relu", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-vector-modifier
example : verdict (ins "abs" ["v2", "s32"] [r "%w", r "%w"])
    = .invalid := by decide +kernel
-- absint-not-a-type
example : verdict (ins "abs" ["sync"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-pred-modifier: STRICTER: the syntax of 9.7.1.11 has one modifier, the type
example : verdict (ins "abs" ["pred", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-pred-after: STRICTER
example : verdict (ins "abs" ["s32", "pred"] [r "%s", r "%s"])
    = .invalid := by decide +kernel

/-! ### Registers

A register of the type, of the unsigned type or of the bit-size type of its size (5.2.1), or a component of a vector register of such a type. -/

-- absint-unsigned-registers
example : verdict (ins "abs" ["s32"] [r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- absint-bits-registers
example : verdict (ins "abs" ["s32"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absint-mixed-registers
example : verdict (ins "abs" ["s32"] [r "%r", r "%br"])
    = .accepted := by decide +kernel
-- absint-s16-registers
example : verdict (ins "abs" ["s16"] [r "%h", r "%bh"])
    = .accepted := by decide +kernel
-- absint-s64-registers
example : verdict (ins "abs" ["s64"] [r "%bd", r "%d"])
    = .accepted := by decide +kernel
-- absint-component-source
example : verdict (ins "abs" ["s32"] [r "%s", sel "%v" 0])
    = .accepted := by decide +kernel
-- absint-component-destination
example : verdict (ins "abs" ["s32"] [sel "%v" 1, r "%s"])
    = .accepted := by decide +kernel
-- absint-component-bits
example : verdict (ins "abs" ["s32"] [sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- absint-component-64
example : verdict (ins "abs" ["s64"] [sel "%vd" 1, r "%d"])
    = .accepted := by decide +kernel
-- absint-component-16
example : verdict (ins "abs" ["s16"] [sel "%vh" 0, r "%sh"])
    = .accepted := by decide +kernel
-- absint-float-registers: `ptxas`: "Arguments mismatch for instruction 'abs'"
example : verdict (ins "abs" ["s32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absint-float-source
example : verdict (ins "abs" ["s32"] [r "%s", r "%f"])
    = .invalid := by decide +kernel
-- absint-half-register
example : verdict (ins "abs" ["s16"] [r "%fh", r "%sh"])
    = .invalid := by decide +kernel
-- absint-double-register
example : verdict (ins "abs" ["s64"] [r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- absint-float-component
example : verdict (ins "abs" ["s32"] [r "%r", sel "%vf" 0])
    = .invalid := by decide +kernel
-- absint-half-pair-destination: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type
example : verdict (ins "abs" ["s32"] [r "%hx", r "%s"])
    = .invalid := by decide +kernel
-- absint-half-pair-source: STRICTER
example : verdict (ins "abs" ["s32"] [r "%s", r "%hx"])
    = .invalid := by decide +kernel
-- absint-wider-source
example : verdict (ins "abs" ["s32"] [r "%s", r "%d"])
    = .invalid := by decide +kernel
-- absint-wider-destination
example : verdict (ins "abs" ["s32"] [r "%d", r "%s"])
    = .invalid := by decide +kernel
-- absint-narrower-type
example : verdict (ins "abs" ["s16"] [r "%sh", r "%s"])
    = .invalid := by decide +kernel
-- absint-narrower-source
example : verdict (ins "abs" ["s32"] [r "%s", r "%sh"])
    = .invalid := by decide +kernel
-- absint-byte-source
example : verdict (ins "abs" ["s16"] [r "%sh", r "%b"])
    = .invalid := by decide +kernel
-- absint-predicate-source
example : verdict (ins "abs" ["s32"] [r "%s", r "%p"])
    = .invalid := by decide +kernel
-- absint-predicate-destination
example : verdict (ins "abs" ["s32"] [r "%p", r "%s"])
    = .invalid := by decide +kernel
-- absint-pred-not
example : verdict (ins "abs" ["s32"] [r "%s", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- absint-vector-register: `ptxas`: "Vector operand is not allowed for instruction 'abs'"
example : verdict (ins "abs" ["s32"] [r "%w", r "%w"])
    = .invalid := by decide +kernel
-- absint-vector-source
example : verdict (ins "abs" ["s32"] [r "%r", r "%w"])
    = .invalid := by decide +kernel
-- absint-special-register: special registers are "accessed through mov or cvt instructions" (chapter 10)
example : verdict (ins "abs" ["s32"] [r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- absint-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'abs'"
example : verdict (ins "abs" ["s32"] [.atom .bucket, r "%s"])
    = .invalid := by decide +kernel
-- absint-constant-destination
example : verdict (ins "abs" ["s32"] [n 0, r "%s"])
    = .invalid := by decide +kernel

/-! ### Constants

An integer constant is read with the type, its low bits (4.5.1). A floating-point constant has no value of an integer type. -/

-- absint-constant
example : verdict (ins "abs" ["s32"] [r "%s", n 5])
    = .accepted := by decide +kernel
-- absint-negative-constant
example : verdict (ins "abs" ["s32"] [r "%s", neg 5])
    = .accepted := by decide +kernel
-- absint-smallest-constant
example : verdict (ins "abs" ["s32"] [r "%s", neg 0x80000000])
    = .accepted := by decide +kernel
-- absint-sign-constant
example : verdict (ins "abs" ["s32"] [r "%s", n 0x80000000])
    = .accepted := by decide +kernel
-- absint-smallest-constant-64
example : verdict (ins "abs" ["s64"] [r "%d", neg 0x8000000000000000])
    = .accepted := by decide +kernel
-- absint-constant-too-big: a constant is cut to the type
example : verdict (ins "abs" ["s16"] [r "%sh", n 70000])
    = .accepted := by decide +kernel
-- absint-wide-constant
example : verdict (ins "abs" ["s32"] [r "%s", n 0x1ffffffff])
    = .accepted := by decide +kernel
-- absint-warp-size
example : verdict (ins "abs" ["s32"] [r "%s", .const .warpSize])
    = .accepted := by decide +kernel
-- absint-single-constant
example : verdict (ins "abs" ["s32"] [r "%s", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- absint-double-constant
example : verdict (ins "abs" ["s64"] [r "%d", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- absint-decimal-constant
example : verdict (ins "abs" ["s64"] [r "%d", dec 1.5])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- absint-one-operand
example : verdict (ins "abs" ["s32"] [r "%s"])
    = .invalid := by decide +kernel
-- absint-three-operands
example : verdict (ins "abs" ["s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-address-operand
example : verdict (ins "abs" ["s32"] [r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- absint-vector-operand
example : verdict (ins "abs" ["s32"] [r "%r", .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- absint-variable
example : verdict (ins "abs" ["s64"] [r "%d", r "g"])
    = .invalid := by decide +kernel
-- absint-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "abs" ["s64"] [r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- absint-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "abs" ["s64"] [r "%d", r "inc"])
    = .invalid := by decide +kernel
-- absint-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "abs" ["s64"] [r "%d", r "k"])
    = .invalid := by decide +kernel
-- absint-kernel-s32: STRICTER
example : verdict (ins "abs" ["s32"] [r "%r", r "k"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- absint-guard
example : verdict (ins "abs" ["s32"] [r "%s", r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- absint-guard-negated
example : verdict (ins "abs" ["s16"] [r "%sh", r "%h"] (gd "%p" true))
    = .accepted := by decide +kernel
-- absint-guard-component-source
example : verdict (ins "abs" ["s32"] [r "%r", sel "%v" 3] (gd "%p"))
    = .accepted := by decide +kernel
-- absint-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/abs.py`).
example : verdict (ins "abs" ["s32"] [sel "%v" 1, r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- absint-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "abs" ["s32"] [sel "%v" 0, r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- absint-guard-64-component: DEVICE: D1
example : verdict (ins "abs" ["s64"] [sel "%vd" 1, r "%d"] (gd "%p" true))
    = .undefined := by decide +kernel
-- absint-guard-16-component: DEVICE: D1
example : verdict (ins "abs" ["s16"] [sel "%vh" 1, r "%sh"] (gd "%p"))
    = .undefined := by decide +kernel
-- absint-guard-not-ptx: the type and the operands are checked before the guard
example : verdict (ins "abs" ["u32"] [sel "%v" 1, r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- absint-guard-float-not-ptx
example : verdict (ins "abs" ["s32"] [sel "%v" 1, r "%f"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### The other instructions with the opcode

Floating point (9.7.3.9, `Instructions/AbsFloat.lean`), and half precision (9.7.4.6),
which no file defines yet. -/

-- absint-f32: the other instructions with the opcode: floating point (9.7.3.9, `Instructions/AbsFloat.lean`), half precision (9.7.4.6)
example : verdict (ins "abs" ["f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- absint-ftz-f32
example : verdict (ins "abs" ["ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- absint-f64
example : verdict (ins "abs" ["f64"] [r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- absint-f16: half precision (9.7.4.6, `Instructions/AbsHalf.lean`)
example : verdict (ins "abs" ["f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- absint-f16x2: half precision; the section lists `.f16x2` registers for `.f16x2`
example : verdict (ins "abs" ["f16x2"] [r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- absint-bf16: half precision
example : verdict (ins "abs" ["bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- absint-bf16x2: half precision
example : verdict (ins "abs" ["bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absint-sat-f32
example : verdict (ins "abs" ["sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absint-relu-f32
example : verdict (ins "abs" ["relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absint-int-and-float: an integer type beside a floating-point one: this file's, and not PTX
example : verdict (ins "abs" ["s32", "f32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- absint-float-and-int
example : verdict (ins "abs" ["f32", "s32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "abs" ["s32"] [sel "%v" i, r "%s"] (gd "%p")),
       verdict (ins "abs" ["s32"] [sel "%v" i, r "%s"])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel

/-! ### Which `abs` is integer `abs`

An `abs` that names an integer type, or no floating-point type. One that names a
floating-point type and no integer type is floating-point or half-precision `abs`
(9.7.3.9, `Instructions/AbsFloat.lean`; 9.7.4.6, which no file defines yet). -/

open PTX.Instructions in
example : ([["s32"], ["s16"], ["s64"], ["u32"], ["b32"], ["s8"], [], ["sat"], ["pred", "s32"],
      ["pred"], ["s32", "f32"], ["f32", "s32"], ["f32"], ["ftz", "f32"], ["f64"], ["f16"],
      ["ftz", "f16x2"], ["bf16"], ["bf16x2"], ["sat", "f32"]].map fun mods =>
        AbsInt.claims { opcode := "abs", mods })
    = [true, true, true, true, true, true, true, true, true, true, true, true, false, false,
       false, false, false, false, false, false] := by decide +kernel
open PTX.Instructions in
example : (AbsInt.claims { opcode := "neg", mods := ["s32"] },
    AbsInt.claims { opcode := "vabsdiff", mods := ["s32", "s32", "s32"] }) = (false, false) := by
  decide +kernel

/-! ### What the forms compute

"d = |a|", `a` read as a signed number: `a` where it is not negative, `-a` where it is. The
smallest number of the type has no absolute value in the type, and gives itself (the header
of `AbsInt.lean` says why). -/

/-- The value of `abs.t` for an operand. -/
def value (t : DataType) (x : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.AbsInt.value t x

example : (value s16 (5 : BitVec 16), value s16 (0xfffb : BitVec 16), value s16 (0 : BitVec 16),
    value s16 (0x7fff : BitVec 16), value s16 (0x8001 : BitVec 16), value s16 (0xffff : BitVec 16))
    = (5, 5, 0, 0x7fff, 0x7fff, 1) := by decide +kernel
example : (value s32 (0xfffffff6 : BitVec 32), value s32 (0x7fffffff : BitVec 32),
    value s32 (0x80000001 : BitVec 32), value s32 (0xcafef00d : BitVec 32),
    value s32 (0x12345678 : BitVec 32))
    = (10, 0x7fffffff, 0x7fffffff, 0x35010ff3, 0x12345678) := by decide +kernel
example : (value s64 (0xffffffffffffffff : BitVec 64), value s64 (0x7fffffffffffffff : BitVec 64),
    value s64 (0x8000000000000001 : BitVec 64), value s64 (0xdeadbeefcafef00d : BitVec 64))
    = (1, 0x7fffffffffffffff, 0x7fffffffffffffff, 0x2152411035010ff3) := by decide +kernel
-- The smallest number of each type: its low bits of `-a`, which are those of `a`.
example : (value s16 (0x8000 : BitVec 16), value s32 (0x80000000 : BitVec 32),
    value s64 (0x8000000000000000 : BitVec 64))
    = (0x8000, 0x80000000, 0x8000000000000000) := by decide +kernel
-- The bits of a floating-point number: `-1.0` negated as an integer, `3.0` as it is.
example : (value s32 (0xbf800000 : BitVec 32), value s32 (0x40400000 : BitVec 32),
    value s64 (0xbff0000000000000 : BitVec 64), value s16 (0xbc00 : BitVec 16))
    = (0x40800000, 0x40400000, 0x4010000000000000, 0x4400) := by decide +kernel
-- For 256 patterns of 16 bits: the result is the absolute value of the source as a signed
-- number, except for the smallest number, which gives itself.
example : ((List.range 256).all fun a =>
      let x := BitVec.ofNat 16 (a * 257 + a / 3)
      (value s16 x).toInt ==
        if x.toInt == -32768 then -32768 else (x.toInt.natAbs : Int))
    = true := by decide +kernel
-- It is Lean's `BitVec.abs`.
example (x : BitVec 32) : value s32 x = x.abs := rfl

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "supported on all target architectures": a form
names its type and nothing else. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `abs` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", ins "abs" [t.name?.getD ""] [r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([s16, s32, s64].map fun t => AbsInt.features ⟨t, .bucket, .bucket⟩)
    = [[⟨".s16"⟩], [⟨".s32"⟩], [⟨".s64"⟩]] := by decide +kernel
example : ([s16, s32, s64].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.s32 %a, -7
1  abs.s32 %b, %a                      // 7
2  mov.u32 %c, 0x80000000
3  abs.s32 %c, %c                      // the smallest number, in a `.u32` register: itself
4  abs.s16 %h, 70000                   // the low 16 bits, 4464, are positive: 4464
5  abs.s16 %i, 65535                   // the low 16 bits are -1: 1, into a `.b16` register
6  abs.s64 %d, -9223372036854775808    // the smallest number: itself
7  mov.f32 %f, 0fBF800000              // -1.0
8  mov.b32 %g, %f
9  abs.s32 %e, %g                      // the bits of -1.0, negated: 0x40800000
10 setp.eq.s32 %q, %b, 7               // true
11 @!%q abs.s32 %b, 0                  // not executed
12 @%q abs.s64 %w, -1                  // executed: 1, into a `.u64` register
``` -/

def regs : List (String × DataType) :=
  [("%a", s32), ("%b", s32), ("%c", u32), ("%h", s16), ("%i", b16), ("%d", s64), ("%f", f32),
   ("%g", b32), ("%e", s32), ("%q", pred), ("%w", u64)]

def body : List Stmt :=
  [ins "mov" ["s32"] [r "%a", neg 7],
   ins "abs" ["s32"] [r "%b", r "%a"],
   ins "mov" ["u32"] [r "%c", n 0x80000000],
   ins "abs" ["s32"] [r "%c", r "%c"],
   ins "abs" ["s16"] [r "%h", n 70000],
   ins "abs" ["s16"] [r "%i", n 65535],
   ins "abs" ["s64"] [r "%d", neg 0x8000000000000000],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0xBF800000)],
   ins "mov" ["b32"] [r "%g", r "%f"],
   ins "abs" ["s32"] [r "%e", r "%g"],
   ins "setp" ["eq", "s32"] [r "%q", r "%b", n 7],
   ins "abs" ["s32"] [r "%b", n 0] (gd "%q" true),
   ins "abs" ["s64"] [r "%w", neg 1] (gd "%q")]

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

example : results = some [some 0xfffffff9, some 7, some 0x80000000, some 0x1170, some 1,
    some 0x8000000000000000, some 0xbf800000, some 0xbf800000, some 0x40800000, some 1,
    some 1] := by
  decide +kernel

end PTX.Tests.Instructions.AbsInt
