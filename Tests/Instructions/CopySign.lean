module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `copysign`

What the decoder of `PTXLean/Instructions/CopySign.lean` says, with one example for each probe
on `copysign` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which instructions it claims; the
feature of `copysign`; what it computes on the bits, NaNs among them; and a kernel, stepped.
What the device gives is in `Tests/Instructions/CopySignVectors.lean`.
-/

namespace PTX.Tests.Instructions.CopySign

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- copysign-f32: the forms of the section, and its examples `copysign.f32 x, y, z;` and `copysign.f64 A, B, C;`
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- copysign-f64
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- copysign-ftz: modifiers: the section has none but the type
example : verdict (ins "copysign" ["ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-ftz-after-type
example : verdict (ins "copysign" ["f32", "ftz"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-f64-ftz
example : verdict (ins "copysign" ["ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- copysign-rounding
example : verdict (ins "copysign" ["rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-sat
example : verdict (ins "copysign" ["sat", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-approx
example : verdict (ins "copysign" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-abs
example : verdict (ins "copysign" ["abs", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-pred-modifier
example : verdict (ins "copysign" ["pred", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-no-type
example : verdict (ins "copysign" [] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-type-twice
example : verdict (ins "copysign" ["f32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-two-types
example : verdict (ins "copysign" ["f32", "f64"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-f16: types the section does not have
example : verdict (ins "copysign" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- copysign-bf16
example : verdict (ins "copysign" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- copysign-f16x2
example : verdict (ins "copysign" ["f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- copysign-f32x2
example : verdict (ins "copysign" ["f32x2"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- copysign-b32
example : verdict (ins "copysign" ["b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- copysign-s32
example : verdict (ins "copysign" ["s32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- copysign-bits-register: operands: registers
example : verdict (ins "copysign" ["f32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- copysign-f64-bits-register
example : verdict (ins "copysign" ["f64"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- copysign-bits-source
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", r "%br"])
    = .accepted := by decide +kernel
-- copysign-f64-bits-source
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%bd", r "%fd"])
    = .accepted := by decide +kernel
-- copysign-integer-register
example : verdict (ins "copysign" ["f32"] [r "%f", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- copysign-integer-destination
example : verdict (ins "copysign" ["f32"] [r "%r", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-double-register
example : verdict (ins "copysign" ["f32"] [r "%f", r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- copysign-f64-u64-register
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%d", r "%fd"])
    = .invalid := by decide +kernel
-- copysign-half-register
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", r "%fh"])
    = .invalid := by decide +kernel
-- copysign-b16-register
example : verdict (ins "copysign" ["f32"] [r "%f", r "%bh", r "%f"])
    = .invalid := by decide +kernel
-- copysign-f64-b32-register
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%br", r "%fd"])
    = .invalid := by decide +kernel
-- copysign-b64-destination
example : verdict (ins "copysign" ["f32"] [r "%bd", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-constant-a: operands: constants
example : verdict (ins "copysign" ["f32"] [r "%f", .atom (.imm (.f32Bits 0x3f800000)), r "%f"])
    = .accepted := by decide +kernel
-- copysign-constant-b
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", .atom (.imm (.f32Bits 0xbf800000))])
    = .accepted := by decide +kernel
-- copysign-decimal-constants
example : verdict (ins "copysign" ["f32"] [r "%f", dec (3/2), dec (-5/2)])
    = .accepted := by decide +kernel
-- copysign-double-constant
example : verdict (ins "copysign" ["f32"] [r "%f", .atom (.imm (.f64Bits 0x3ff8000000000000)), r "%f"])
    = .accepted := by decide +kernel
-- copysign-f64-decimal-constant
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%fd", dec (3/2)])
    = .accepted := by decide +kernel
-- copysign-f64-double-constant
example : verdict (ins "copysign" ["f64"] [r "%fd", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%fd"])
    = .accepted := by decide +kernel
-- copysign-integer-constant
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", n 1])
    = .invalid := by decide +kernel
-- copysign-negative-integer-constant
example : verdict (ins "copysign" ["f32"] [r "%f", neg 1, r "%f"])
    = .invalid := by decide +kernel
-- copysign-f64-integer-constant
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%fd", n 1])
    = .invalid := by decide +kernel
-- copysign-hex-integer-constant
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", n 0x3f800000])
    = .invalid := by decide +kernel
-- copysign-warp-size
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", .const .warpSize])
    = .invalid := by decide +kernel
-- copysign-components: operands: components of a vector register
example : verdict (ins "copysign" ["f32"] [sel "%vb" 0, sel "%vb" 1, sel "%vf" 2])
    = .accepted := by decide +kernel
-- copysign-component-destination
example : verdict (ins "copysign" ["f32"] [sel "%vf" 3, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- copysign-f64-components
example : verdict (ins "copysign" ["f64"] [sel "%vd" 1, sel "%vd" 0, r "%fd"])
    = .accepted := by decide +kernel
-- copysign-vector
example : verdict (ins "copysign" ["f32"] [r "%vf", r "%vf", r "%vf"])
    = .invalid := by decide +kernel
-- copysign-braces
example : verdict (ins "copysign" ["f32"] [.braces [.ident "%f"], r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-bucket: operands that are none of these
example : verdict (ins "copysign" ["f32"] [.atom .bucket, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-bucket-source
example : verdict (ins "copysign" ["f32"] [r "%f", .atom .bucket, r "%f"])
    = .invalid := by decide +kernel
-- copysign-special-register
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- copysign-predicate
example : verdict (ins "copysign" ["f32"] [r "%f", r "%p", r "%f"])
    = .invalid := by decide +kernel
-- copysign-not-predicate
example : verdict (ins "copysign" ["f32"] [r "%f", .atom (.not "%p"), r "%f"])
    = .invalid := by decide +kernel
-- copysign-variable
example : verdict (ins "copysign" ["f32"] [r "%f", r "g", r "%f"])
    = .invalid := by decide +kernel
-- copysign-variable-offset
example : verdict (ins "copysign" ["f32"] [r "%f", .atom (.sum "g" (.int 4)), r "%f"])
    = .invalid := by decide +kernel
-- copysign-f64-variable
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%fd", r "g"])
    = .invalid := by decide +kernel
-- copysign-f64-variable-offset
example : verdict (ins "copysign" ["f64"] [r "%fd", .atom (.sum "g" (.int 4)), r "%fd"])
    = .invalid := by decide +kernel
-- copysign-address
example : verdict (ins "copysign" ["f32"] [r "%f", .brackets [.atom (.ident "%d")], r "%f"])
    = .invalid := by decide +kernel
-- copysign-two-operands
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-four-operands
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-pair-destination
example : verdict (ins "copysign" ["f32"] [.alt (.ident "%f") (.ident "%p"), r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-constant-destination
example : verdict (ins "copysign" ["f32"] [dec 1, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- copysign-guard: guards
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- copysign-f64-guard-negated
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%fd", r "%fd"] (gd "%p" true))
    = .accepted := by decide +kernel
-- copysign-guard-component-source
example : verdict (ins "copysign" ["f32"] [r "%f", sel "%vf" 0, sel "%vb" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- copysign-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/copysign.py`).
example : verdict (ins "copysign" ["f32"] [sel "%vf" 1, r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- copysign-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "copysign" ["f32"] [sel "%vb" 0, r "%f", r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- copysign-f64-guard-component: DEVICE: D1
example : verdict (ins "copysign" ["f64"] [sel "%vd" 1, r "%fd", r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- copysign-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "copysign" ["f32"] [sel "%vf" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- copysign-single-constant-f64: STRICTER: a single-precision constant in `copysign.f64`; the device reads its 32 bits extended with zeros (`scripts/probes/copysign.py`)
example : verdict (ins "copysign" ["f64"] [r "%fd", .atom (.imm (.f32Bits 0x3f800000)), r "%fd"])
    = .invalid := by decide +kernel
-- copysign-f64-single-constant-b: STRICTER: the same as `b`
example : verdict (ins "copysign" ["f64"] [r "%fd", r "%fd", .atom (.imm (.f32Bits 0xff800001))])
    = .invalid := by decide +kernel
-- copysign-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "copysign" ["f32"] [r "%f", r "%f", r "inc"])
    = .invalid := by decide +kernel
-- copysign-kernel: STRICTER: the same with the kernel and `.f64`
example : verdict (ins "copysign" ["f64"] [r "%fd", r "k", r "%fd"])
    = .invalid := by decide +kernel

/-! ### Which instructions it claims

Every `copysign`: chapter 9.7 has no other instruction with the opcode. -/

open PTX.Instructions in
example : ([["f32"], ["f64"], ["ftz", "f32"], ["f16"], []].map
        fun mods => CopySign.claims { opcode := "copysign", mods })
    = [true, true, true, true, true] := by decide +kernel
open PTX.Instructions in
example : (CopySign.claims { opcode := "abs", mods := ["f32"] },
    CopySign.claims { opcode := "copysig", mods := ["f32"] }) = (false, false) := by decide +kernel

/-! ### Versions and targets

"Introduced in PTX ISA version 2.0", "Requires `sm_20` or higher": the feature `copysign`
(`Instructions/Features.lean`). On the versions `ptxas` takes, from 6.3 on, the version always
holds; the target decides there. -/

def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75` and PTX 6.3: the `ptxas` at hand takes none.
example : ([(⟨1, 5⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩), (⟨2, 0⟩, ⟨20, .base⟩),
      (⟨7, 0⟩, ⟨13, .base⟩), (⟨7, 0⟩, ⟨20, .base⟩), (⟨7, 0⟩, ⟨75, .base⟩),
      (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map (there PTX.Instructions.CopySign.feature))
    = [false, false, true, false, true, true, true, true] := by decide +kernel

/-- A kernel with one `copysign` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg f32 "%x", reg f64 "%y",
        ins "copysign" [t] (if t == "f64" then [r "%y", r "%y", r "%y"] else [r "%x", r "%x", r "%x"]),
        ret]]
        version with target := { arch } }).toOption.isSome

-- The same versions and targets as the probe asks `ptxas` (`gating` in
-- `scripts/probes/copysign.py`), all of which take both forms.
example : (["f32", "f64"].all fun t =>
      validOn ⟨6, 3⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨75, .base⟩ t &&
      validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 0⟩ ⟨90, .a⟩ t &&
      validOn ⟨8, 6⟩ ⟨100, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .base⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 2⟩ ⟨120, .a⟩ t)
    = true := by decide +kernel

/-! ### What `copysign` computes

The sign bit of `a`, the first source, and every other bit of `b`, the second: the reverse of
C's `copysign(x, y)`, which the device confirms (`scripts/probes/copysign.py`). For a NaN the
same, quiet or signalling, with its payload; nothing is flushed. -/

open PTX.Instructions in
def single (a b : BitVec 32) : Nat := (CopySign.bits a b).toNat

open PTX.Instructions in
def double (a b : BitVec 64) : Nat := (CopySign.bits a b).toNat

-- Numbers, zeros and infinities: the magnitude of `b` with the sign of `a`. `copysign(-1, 2)`
--   is `-2`, `copysign(2, -1)` is `1`: the sign comes from the first source.
example : [single 0xbf800000 0x40000000, single 0x40000000 0xbf800000,
    single 0x80000000 0x00000000, single 0x00000000 0x80000000,
    single 0xff800000 0x7f800000, single 0x7f800000 0xff800000,
    single 0x80000000 0x7f7fffff, single 0x3f800000 0xff7fffff]
  = [0xc0000000, 0x3f800000, 0x80000000, 0x00000000, 0xff800000, 0x7f800000, 0xff7fffff,
     0x7f7fffff] := by decide +kernel

-- Subnormal numbers: kept as they are, with the sign of `a` (there is no `.ftz`).
example : [single 0x80000000 0x00000001, single 0x00000000 0x807fffff,
    double 0x8000000000000000 0x0000000000000001, double 0x3ff0000000000000 0x800fffffffffffff]
  = [0x80000001, 0x007fffff, 0x8000000000000001, 0x000fffffffffffff] := by decide +kernel

-- A NaN `b`: its bits but the sign, quiet or signalling, with its payload; a NaN `a` gives
--   its sign bit like any other operand.
example : [single 0xbf800000 0x7f800001, single 0x3f800000 0xffc12345,
    single 0xffc00000 0x40000000, single 0x7fc00000 0xc0000000,
    single 0xff800001 0x7fc002a5,
    double 0x8000000000000000 0x7ff0000000012345, double 0x7ff8000000000000 0xfff8000000000123,
    double 0xfff0000000000001 0x4008000000000000]
  = [0xff800001, 0x7fc12345, 0xc0000000, 0x40000000, 0xffc002a5, 0xfff0000000012345,
     0x7ff8000000000123, 0xc008000000000000] := by decide +kernel

open PTX.Instructions in
-- The laws, on examples: `copysign x, x` is `x`, also for a negative signalling NaN; the other
--   bits of `a` and the sign of `b` do not matter.
example : (CopySign.bits (0xff800001 : BitVec 32) 0xff800001,
    CopySign.bits (0x80000000 : BitVec 32) 0x40400000 == CopySign.bits 0xffffffff 0xc0400000,
    CopySign.bits (0x7fffffffffffffff : BitVec 64) 0x8000000000000001 ==
      CopySign.bits 0 0x0000000000000001)
    = (0xff800001, true, true) := by decide +kernel

open PTX.Instructions in
-- What the result stands for: `-2` with the sign of `+0` is `2`; a NaN stays a NaN.
example : (FloatFormat.binary32.decode (CopySign.bits (0x00000000 : BitVec 32) 0xc0000000),
    FloatFormat.binary32.decode (CopySign.bits (0x80000000 : BitVec 32) 0x7f800001))
    = (.finite 2, .nan) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0xbf800000             // -1
1  mov.b32 %b, 0x7f800001             // a signalling NaN
2  copysign.f32 %c, %a, %b            // the NaN with the sign of -1: 0xff800001
3  copysign.f32 %a, %b, %a            // the destination is `b`: 1, 0x3f800000
4  mov.b64 %d, 0xfff0000000000123     // a negative signalling NaN with a payload
5  mov.b64 %e, 1                      // the smallest subnormal number
6  copysign.f64 %e, %d, %e            // the destination is `b`: 0x8000000000000001
7  copysign.f64 %h, %e, %d            // into a `.b64` register: 0xfff0000000000123
8  copysign.f32 %g, 0f80000000, 2.5   // constants, into a `.b32` register: -2.5
```
-/

def regs : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%c", reg f64 "%d", reg f64 "%e", reg b64 "%h",
   reg b32 "%g"]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0xbf800000], ins "mov" ["b32"] [r "%b", n 0x7f800001],
   ins "copysign" ["f32"] [r "%c", r "%a", r "%b"],
   ins "copysign" ["f32"] [r "%a", r "%b", r "%a"],
   ins "mov" ["b64"] [r "%d", n 0xfff0000000000123], ins "mov" ["b64"] [r "%e", n 1],
   ins "copysign" ["f64"] [r "%e", r "%d", r "%e"],
   ins "copysign" ["f64"] [r "%h", r "%e", r "%d"],
   ins "copysign" ["f32"] [r "%g", .const (.f32Bits 0x80000000), dec (5/2)]]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 6 (`%a` to `%g`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 7).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[f32, f32, f32, f64, f64, b64, b32].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0x3f800000, some 0x7f800001, some 0xff800001,
    some 0xfff0000000000123, some 0x8000000000000001, some 0xfff0000000000123,
    some 0xc0200000] := by
  decide +kernel

end PTX.Tests.Instructions.CopySign
