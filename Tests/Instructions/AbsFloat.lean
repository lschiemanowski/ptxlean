module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `abs` (9.7.3.9)

What the decoder of `PTXLean/Instructions/AbsFloat.lean` says, with one example for each
probe on floating-point `abs` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `abs` is floating-point
`abs`, and that half-precision `abs` stays not defined; what the forms compute, at the edges
of the formats, with `.ftz`, and for NaNs; that the value of the result is the absolute value
of the operand's; when the forms are there; and a kernel, stepped, in which the oracle
chooses the NaN of `abs.f32`, `abs.f64` of a positive quiet NaN passes it through, and
`abs.f64` of a negative NaN stops (D21).

What the device gives is in `Tests/Instructions/AbsFloatVectors.lean`, which
`scripts/probes/abs-float-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.AbsFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### What `ptxas` says, and the decoder

`abs{.ftz}.f32` and `abs.f64`, and no other modifier. -/

-- absf-f32
example : verdict (ins "abs" ["f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- absf-ftz-f32: the example of the section, `abs.ftz.f32 x,f0;`
example : verdict (ins "abs" ["ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- absf-f64
example : verdict (ins "abs" ["f64"] [r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- absf-ftz-f64
example : verdict (ins "abs" ["ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- absf-ftz-twice
example : verdict (ins "abs" ["ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-type-first: STRICTER: the syntax of 9.7.3.9 has `.ftz` before the type
example : verdict (ins "abs" ["f32", "ftz"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-type-twice
example : verdict (ins "abs" ["f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-two-types
example : verdict (ins "abs" ["f32", "f64"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-sat: `ptxas`: "Illegal modifier", "Illegal rounding modifier", "Unexpected instruction types"
example : verdict (ins "abs" ["sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-relu
example : verdict (ins "abs" ["relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-rounded
example : verdict (ins "abs" ["rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-rounded-f64
example : verdict (ins "abs" ["rn", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- absf-approx
example : verdict (ins "abs" ["approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-cc
example : verdict (ins "abs" ["cc", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-nan-modifier
example : verdict (ins "abs" ["NaN", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-satfinite
example : verdict (ins "abs" ["satfinite", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-vector-modifier
example : verdict (ins "abs" ["v2", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-not-a-type
example : verdict (ins "abs" ["sync", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-pred-modifier: STRICTER: the syntax of 9.7.3.9 has no modifier but `.ftz` and the type
example : verdict (ins "abs" ["pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-pred-after: STRICTER
example : verdict (ins "abs" ["f32", "pred"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-f32x2
example : verdict (ins "abs" ["f32x2"] [r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- absf-f16-f32: a half-precision type beside `.f32`: this file's, and not PTX
example : verdict (ins "abs" ["f16", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-ftz-f16: half precision (9.7.4.6, `Instructions/AbsHalf.lean`)
example : verdict (ins "abs" ["ftz", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- absf-bits-registers
example : verdict (ins "abs" ["f32"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absf-bits-source
example : verdict (ins "abs" ["ftz", "f32"] [r "%f", r "%br"])
    = .accepted := by decide +kernel
-- absf-bits-destination
example : verdict (ins "abs" ["f32"] [r "%br", r "%f"])
    = .accepted := by decide +kernel
-- absf-f64-bits
example : verdict (ins "abs" ["f64"] [r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- absf-integer-destination
example : verdict (ins "abs" ["f32"] [r "%r", r "%f"])
    = .invalid := by decide +kernel
-- absf-integer-source
example : verdict (ins "abs" ["f32"] [r "%f", r "%r"])
    = .invalid := by decide +kernel
-- absf-signed-source
example : verdict (ins "abs" ["f32"] [r "%f", r "%s"])
    = .invalid := by decide +kernel
-- absf-double-source
example : verdict (ins "abs" ["f32"] [r "%f", r "%fd"])
    = .invalid := by decide +kernel
-- absf-double-destination
example : verdict (ins "abs" ["f32"] [r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- absf-f64-single-source
example : verdict (ins "abs" ["f64"] [r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- absf-f64-integer-source
example : verdict (ins "abs" ["f64"] [r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- absf-half-register
example : verdict (ins "abs" ["f32"] [r "%f", r "%hx"])
    = .invalid := by decide +kernel
-- absf-constant
example : verdict (ins "abs" ["f32"] [r "%f", .atom (.imm (.f32Bits 0xBF800000))])
    = .accepted := by decide +kernel
-- absf-decimal-constant
example : verdict (ins "abs" ["f32"] [r "%f", .const (.un .neg (.float 2.5))])
    = .accepted := by decide +kernel
-- absf-double-constant
example : verdict (ins "abs" ["ftz", "f32"] [r "%f", .atom (.imm (.f64Bits 0xBFF0000000000000))])
    = .accepted := by decide +kernel
-- absf-integer-constant
example : verdict (ins "abs" ["f32"] [r "%f", n 2])
    = .invalid := by decide +kernel
-- absf-constant-f64
example : verdict (ins "abs" ["f64"] [r "%fd", .atom (.imm (.f64Bits 0xBFF0000000000000))])
    = .accepted := by decide +kernel
-- absf-decimal-constant-f64
example : verdict (ins "abs" ["f64"] [r "%fd", .const (.un .neg (.float 2.5))])
    = .accepted := by decide +kernel
-- absf-single-constant-f64: STRICTER: a single-precision constant keeps its 32 bits (4.5.2); the device reads them extended with zeros (`scripts/probes/abs-float.py`)
example : verdict (ins "abs" ["f64"] [r "%fd", .atom (.imm (.f32Bits 0xBF800000))])
    = .invalid := by decide +kernel
-- absf-integer-constant-f64
example : verdict (ins "abs" ["f64"] [r "%fd", neg 2])
    = .invalid := by decide +kernel
-- absf-component-source
example : verdict (ins "abs" ["f32"] [r "%f", sel "%vf" 2])
    = .accepted := by decide +kernel
-- absf-component-destination
example : verdict (ins "abs" ["f32"] [sel "%vf" 1, r "%f"])
    = .accepted := by decide +kernel
-- absf-bits-component
example : verdict (ins "abs" ["ftz", "f32"] [sel "%vb" 1, sel "%vb" 0])
    = .accepted := by decide +kernel
-- absf-f64-component-destination
example : verdict (ins "abs" ["f64"] [sel "%vd" 1, r "%fd"])
    = .accepted := by decide +kernel
-- absf-f64-component-source
example : verdict (ins "abs" ["f64"] [r "%fd", sel "%vd" 0])
    = .accepted := by decide +kernel
-- absf-vector-register: `ptxas`: "Vector operand is not allowed"
example : verdict (ins "abs" ["f32"] [r "%vf", r "%vf"])
    = .invalid := by decide +kernel
-- absf-vector-source
example : verdict (ins "abs" ["f32"] [r "%f", r "%vf"])
    = .invalid := by decide +kernel
-- absf-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'abs'"
example : verdict (ins "abs" ["f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- absf-constant-destination
example : verdict (ins "abs" ["f32"] [.atom (.imm (.f32Bits 0x00000000)), r "%f"])
    = .invalid := by decide +kernel
-- absf-special-register: special registers are "accessed through mov or cvt instructions" (chapter 10)
example : verdict (ins "abs" ["f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- absf-one-operand
example : verdict (ins "abs" ["f32"] [r "%f"])
    = .invalid := by decide +kernel
-- absf-three-operands
example : verdict (ins "abs" ["f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- absf-address-operand
example : verdict (ins "abs" ["f32"] [r "%f", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- absf-vector-operand
example : verdict (ins "abs" ["f32"] [r "%f", .braces [.ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- absf-variable
example : verdict (ins "abs" ["f64"] [r "%fd", r "g"])
    = .invalid := by decide +kernel
-- absf-variable-offset
example : verdict (ins "abs" ["f64"] [r "%fd", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- absf-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "abs" ["f32"] [r "%f", r "inc"])
    = .invalid := by decide +kernel
-- absf-kernel: STRICTER
example : verdict (ins "abs" ["f64"] [r "%fd", r "k"])
    = .invalid := by decide +kernel
-- absf-pred-not
example : verdict (ins "abs" ["f32"] [r "%f", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- absf-guard
example : verdict (ins "abs" ["f32"] [r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- absf-guard-negated
example : verdict (ins "abs" ["f64"] [r "%fd", r "%bd"] (gd "%p" true))
    = .accepted := by decide +kernel
-- absf-guard-component-source
example : verdict (ins "abs" ["ftz", "f32"] [r "%f", sel "%vf" 3] (gd "%p"))
    = .accepted := by decide +kernel
-- absf-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/abs-float.py`).
example : verdict (ins "abs" ["f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- absf-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "abs" ["ftz", "f32"] [sel "%vf" 0, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- absf-guard-f64-component: DEVICE: D1
example : verdict (ins "abs" ["f64"] [sel "%vd" 1, r "%fd"] (gd "%p" true))
    = .undefined := by decide +kernel
-- absf-guard-not-ptx: the modifiers and the operands are checked before the guard
example : verdict (ins "abs" ["ftz", "f64"] [sel "%vd" 1, r "%fd"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### Which `abs` is floating-point `abs`

An `abs` that names `.f32`, `.f64` or `.f32x2` and no integer type. One that names an integer type is
integer `abs` (9.7.1.11); one that names only half-precision types is half-precision `abs`
(9.7.4.6), which no file defines yet. -/

open PTX.Instructions in
example : ([["f32"], ["ftz", "f32"], ["f64"], ["ftz", "f64"], ["f32", "ftz"], ["f16", "f32"],
      ["pred", "f32"], ["sat", "f64"], ["s32", "f32"], ["f32", "s32"], ["s32"], [], ["f16"],
      ["ftz", "f16"], ["f16x2"], ["bf16"], ["bf16x2"], ["ftz", "bf16x2"], ["f32x2"]].map fun mods =>
        AbsFloat.claims { opcode := "abs", mods })
    = [true, true, true, true, true, true, true, true, false, false, false, false, false,
       false, false, false, false, false, true] := by decide +kernel
open PTX.Instructions in
example : (AbsFloat.claims { opcode := "neg", mods := ["f32"] },
    AbsFloat.claims { opcode := "sqrt", mods := ["rn", "f64"] }) = (false, false) := by
  decide +kernel

-- Half-precision `abs`, with `.ftz` or without, is defined by its own file (9.7.4.6,
-- `Instructions/AbsHalf.lean`).
example : ([(["f16"], "%fh"), (["ftz", "f16"], "%fh"), (["f16x2"], "%hx"),
      (["ftz", "f16x2"], "%hx"), (["bf16"], "%bh"), (["bf16x2"], "%br")].map fun (mods, x) =>
        verdict (ins "abs" mods [r x, r x]))
    = List.replicate 6 .accepted := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "abs" ["f32"] [sel "%vf" i, r "%f"] (gd "%p")),
       verdict (ins "abs" ["ftz", "f32"] [sel "%vf" i, r "%f"])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
example : ([0, 1].map fun (i : Fin 4) =>
      (verdict (ins "abs" ["f64"] [sel "%vd" i, r "%fd"] (gd "%p" true)),
       verdict (ins "abs" ["f64"] [sel "%vd" i, r "%fd"])))
    = List.replicate 2 (.undefined, .accepted) := by decide +kernel

/-! ### What the forms compute

The operand and the result as encodings; `none` where the section leaves the NaN to the
oracle (`.f32`). -/

open PTX.Instructions in
/-- The result of `abs{.ftz}.f32` for an encoding. -/
def single (ftz : Bool) (a : Nat) : Option Nat :=
  (AbsFloat.value ⟨ftz, .f32, .bucket, .bucket⟩ (BitVec.ofNat 32 a)).map BitVec.toNat

open PTX.Instructions in
/-- The result the section gives for `abs.f64` of an encoding. -/
def double (a : Nat) : Option Nat :=
  (AbsFloat.value ⟨false, .f64, .bucket, .bucket⟩ (BitVec.ofNat 64 a)).map BitVec.toNat

-- The sign is cleared: both zeros, one, minus three, the largest number of either sign, both
--   infinities, the smallest normal number of either sign.
example : [0x00000000, 0x80000000, 0x3f800000, 0xc0400000, 0x7f7fffff, 0xff7fffff, 0x7f800000,
    0xff800000, 0x00800000, 0x80800000].map (single false)
  = [some 0, some 0, some 0x3f800000, some 0x40400000, some 0x7f7fffff, some 0x7f7fffff,
     some 0x7f800000, some 0x7f800000, some 0x00800000, some 0x00800000] := by decide +kernel
-- Without `.ftz` a subnormal number keeps its magnitude: the smallest and the largest, of
--   either sign.
example : [0x00000001, 0x80000001, 0x007fffff, 0x807fffff].map (single false)
  = [some 1, some 1, some 0x007fffff, some 0x007fffff] := by decide +kernel
-- With `.ftz` a subnormal operand is the zero of its sign, whose absolute value is `+0`; the
--   smallest normal number is not flushed.
example : [0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000, 0x80000000,
    0xbf800000].map (single true)
  = [some 0, some 0, some 0, some 0, some 0x00800000, some 0x00800000, some 0,
     some 0x3f800000] := by decide +kernel
-- A NaN of `.f32`, quiet or signalling, of either sign: the oracle's choice.
example : [0x7fc00000, 0xffc00000, 0x7f800001, 0xff812345, 0x7fffffff].map (single false)
  = [none, none, none, none, none] := by decide +kernel
example : [0x7fc00000, 0xff800001].map (single true) = [none, none] := by decide +kernel
-- Double precision: the same at its edges.
example : [0x0000000000000000, 0x8000000000000000, 0xbff0000000000000, 0xffefffffffffffff,
    0xfff0000000000000, 0x8000000000000001, 0x800fffffffffffff, 0x8010000000000000].map double
  = [some 0, some 0, some 0x3ff0000000000000, some 0x7fefffffffffffff, some 0x7ff0000000000000,
     some 1, some 0x000fffffffffffff, some 0x0010000000000000] := by decide +kernel
-- "For abs.f64, NaN input is passed through unchanged": the result the section fixes is the
--   operand, sign and payload, quiet or signalling. The model gives a negative or a
--   signalling one no meaning (below), and writes a positive quiet one as it is.
example : [0x7ff8000000000000, 0xfff8000000000123, 0x7ff0000000000001,
    0xfff0000000012345].map double
  = [some 0x7ff8000000000000, some 0xfff8000000000123, some 0x7ff0000000000001,
     some 0xfff0000000012345] := by decide +kernel

open PTX.Instructions in
-- `abs.f64` of a NaN is refused where it is negative (quiet or signalling) or signalling
--   (positive too), and not where it is positive and quiet, with any payload; of a number or
--   an infinity it is not; `abs.f32` never is.
example : ([0xfff8000000000000, 0xfff8000000000123, 0x7ff0000000000001, 0xfff0000000012345,
      0x7ff4000000000000, 0x7ff7ffffffffffff, 0xffffffffffffffff,
      0x7ff8000000000000, 0x7ff8000000012345, 0x7fffffffffffffff, 0x7ffc000000000001,
      0x7ff0000000000000, 0xfff0000000000000, 0xbff0000000000000].map fun a =>
        AbsFloat.refused ⟨false, .f64, .bucket, .bucket⟩ (BitVec.ofNat 64 a),
    [0x7fc00000, 0xff800001].map fun a =>
        AbsFloat.refused ⟨false, .f32, .bucket, .bucket⟩ (BitVec.ofNat 32 a))
  = ([true, true, true, true, true, true, true, false, false, false, false, false, false, false],
     [false, false]) := by decide +kernel

/-! ### The value of the result

The encoding of the result stands for the absolute value of what the operand stands for,
flushed under `.ftz` (`AbsFloat.decode_value`, for every operand that is not a NaN); here on
a few, by evaluation. -/

open PTX.Instructions in
example : ([0xc0490fdb, 0x80000003, 0xff800000, 0x80000000].all fun a =>
      let fmt := FloatFormat.binary32
      (single false a).map fmt.decodeNat == some (fmt.decodeNat a).abs &&
      (single true a).map fmt.decodeNat == some (flush fmt (fmt.decodeNat a)).abs)
    = true := by decide +kernel
open PTX.Instructions in
example : ([0xc00921fb54442d18, 0x8000000000000003, 0xfff0000000000000].all fun a =>
      (double a).map FloatFormat.binary64.decodeNat == some (FloatFormat.binary64.decodeNat a).abs)
    = true := by decide +kernel

open PTX.Instructions in
-- The law for single precision, for any operand that is not a NaN.
example (ftz : Bool) (x b : BitVec 32)
    (hx : (FloatFormat.binary32.decode x).isNaN = false)
    (hb : AbsFloat.value ⟨ftz, .f32, .bucket, .bucket⟩ x = some b) :
    FloatFormat.binary32.decode b =
      (if ftz then flush .binary32 (FloatFormat.binary32.decode x)
       else FloatFormat.binary32.decode x).abs :=
  AbsFloat.decode_f32 ⟨ftz, .f32, .bucket, .bucket⟩ rfl hx hb

/-! ### Availability

"Introduced in PTX ISA version 1.0"; "`abs.f32` supported on all target architectures.
`abs.f64` requires `sm_13` or higher": a form names its type and nothing else, and `.f64`
needs `sm_13` (`Instructions/Features.lean`, `typeAvailability`). Here with `.b64` registers,
so that only the instruction names `.f64`. -/

open PTX.Instructions in
example : (AbsFloat.features ⟨true, f32, .bucket, .bucket⟩,
    AbsFloat.features ⟨false, f64, .bucket, .bucket⟩) = ([⟨".f32"⟩], [⟨".f64"⟩]) := by
  decide +kernel

/-- A kernel with one `abs` with these modifiers on two registers of type `t` is valid for
the version and the target. -/
def validOn (version : Version) (sm : Nat) (mods : List String) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", ins "abs" mods [r "%x", r "%x"], ret]] version
      with target := { arch := ⟨sm, .base⟩ } }).toOption.isSome

example : (validOn ⟨7, 0⟩ 12 ["f64"] b64, validOn ⟨7, 0⟩ 13 ["f64"] b64,
    validOn ⟨7, 0⟩ 12 ["ftz", "f32"] b32, validOn ⟨9, 2⟩ 120 ["f64"] f64,
    validOn ⟨9, 5⟩ 121 ["ftz", "f32"] f32)
    = (false, true, true, true, true) := by decide +kernel

/-! ### A kernel, stepped

```
0  mov.b32 %a, 0xbfc00000          // -1.5
1  abs.f32 %d, %a                  // 1.5, asks nothing
2  mov.b32 %a, 0xff800001          // a signalling NaN
3  abs.ftz.f32 %e, %a              // asks the oracle
4  mov.b64 %x, 0xc008000000000000  // -3
5  abs.f64 %y, %x                  // 3
6  mov.b64 %x, 0x7ff8000000012345  // a positive quiet NaN
7  abs.f64 %y, %x                  // the same NaN, passed through
8  mov.b64 %x, 0xfff8000000012345  // a negative quiet NaN
9  abs.f64 %y, %x                  // stops: no meaning in the model (D21)
```
-/

def kernelAbs : List Stmt :=
  [reg f32 "%a", reg f32 "%d", reg f32 "%e", reg f64 "%x", reg f64 "%y",
   ins "mov" ["b32"] [r "%a", n 0xbfc00000], ins "abs" ["f32"] [r "%d", r "%a"],
   ins "mov" ["b32"] [r "%a", n 0xff800001], ins "abs" ["ftz", "f32"] [r "%e", r "%a"],
   ins "mov" ["b64"] [r "%x", n 0xc008000000000000], ins "abs" ["f64"] [r "%y", r "%x"],
   ins "mov" ["b64"] [r "%x", n 0x7ff8000000012345], ins "abs" ["f64"] [r "%y", r "%x"],
   ins "mov" ["b64"] [r "%x", n 0xfff8000000012345], ins "abs" ["f64"] [r "%y", r "%x"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After `k` steps with these answers of the oracle: the registers `%d`, `%e` and `%y`,
and the answers that are left; or why a step stopped. -/
def run (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelAbs])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match steps m k { machine := M, oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨1, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨2, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨4, ⟨f64, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, none, s.oracle)

-- `abs.f32` of a number asks nothing: the answer stays.
example : (run [7] 2).map (Sum.map id fun (d, _, _, o) => (d, o)) =
    some (.inr (some 0x3fc00000, [7])) := by decide +kernel
-- Of a NaN it asks: without an answer there is no step; a NaN as the answer is written.
example : run [] 4 = some (.inl .noAnswer) := by decide +kernel
example : (run [0x7fffffff] 4).map (Sum.map id fun (_, e, _, o) => (e, o)) =
    some (.inr (some 0x7fffffff, [])) := by decide +kernel
-- `abs.f64` of `-3` is `3`; of a positive quiet NaN that NaN, asking nothing; of a negative
--   NaN the program stops as unsupported.
example : (run [0x7fffffff] 6).map (Sum.map id fun (_, _, y, _) => y) =
    some (.inr (some 0x4008000000000000)) := by decide +kernel
example : (run [0x7fffffff, 5] 8).map (Sum.map id fun (_, _, y, o) => (y, o)) =
    some (.inr (some 0x7ff8000000012345, [5])) := by decide +kernel
example : run [0x7fffffff] 10 =
    some (.inl (.failed (.unsupported PTX.Instructions.AbsFloat.nanReason))) := by decide +kernel

end PTX.Tests.Instructions.AbsFloat
