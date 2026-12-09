module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `testp`

What the decoder of `PTXLean/Instructions/Testp.lean` says, with one example for each probe
on `testp` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and what the six tests say of the
edges of `.f32` and `.f64`. What the device gives is checked against the model in
`Tests/Instructions/TestpVectors.lean`.
-/

namespace PTX.Tests.Instructions.Testp

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions PTX.Instructions.Testp

/-! ### The decoder -/

-- testp-finite-f32: the forms of the section, and its examples `testp.notanumber.f32 isnan, f0;` and `testp.infinite.f64 p, X;`
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%f"])
    = .accepted := by decide +kernel
-- testp-finite-f64
example : verdict (ins "testp" ["finite", "f64"] [r "%p", r "%fd"])
    = .accepted := by decide +kernel
-- testp-infinite-f32
example : verdict (ins "testp" ["infinite", "f32"] [r "%p", r "%f"])
    = .accepted := by decide +kernel
-- testp-infinite-f64
example : verdict (ins "testp" ["infinite", "f64"] [r "%p", r "%fd"])
    = .accepted := by decide +kernel
-- testp-number-f32
example : verdict (ins "testp" ["number", "f32"] [r "%p", r "%f"])
    = .accepted := by decide +kernel
-- testp-number-f64
example : verdict (ins "testp" ["number", "f64"] [r "%p", r "%fd"])
    = .accepted := by decide +kernel
-- testp-notanumber-f32
example : verdict (ins "testp" ["notanumber", "f32"] [r "%p", r "%f"])
    = .accepted := by decide +kernel
-- testp-notanumber-f64
example : verdict (ins "testp" ["notanumber", "f64"] [r "%p", r "%fd"])
    = .accepted := by decide +kernel
-- testp-normal-f32
example : verdict (ins "testp" ["normal", "f32"] [r "%p", r "%f"])
    = .accepted := by decide +kernel
-- testp-normal-f64
example : verdict (ins "testp" ["normal", "f64"] [r "%p", r "%fd"])
    = .accepted := by decide +kernel
-- testp-subnormal-f32
example : verdict (ins "testp" ["subnormal", "f32"] [r "%p", r "%f"])
    = .accepted := by decide +kernel
-- testp-subnormal-f64
example : verdict (ins "testp" ["subnormal", "f64"] [r "%p", r "%fd"])
    = .accepted := by decide +kernel
-- testp-bits-register: sources: registers of the type or of the bit-size type of its size, components, constants
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%br"])
    = .accepted := by decide +kernel
-- testp-f64-bits-register
example : verdict (ins "testp" ["normal", "f64"] [r "%p", r "%bd"])
    = .accepted := by decide +kernel
-- testp-component
example : verdict (ins "testp" ["subnormal", "f32"] [r "%p", sel "%vf" 3])
    = .accepted := by decide +kernel
-- testp-bits-component
example : verdict (ins "testp" ["number", "f32"] [r "%p", sel "%vb" 1])
    = .accepted := by decide +kernel
-- testp-f64-component
example : verdict (ins "testp" ["infinite", "f64"] [r "%p", sel "%vd" 0])
    = .accepted := by decide +kernel
-- testp-u32-component
example : verdict (ins "testp" ["finite", "f32"] [r "%p", sel "%v" 0])
    = .invalid := by decide +kernel
-- testp-constant
example : verdict (ins "testp" ["infinite", "f32"] [r "%p", .atom (.imm (.f32Bits 0x7f800000))])
    = .accepted := by decide +kernel
-- testp-double-constant
example : verdict (ins "testp" ["notanumber", "f32"] [r "%p", .atom (.imm (.f64Bits 0x7ff4000000000000))])
    = .accepted := by decide +kernel
-- testp-decimal-constant
example : verdict (ins "testp" ["normal", "f32"] [r "%p", dec (3/2)])
    = .accepted := by decide +kernel
-- testp-decimal-beyond-single
example : verdict (ins "testp" ["infinite", "f32"] [r "%p", dec (10 ^ 40)])
    = .accepted := by decide +kernel
-- testp-negative-decimal
example : verdict (ins "testp" ["finite", "f32"] [r "%p", .const (.un .neg (.float (3/2)))])
    = .accepted := by decide +kernel
-- testp-f64-constant
example : verdict (ins "testp" ["subnormal", "f64"] [r "%p", .atom (.imm (.f64Bits 0x0000000000000001))])
    = .accepted := by decide +kernel
-- testp-f64-decimal-constant
example : verdict (ins "testp" ["finite", "f64"] [r "%p", dec (3/2)])
    = .accepted := by decide +kernel
-- testp-parenthesized-constant: a single-precision constant in parentheses: the same constant
example : verdict (ins "testp" ["number", "f32"] [r "%p", .const (.f32Bits 0x3f800000)])
    = .accepted := by decide +kernel
-- testp-constant-expression: constant expressions: double-precision arithmetic (4.5.2), the result then rounded to a single for `.f32`
example : verdict (ins "testp" ["number", "f32"] [r "%p", .const (.bin .add (.float 1) (.float 1))])
    = .accepted := by decide +kernel
-- testp-constant-expression-beyond-single
example : verdict (ins "testp" ["infinite", "f32"] [r "%p", .const (.bin .mul (.float (10 ^ 30)) (.float (10 ^ 30)))])
    = .accepted := by decide +kernel
-- testp-f64-constant-expression
example : verdict (ins "testp" ["normal", "f64"] [r "%p", .const (.bin .mul (.float (10 ^ 30)) (.float (10 ^ 30)))])
    = .accepted := by decide +kernel
-- testp-f64-single-constant: STRICTER: a single-precision constant where `.f64` is expected; such a constant keeps "its exact 32-bit single-precision value" (4.5.2), and the device's results agree with its 32 bits extended with zeros, a subnormal double or zero (`scripts/probes/testp.py`); they do not establish the encoding
example : verdict (ins "testp" ["infinite", "f64"] [r "%p", .atom (.imm (.f32Bits 0x7f800000))])
    = .invalid := by decide +kernel
-- testp-integer-constant
example : verdict (ins "testp" ["finite", "f32"] [r "%p", n 1])
    = .invalid := by decide +kernel
-- testp-f64-integer-constant
example : verdict (ins "testp" ["finite", "f64"] [r "%p", n 1])
    = .invalid := by decide +kernel
-- testp-warp-size
example : verdict (ins "testp" ["finite", "f32"] [r "%p", .const .warpSize])
    = .invalid := by decide +kernel
-- testp-u32-register
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%r"])
    = .invalid := by decide +kernel
-- testp-s32-register
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%s"])
    = .invalid := by decide +kernel
-- testp-double-register
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%fd"])
    = .invalid := by decide +kernel
-- testp-f64-single-register
example : verdict (ins "testp" ["finite", "f64"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-f64-u64-register
example : verdict (ins "testp" ["finite", "f64"] [r "%p", r "%d"])
    = .invalid := by decide +kernel
-- testp-f64-b32-register
example : verdict (ins "testp" ["finite", "f64"] [r "%p", r "%br"])
    = .invalid := by decide +kernel
-- testp-half-register
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%fh"])
    = .invalid := by decide +kernel
-- testp-b128-register
example : verdict (ins "testp" ["finite", "f64"] [r "%p", r "%q"])
    = .invalid := by decide +kernel
-- testp-predicate-source
example : verdict (ins "testp" ["notanumber", "f32"] [r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- testp-not-predicate-source
example : verdict (ins "testp" ["notanumber", "f32"] [r "%p", .atom (.not "%p2")])
    = .invalid := by decide +kernel
-- testp-special-register
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%laneid"])
    = .invalid := by decide +kernel
-- testp-special-register-component
example : verdict (ins "testp" ["finite", "f32"] [r "%p", sel "%tid" 0])
    = .invalid := by decide +kernel
-- testp-variable
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "g"])
    = .invalid := by decide +kernel
-- testp-variable-offset
example : verdict (ins "testp" ["finite", "f32"] [r "%p", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- testp-function: STRICTER: the name of a device function is an operand of `call` and `mov` (6.4.4)
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "inc"])
    = .invalid := by decide +kernel
-- testp-kernel: STRICTER: the name of the kernel, the same
example : verdict (ins "testp" ["finite", "f64"] [r "%p", r "k"])
    = .invalid := by decide +kernel
-- testp-vector-source
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%vf"])
    = .invalid := by decide +kernel
-- testp-vector-list
example : verdict (ins "testp" ["finite", "f32"] [r "%p", .braces [.ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- testp-address
example : verdict (ins "testp" ["finite", "f32"] [r "%p", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- testp-bucket: destinations: a predicate register only:
example : verdict (ins "testp" ["finite", "f32"] [.atom .bucket, r "%f"])
    = .invalid := by decide +kernel
-- testp-float-destination
example : verdict (ins "testp" ["finite", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- testp-u32-destination
example : verdict (ins "testp" ["finite", "f32"] [r "%r", r "%f"])
    = .invalid := by decide +kernel
-- testp-b32-destination
example : verdict (ins "testp" ["finite", "f32"] [r "%br", r "%f"])
    = .invalid := by decide +kernel
-- testp-component-destination
example : verdict (ins "testp" ["finite", "f32"] [sel "%vb" 0, r "%f"])
    = .invalid := by decide +kernel
-- testp-pair-destination
example : verdict (ins "testp" ["finite", "f32"] [.alt (.ident "%p") (.ident "%p2"), r "%f"])
    = .invalid := by decide +kernel
-- testp-not-destination
example : verdict (ins "testp" ["finite", "f32"] [.atom (.not "%p"), r "%f"])
    = .invalid := by decide +kernel
-- testp-constant-destination
example : verdict (ins "testp" ["finite", "f32"] [n 1, r "%f"])
    = .invalid := by decide +kernel
-- testp-one-operand
example : verdict (ins "testp" ["finite", "f32"] [r "%p"])
    = .invalid := by decide +kernel
-- testp-three-operands
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- testp-guard: guards, also one that is the destination. DEVICE: D22. `ptxas` drops the guard of `testp`, and the device writes the result also where the guard does not hold (`scripts/probes/testp.py`)
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%f"] (gd "%p2"))
    = .undefined := by decide +kernel
-- testp-guard-negated: DEVICE: D22
example : verdict (ins "testp" ["subnormal", "f64"] [r "%p", r "%fd"] (gd "%p2" true))
    = .undefined := by decide +kernel
-- testp-guard-destination: DEVICE: D22
example : verdict (ins "testp" ["notanumber", "f32"] [r "%p", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- testp-guard-negated-destination: DEVICE: D22
example : verdict (ins "testp" ["normal", "f64"] [r "%p", r "%fd"] (gd "%p" true))
    = .undefined := by decide +kernel
-- testp-guard-component-source: DEVICE: D22
example : verdict (ins "testp" ["normal", "f32"] [r "%p", sel "%vf" 1] (gd "%p2"))
    = .undefined := by decide +kernel
-- testp-guard-not-ptx: the operands and the modifiers are checked before the guard
example : verdict (ins "testp" ["finite", "f32"] [r "%p", r "%r"] (gd "%p2"))
    = .invalid := by decide +kernel
-- testp-guard-bucket
example : verdict (ins "testp" ["finite", "f32"] [.atom .bucket, r "%f"] (gd "%p2"))
    = .invalid := by decide +kernel
-- testp-guard-type-first: STRICTER: the type before the test is refused under a guard too
example : verdict (ins "testp" ["f32", "finite"] [r "%p", r "%f"] (gd "%p2"))
    = .invalid := by decide +kernel
-- testp-no-test: modifiers: STRICTER: no test; the syntax has `testp.op.type` (`scripts/probes/testp.py` records what the device gives)
example : verdict (ins "testp" ["f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-f64-no-test: STRICTER
example : verdict (ins "testp" ["f64"] [r "%p", r "%fd"])
    = .invalid := by decide +kernel
-- testp-type-first: STRICTER: the type before the test; the syntax has `.op` first
example : verdict (ins "testp" ["f32", "finite"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-f64-type-first: STRICTER
example : verdict (ins "testp" ["f64", "subnormal"] [r "%p", r "%fd"])
    = .invalid := by decide +kernel
-- testp-two-tests
example : verdict (ins "testp" ["number", "normal", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-test-twice
example : verdict (ins "testp" ["finite", "finite", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-no-type
example : verdict (ins "testp" ["finite"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-two-types
example : verdict (ins "testp" ["finite", "f32", "f64"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-type-twice
example : verdict (ins "testp" ["finite", "f32", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-f16
example : verdict (ins "testp" ["finite", "f16"] [r "%p", r "%fh"])
    = .invalid := by decide +kernel
-- testp-bf16
example : verdict (ins "testp" ["finite", "bf16"] [r "%p", r "%bh"])
    = .invalid := by decide +kernel
-- testp-f16x2
example : verdict (ins "testp" ["finite", "f16x2"] [r "%p", r "%hx"])
    = .invalid := by decide +kernel
-- testp-b32
example : verdict (ins "testp" ["finite", "b32"] [r "%p", r "%br"])
    = .invalid := by decide +kernel
-- testp-u32
example : verdict (ins "testp" ["finite", "u32"] [r "%p", r "%r"])
    = .invalid := by decide +kernel
-- testp-pred-type
example : verdict (ins "testp" ["finite", "pred"] [r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- testp-pred-modifier
example : verdict (ins "testp" ["finite", "pred", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-ftz
example : verdict (ins "testp" ["finite", "ftz", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-rounding
example : verdict (ins "testp" ["finite", "rn", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-sat
example : verdict (ins "testp" ["finite", "sat", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-vector-modifier
example : verdict (ins "testp" ["finite", "v2", "f32"] [r "%p", r "%vf"])
    = .invalid := by decide +kernel
-- testp-nan
example : verdict (ins "testp" ["nan", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-zero
example : verdict (ins "testp" ["zero", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel
-- testp-upper-case
example : verdict (ins "testp" ["Finite", "f32"] [r "%p", r "%f"])
    = .invalid := by decide +kernel


/-! ### What the tests say

`six t c` is the six tests of the encoding `c` of type `t`, in the order of the section:
`.finite`, `.infinite`, `.number`, `.notanumber`, `.normal`, `.subnormal`. -/

def six (t : DataType) (c : Nat) : List Bool :=
  [Op.finite, .infinite, .number, .notanumber, .normal, .subnormal].map
    fun op => test op t (BitVec.ofNat _ c)

-- Zeros of either sign are normal ("As a special case, positive and negative zero are
-- considered normal numbers"), and finite numbers.
example : six .f32 0x00000000 = [true, false, true, false, true, false] := by decide +kernel
example : six .f32 0x80000000 = [true, false, true, false, true, false] := by decide +kernel
example : six .f64 0x0000000000000000 = [true, false, true, false, true, false] := by decide +kernel
example : six .f64 0x8000000000000000 = [true, false, true, false, true, false] := by decide +kernel
-- The smallest and the largest subnormal number, of either sign.
example : six .f32 0x00000001 = [true, false, true, false, false, true] := by decide +kernel
example : six .f32 0x007fffff = [true, false, true, false, false, true] := by decide +kernel
example : six .f32 0x80000001 = [true, false, true, false, false, true] := by decide +kernel
example : six .f32 0x807fffff = [true, false, true, false, false, true] := by decide +kernel
example : six .f64 0x0000000000000001 = [true, false, true, false, false, true] := by decide +kernel
example : six .f64 0x000fffffffffffff = [true, false, true, false, false, true] := by decide +kernel
example : six .f64 0x8000000000000001 = [true, false, true, false, false, true] := by decide +kernel
example : six .f64 0x800fffffffffffff = [true, false, true, false, false, true] := by decide +kernel
-- The smallest and the largest normal number, of either sign, and 1.
example : six .f32 0x00800000 = [true, false, true, false, true, false] := by decide +kernel
example : six .f32 0x80800000 = [true, false, true, false, true, false] := by decide +kernel
example : six .f32 0x7f7fffff = [true, false, true, false, true, false] := by decide +kernel
example : six .f32 0xff7fffff = [true, false, true, false, true, false] := by decide +kernel
example : six .f32 0x3f800000 = [true, false, true, false, true, false] := by decide +kernel
example : six .f64 0x0010000000000000 = [true, false, true, false, true, false] := by decide +kernel
example : six .f64 0x7fefffffffffffff = [true, false, true, false, true, false] := by decide +kernel
example : six .f64 0xffefffffffffffff = [true, false, true, false, true, false] := by decide +kernel
-- The infinities: not finite, a number, neither normal nor subnormal.
example : six .f32 0x7f800000 = [false, true, true, false, false, false] := by decide +kernel
example : six .f32 0xff800000 = [false, true, true, false, false, false] := by decide +kernel
example : six .f64 0x7ff0000000000000 = [false, true, true, false, false, false] := by decide +kernel
example : six .f64 0xfff0000000000000 = [false, true, true, false, false, false] := by decide +kernel
-- NaNs, quiet and signalling, of either sign: only `.notanumber`.
example : six .f32 0x7fc00000 = [false, false, false, true, false, false] := by decide +kernel
example : six .f32 0x7f800001 = [false, false, false, true, false, false] := by decide +kernel
example : six .f32 0xffc00000 = [false, false, false, true, false, false] := by decide +kernel
example : six .f32 0xff800001 = [false, false, false, true, false, false] := by decide +kernel
example : six .f32 0x7fffffff = [false, false, false, true, false, false] := by decide +kernel
example : six .f64 0x7ff8000000000000 = [false, false, false, true, false, false] := by decide +kernel
example : six .f64 0x7ff0000000000001 = [false, false, false, true, false, false] := by decide +kernel
example : six .f64 0xfff8000000000000 = [false, false, false, true, false, false] := by decide +kernel
example : six .f64 0xfff0000000000001 = [false, false, false, true, false, false] := by decide +kernel
example : six .f64 0x7fffffffffffffff = [false, false, false, true, false, false] := by decide +kernel

/-! ### The tests and the value of the encoding

`.subnormal` is the encoding of a number below the smallest normal number that is not zero
(`isTiny`, which `.ftz` flushes), and `.normal` a finite value that is not: checked on these
eighteen single-precision and sixteen double-precision encodings, not on every one. -/

def edges32 : List Nat :=
  [0x00000000, 0x80000000, 0x00000001, 0x00000002, 0x007fffff, 0x80000001, 0x807fffff, 0x00800000,
   0x80800000, 0x00800001, 0x7f7fffff, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc00000,
   0x7f800001, 0xffc00000, 0xff800001]

def edges64 : List Nat :=
  [0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x000fffffffffffff,
   0x8000000000000001, 0x800fffffffffffff, 0x0010000000000000, 0x8010000000000000,
   0x0010000000000001, 0x7fefffffffffffff, 0x3ff0000000000000, 0x7ff0000000000000,
   0xfff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 0xfff8000000000000]

def agrees (t : DataType) (fmt : FloatFormat) (c : Nat) : Bool :=
  let v := fmt.decodeNat c
  let finite := !v.isNaN && (match v with | .inf _ => false | _ => true)
  test .subnormal t (BitVec.ofNat _ c) == isTiny fmt v &&
  test .normal t (BitVec.ofNat _ c) == (finite && !isTiny fmt v) &&
  test .finite t (BitVec.ofNat _ c) == finite

example : edges32.all (agrees .f32 .binary32) = true := by decide +kernel
example : edges64.all (agrees .f64 .binary64) = true := by decide +kernel

/-! ### Constants

A constant is read as the instruction's type reads it (`Const.toBits?`): a double is rounded
to a single for `.f32`, and a NaN stays a NaN. -/

def ofConst (t : DataType) (e : ConstExpr) (op : Op) : Option Bool :=
  (e.eval.bind (·.toBits? t)).map (test op t)

-- `1e40` is beyond the largest single: infinite for `.f32`, finite for `.f64`.
example : ofConst .f32 (.float (10 ^ 40)) .infinite = some true := by decide +kernel
example : ofConst .f64 (.float (10 ^ 40)) .normal = some true := by decide +kernel
-- The smallest subnormal double is +0 as a single: normal.
example : ofConst .f32 (.f64Bits 0x0000000000000001) .normal = some true := by decide +kernel
example : ofConst .f64 (.f64Bits 0x0000000000000001) .subnormal = some true := by decide +kernel
-- A signalling double NaN stays a NaN as a single.
example : ofConst .f32 (.f64Bits 0x7ff4000000000000) .notanumber = some true := by decide +kernel
-- A single-precision constant is not one of `.f64` (`testp-f64-single-constant`).
example : ofConst .f64 (.f32Bits 0x7f800000) .infinite = none := by decide +kernel
-- A constant expression is evaluated in double precision (4.5.2), and then rounded for `.f32`
-- (`testp-constant-expression`, `testp-constant-expression-beyond-single`,
-- `testp-f64-constant-expression`): 1e60 is a double, and beyond the largest single.
example : ofConst .f32 (.bin .add (.float 1) (.float 1)) .number = some true := by decide +kernel
example : ofConst .f32 (.bin .add (.float 1) (.float 1)) .normal = some true := by decide +kernel
example : ofConst .f32 (.bin .mul (.float (10 ^ 30)) (.float (10 ^ 30))) .infinite = some true := by
  decide +kernel
example : ofConst .f64 (.bin .mul (.float (10 ^ 30)) (.float (10 ^ 30))) .normal = some true := by
  decide +kernel
-- An integer is not a constant of either type (`testp-integer-constant`).
example : ofConst .f32 (.int 1) .finite = none := by decide +kernel

end PTX.Tests.Instructions.Testp
