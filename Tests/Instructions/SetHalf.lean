module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `set`

What the decoder of `PTXLean/Instructions/SetHalf.lean` says, with one example for each
probe on half-precision `set` of `scripts/probes/instructions.sh` with a name that begins
with `seth-`, under the same name (`Tests/Instructions/Common.lean` says how to read them;
the cases named `set-half-*` are in `Tests/Instructions/SetCompare.lean`); what the
instruction writes; and from which version and on which targets the forms are there. The
words of the device on the cases of `scripts/probes/set-half.py` are in
`Tests/Instructions/SetHalfVectors.lean`, checked by the kernel.
-/

namespace PTX.Tests.Instructions.SetHalf

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The decoder -/

-- seth-f16-f32
example : verdict (ins "set" ["lt", "ftz", "f16", "f32"] [r "%fh", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- seth-f16-dst-b16
example : verdict (ins "set" ["eq", "f16", "u32"] [r "%bh", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- seth-f16-f64
example : verdict (ins "set" ["gtu", "f16", "f64"] [r "%fh", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- seth-f16-s16
example : verdict (ins "set" ["ge", "f16", "s16"] [r "%fh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- seth-f16-b64
example : verdict (ins "set" ["ne", "f16", "b64"] [r "%fh", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- seth-f16-f16
example : verdict (ins "set" ["nan", "f16", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-bf16-f32
example : verdict (ins "set" ["lt", "bf16", "f32"] [r "%bh", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- seth-bf16-f16
example : verdict (ins "set" ["lt", "bf16", "f16"] [r "%bh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-bf16-u64
example : verdict (ins "set" ["le", "bf16", "u64"] [r "%bh", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- seth-u16-f16
example : verdict (ins "set" ["lt", "u16", "f16"] [r "%h", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-u16-dst-s16
example : verdict (ins "set" ["lt", "u16", "f16"] [r "%sh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-s16-bf16
example : verdict (ins "set" ["lt", "s16", "bf16"] [r "%sh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- seth-s32-f16
example : verdict (ins "set" ["equ", "s32", "f16"] [r "%s", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-u32-f16-b16
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%r", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- seth-f16x2
example : verdict (ins "set" ["lt", "ftz", "f16x2", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- seth-f16x2-regs
example : verdict (ins "set" ["lt", "f16x2", "f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- seth-u32-f16x2
example : verdict (ins "set" ["lt", "u32", "f16x2"] [r "%r", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- seth-bf16x2
example : verdict (ins "set" ["lt", "bf16x2", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- seth-s32-bf16x2
example : verdict (ins "set" ["geu", "s32", "bf16x2"] [r "%s", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- seth-f16-bf16
example : verdict (ins "set" ["lt", "f16", "bf16"] [r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- seth-bf16-bf16: STRICTER: the source types of `set.CmpOp.bf16.stype` are those of `.stype`, which has no `.bf16`
example : verdict (ins "set" ["lt", "bf16", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- seth-b16-f16
example : verdict (ins "set" ["lt", "b16", "f16"] [r "%bh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-u16-f16x2
example : verdict (ins "set" ["lt", "u16", "f16x2"] [r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-bf16x2-f16x2
example : verdict (ins "set" ["lt", "bf16x2", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-f16x2-bf16x2
example : verdict (ins "set" ["lt", "f16x2", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-f16-f16x2
example : verdict (ins "set" ["lt", "f16", "f16x2"] [r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-f16x2-f32
example : verdict (ins "set" ["lt", "f16x2", "f32"] [r "%br", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- seth-one-type
example : verdict (ins "set" ["lt", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-three-types
example : verdict (ins "set" ["lt", "u32", "f16", "f16"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-equ-u32
example : verdict (ins "set" ["equ", "f16", "u32"] [r "%fh", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- seth-num-s16
example : verdict (ins "set" ["num", "bf16", "s16"] [r "%bh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- seth-lt-b32
example : verdict (ins "set" ["lt", "f16", "b32"] [r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-eq-b32
example : verdict (ins "set" ["eq", "f16", "b32"] [r "%fh", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- seth-lo-f16
example : verdict (ins "set" ["lo", "u32", "f16"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-hs-u16: STRICTER: the comparisons of 9.7.8.1 are those for floating point
example : verdict (ins "set" ["hs", "bf16", "u16"] [r "%bh", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- seth-ftz-f16-f16
example : verdict (ins "set" ["lt", "ftz", "f16", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-ftz-u16-f16
example : verdict (ins "set" ["lt", "ftz", "u16", "f16"] [r "%h", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-ftz-f64
example : verdict (ins "set" ["lt", "ftz", "f16", "f64"] [r "%fh", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- seth-ftz-u32
example : verdict (ins "set" ["lt", "ftz", "f16", "u32"] [r "%fh", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- seth-ftz-b16
example : verdict (ins "set" ["eq", "ftz", "f16", "b16"] [r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- seth-ftz-bf16-f32
example : verdict (ins "set" ["lt", "ftz", "bf16", "f32"] [r "%bh", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- seth-ftz-u16-bf16
example : verdict (ins "set" ["lt", "ftz", "u16", "bf16"] [r "%h", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- seth-ftz-u32-bf16x2
example : verdict (ins "set" ["lt", "ftz", "u32", "bf16x2"] [r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-ftz-twice
example : verdict (ins "set" ["lt", "ftz", "ftz", "u32", "f16"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-rn
example : verdict (ins "set" ["lt", "rn", "u32", "f16"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-ftz-last: STRICTER: the syntax is `set.CmpOp{.ftz}.dtype.f16`
example : verdict (ins "set" ["lt", "u32", "f16", "ftz"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-type-first: STRICTER: the syntax has the two types last
example : verdict (ins "set" ["u32", "lt", "f16"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-f16-first: STRICTER: the syntax has the two types last
example : verdict (ins "set" ["f16", "lt", "f32"] [r "%fh", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- seth-ftz-before-bool: STRICTER: the syntax is `set.CmpOp.BoolOp{.ftz}.dtype.f16`
example : verdict (ins "set" ["lt", "ftz", "and", "u16", "f16"] [r "%h", r "%fh", r "%fh", r "%p"])
    = .invalid := by decide +kernel
-- seth-bool-first: STRICTER: the syntax has the comparison first
example : verdict (ins "set" ["and", "lt", "u16", "f16"] [r "%h", r "%fh", r "%fh", r "%p"])
    = .invalid := by decide +kernel
-- seth-pred-mod: STRICTER: the syntax has no `.pred` among the modifiers
example : verdict (ins "set" ["lt", "pred", "u32", "f16"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-and
example : verdict (ins "set" ["lt", "and", "ftz", "u16", "f16"] [r "%h", r "%fh", r "%fh", r "%p"])
    = .accepted := by decide +kernel
-- seth-or-not
example : verdict (ins "set" ["lt", "or", "f16", "f32"] [r "%fh", r "%f", r "%f", .atom (.not "%p")])
    = .accepted := by decide +kernel
-- seth-xor-bf16
example : verdict (ins "set" ["lt", "xor", "bf16", "f32"] [r "%bh", r "%f", r "%f", r "%p"])
    = .accepted := by decide +kernel
-- seth-c-const
example : verdict (ins "set" ["lt", "and", "f16", "f16"] [r "%fh", r "%fh", r "%fh", n 1])
    = .accepted := by decide +kernel
-- seth-c-const-f16x2
example : verdict (ins "set" ["lt", "and", "u32", "f16x2"] [r "%r", r "%br", r "%br", n 0])
    = .accepted := by decide +kernel
-- seth-c-const-bf16
example : verdict (ins "set" ["lt", "and", "bf16", "f32"] [r "%bh", r "%f", r "%f", n 1])
    = .invalid := by decide +kernel
-- seth-c-const-u32-bf16
example : verdict (ins "set" ["lt", "and", "u32", "bf16"] [r "%r", r "%bh", r "%bh", n 1])
    = .invalid := by decide +kernel
-- seth-c-const-bf16x2
example : verdict (ins "set" ["lt", "and", "u32", "bf16x2"] [r "%r", r "%br", r "%br", n 0])
    = .invalid := by decide +kernel
-- seth-c-const-high: DEVICE: D4, true by the spec and false on the device
example : verdict (ins "set" ["lt", "and", "u32", "f16"] [r "%r", r "%fh", r "%fh", n 0x100000000])
    = .undefined := by decide +kernel
-- seth-c-no-bool
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%r", r "%fh", r "%fh", r "%p"])
    = .invalid := by decide +kernel
-- seth-bool-no-c
example : verdict (ins "set" ["lt", "and", "u32", "f16"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-two-bools
example : verdict (ins "set" ["lt", "and", "or", "u32", "f16"] [r "%r", r "%fh", r "%fh", r "%p"])
    = .invalid := by decide +kernel
-- seth-c-u32
example : verdict (ins "set" ["lt", "and", "u32", "f16"] [r "%r", r "%fh", r "%fh", r "%r"])
    = .invalid := by decide +kernel
-- seth-dst-bucket
example : verdict (ins "set" ["lt", "u32", "f16"] [.atom .bucket, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-dst-u16-for-f16
example : verdict (ins "set" ["eq", "f16", "f16"] [r "%h", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-dst-f16-for-bf16
example : verdict (ins "set" ["lt", "bf16", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-dst-u32-for-f16x2
example : verdict (ins "set" ["lt", "f16x2", "f16x2"] [r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-dst-wide
example : verdict (ins "set" ["lt", "u16", "f16"] [r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-dst-f32
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%f", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-dst-b32-u32
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%br", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-dst-f16x2-u32: STRICTER: `.f16x2` is not compatible with `.u32` (5.2.1)
example : verdict (ins "set" ["lt", "u32", "f16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-dst-f16x2-bf16x2
example : verdict (ins "set" ["lt", "bf16x2", "bf16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-dst-comp
example : verdict (ins "set" ["lt", "f16", "f16"] [sel "%vh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- seth-dst-comp-u32
example : verdict (ins "set" ["lt", "u32", "f16x2"] [sel "%v" 0, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- seth-dst-vector
example : verdict (ins "set" ["lt", "u32", "f16x2"] [r "%w", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- seth-src-u16-for-f16
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%r", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- seth-src-f16-for-bf16
example : verdict (ins "set" ["lt", "u16", "bf16"] [r "%h", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- seth-src-f16x2-regs
example : verdict (ins "set" ["lt", "u32", "f16x2"] [r "%r", r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- seth-src-f16x2-u32: STRICTER: `.f16x2` is not compatible with `.u32` (5.2.1)
example : verdict (ins "set" ["eq", "f16", "u32"] [r "%fh", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- seth-src-f16x2-b32
example : verdict (ins "set" ["eq", "f16", "b32"] [r "%fh", r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- seth-src-f16x2-for-bf16x2
example : verdict (ins "set" ["lt", "u32", "bf16x2"] [r "%r", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- seth-src-comp
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%r", sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- seth-src-comp-f16x2
example : verdict (ins "set" ["lt", "u32", "f16x2"] [r "%r", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- seth-src-const-f16
example : verdict (ins "set" ["lt", "f16", "f16"] [r "%fh", r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- seth-src-hexfloat-f16
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%r", r "%fh", .const (.f32Bits 0x3f800000)])
    = .invalid := by decide +kernel
-- seth-src-const-f16x2
example : verdict (ins "set" ["lt", "u32", "f16x2"] [r "%r", r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- seth-src-hexfloat-f32
example : verdict (ins "set" ["lt", "f16", "f32"] [r "%fh", r "%f", .const (.f32Bits 0x3f800000)])
    = .accepted := by decide +kernel
-- seth-src-decimal-f32
example : verdict (ins "set" ["lt", "f16", "f32"] [r "%fh", r "%f", dec (3/2)])
    = .accepted := by decide +kernel
-- seth-src-int-u32
example : verdict (ins "set" ["lt", "bf16", "u32"] [r "%bh", r "%r", n 5])
    = .accepted := by decide +kernel
-- seth-bf16-f32-double: DEVICE: the device compares the low 32 bits of a double-precision constant with .bf16 and .f32 (docs/deviations.md, D40)
example : verdict (ins "set" ["eq", "bf16", "f32"] [r "%bh", .const (.f64Bits 0x3ff8000000000000), r "%f"])
    = .undefined := by decide +kernel
-- seth-bf16-f32-decimal: DEVICE: D40
example : verdict (ins "set" ["eq", "bf16", "f32"] [r "%bh", r "%f", dec (3/2)])
    = .undefined := by decide +kernel
-- seth-bf16-f32-two-consts: DEVICE: D40
example : verdict (ins "set" ["eq", "bf16", "f32"] [r "%bh", .const (.f64Bits 0x3ff8000000000000), .const (.f32Bits 0x3fc00000)])
    = .undefined := by decide +kernel
-- seth-bf16-f32-single
example : verdict (ins "set" ["eq", "bf16", "f32"] [r "%bh", .const (.f32Bits 0x3fc00000), r "%f"])
    = .accepted := by decide +kernel
-- seth-f16-f32-double
example : verdict (ins "set" ["eq", "f16", "f32"] [r "%fh", .const (.f64Bits 0x3ff8000000000000), r "%f"])
    = .accepted := by decide +kernel
-- seth-bf16-f64-double
example : verdict (ins "set" ["eq", "bf16", "f64"] [r "%bh", .const (.f64Bits 0x3ff8000000000000), r "%fd"])
    = .accepted := by decide +kernel
-- seth-src-single-f64: STRICTER: a single-precision constant where `.f64` is expected
example : verdict (ins "set" ["lt", "f16", "f64"] [r "%fh", r "%fd", .const (.f32Bits 0x3f800000)])
    = .invalid := by decide +kernel
-- seth-src-sreg
example : verdict (ins "set" ["lt", "f16", "u32"] [r "%fh", r "%r", sel "%tid" 0])
    = .invalid := by decide +kernel
-- seth-src-var-offset: STRICTER: an address is an operand of the memory instructions and of `mov` (6.4.1)
example : verdict (ins "set" ["lt", "f16", "u32"] [r "%fh", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- seth-src-func: STRICTER: a function name is an operand of `call` and `mov` (6.4.4)
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%r", r "%fh", r "inc"])
    = .invalid := by decide +kernel
-- seth-src-kernel: STRICTER
example : verdict (ins "set" ["lt", "f16", "u32"] [r "%fh", r "%r", r "k"])
    = .invalid := by decide +kernel
-- seth-src-vector
example : verdict (ins "set" ["lt", "u32", "f16x2"] [r "%r", r "%vb", r "%br"])
    = .invalid := by decide +kernel
-- seth-two-operands
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%r", r "%fh"])
    = .invalid := by decide +kernel
-- seth-guarded-u16
example : verdict (ins "set" ["lt", "u16", "f16"] [r "%h", r "%fh", r "%fh"] (gd "%p"))
    = .accepted := by decide +kernel
-- seth-guarded-u32-f16x2
example : verdict (ins "set" ["lt", "u32", "f16x2"] [r "%r", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- seth-guarded-bf16x2
example : verdict (ins "set" ["lt", "or", "bf16x2", "bf16x2"] [r "%br", r "%br", r "%br", r "%p2"] (gd "%p" true))
    = .accepted := by decide +kernel
-- seth-guarded-f16: DEVICE: under a guard that does not hold the device changes the destination (docs/deviations.md, D27)
example : verdict (ins "set" ["lt", "f16", "f32"] [r "%fh", r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- seth-guarded-bf16: DEVICE: D27
example : verdict (ins "set" ["lt", "bf16", "u32"] [r "%bh", r "%r", r "%r2"] (gd "%p" true))
    = .undefined := by decide +kernel
-- seth-guarded-u32-f16: DEVICE: D27
example : verdict (ins "set" ["lt", "u32", "f16"] [r "%r", r "%fh", r "%fh"] (gd "%p"))
    = .undefined := by decide +kernel
-- seth-guarded-s32-bf16: DEVICE: D27
example : verdict (ins "set" ["lt", "s32", "bf16"] [r "%s", r "%bh", r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- seth-guarded-comp: DEVICE: a guarded write to a component (D1)
example : verdict (ins "set" ["lt", "u32", "f16x2"] [sel "%v" 0, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel

/-! ### What `set` writes

"If result is True, 0xffffffff is written for destination types .u32/.s32. 0xffff is written
for destination types .u16/.s16. 1.0 in target precision floating point format is written for
destination type .f16, .bf16. If result is False, 0x0 is written for all integer destination
types. 0.0 in target precision floating point format is written for destination type .f16,
.bf16." -/

section
open PTX.Instructions PTX.Instructions.SetHalf
open Setp (Cmp BoolOp)

/-- The word `set.cmp{.op}{.ftz}.dt.st` writes for the sources `a`, `b` and the third source
`c`. -/
def word (cmp : Cmp) (op : Option BoolOp) (ftz : Bool) (dt st : DataType) (a b : Nat) (c : Bool) :
    Nat :=
  (value ⟨cmp, ftz, dt, st, .bucket, .bucket, .bucket, op.map (·, .bucket)⟩
    (BitVec.ofNat _ a) (BitVec.ofNat _ b) c).toNat

-- 1.0 < 2.0, from `.f32` sources, in each destination type of `.f32`.
example : [f16, bf16].map (word .lt none false · f32 0x3f800000 0x40000000 false)
    = [0x3c00, 0x3f80] := by decide +kernel
example : [f16, bf16].map (word .gt none false · f32 0x3f800000 0x40000000 false)
    = [0, 0] := by decide +kernel
-- Integer and bit-size sources: signed and unsigned as the type is.
example : word .lt none false f16 s16 0xffff 1 false = 0x3c00 := by decide +kernel
example : word .lt none false f16 u16 0xffff 1 false = 0 := by decide +kernel
example : word .eq none false bf16 b64 0x100000000 0x100000000 false = 0x3f80 := by decide +kernel
-- From `.f16` and `.bf16` sources, in each destination type.
example : [f16, bf16, u16, s16, u32, s32].map (word .lt none false · f16 0x3c00 0x4000 false)
    = [0x3c00, 0x3f80, 0xffff, 0xffff, 0xffffffff, 0xffffffff] := by decide +kernel
example : [bf16, u16, s16, u32, s32].map (word .lt none false · bf16 0x3f80 0x4000 false)
    = [0x3f80, 0xffff, 0xffff, 0xffffffff, 0xffffffff] := by decide +kernel
-- The packed types: element 0 in the low half. `a = (1.0, 2.0)`, `b = (2.0, 1.0)`: `lt`
-- holds of element 0 and not of element 1.
example : [f16x2, u32, s32].map (word .lt none false · f16x2 0x40003c00 0x3c004000 false)
    = [0x3c00, 0xffff, 0xffff] := by decide +kernel
example : [f16x2, u32, s32].map (word .lt none false · f16x2 0x3c003c00 0x40004000 false)
    = [0x3c003c00, 0xffffffff, 0xffffffff] := by decide +kernel
-- `.u32` and `.s32` from `.bf16x2` and `.bf16` write `0xffff` in a half and `0xffffffff`, as
-- the Description says; the Semantics of the section has `stype == .bf16x2` and
-- `stype == .bf16` where it means the destination type, which would give 1.0.
example : [bf16x2, u32].map (word .lt none false · bf16x2 0x40003f80 0x3f804000 false)
    = [0x3f80, 0xffff] := by decide +kernel
example : word .lt none false u32 bf16 0x3f80 0x4000 false = 0xffffffff := by decide +kernel
-- NaN: the ordered comparisons are false, the unordered ones true.
example : [Cmp.ne, .neu, .num, .nan].map (word · none false u32 f16 0x7e00 0x3c00 false)
    = [0, 0xffffffff, 0, 0xffffffff] := by decide +kernel
example : [Cmp.lt, .ltu].map (word · none false bf16 f64 0x7ff8000000000000 0x3ff0000000000000 false)
    = [0, 0x3f80] := by decide +kernel
-- `.ftz`: the smallest subnormal number is above zero, and with `.ftz` it is zero, in each
-- element of `.f16x2`, and for `.f32` sources.
example : [false, true].map (word .gt none · u32 f16 0x0001 0 false) = [0xffffffff, 0] := by
  decide +kernel
example : [false, true].map (word .gt none · f16x2 f16x2 0x00010001 0 false) = [0x3c003c00, 0] := by
  decide +kernel
example : [false, true].map (word .gt none · f16 f32 0x00000001 0 false) = [0x3c00, 0] := by
  decide +kernel
-- The Boolean operators with `c`.
example : [false, true].map (word .lt (some .and) false u16 f16 0x3c00 0x4000) = [0, 0xffff] := by
  decide +kernel
example : [false, true].map (word .lt (some .or) false f16 f32 0x40000000 0x3f800000) = [0, 0x3c00] := by
  decide +kernel
example : [false, true].map (word .lt (some .xor) false f16x2 f16x2 0x40003c00 0x3c004000)
    = [0x3c00, 0x3c000000] := by decide +kernel

-- The comparison of an element is that of half-precision `setp` (9.7.8.2) for a half-precision
-- source type, and that of `setp` (9.7.7.2) otherwise.
example : holdsAt .lt false f16x2 0x40003c00#32 0x3c004000#32 1 = SetpHalf.holds .lt false f16x2 0x40003c00#32 0x3c004000#32 1 := by
  exact holdsAt_half (by decide) _ _ _ _ _
example : holdsAt .lt true f32 0x1#32 0x2#32 0 = Setp.holds .lt true f32 0x1#32 0x2#32 := by
  exact holdsAt_other (by decide) _ _ _ _ _

/-! ### The forms, counted from the decoder

The pairs of a destination type and a source type the decoder takes, and with each the
comparisons and `.ftz`: the numbers in the table of the header. -/

/-- The types of a form. -/
def allTypes : List DataType :=
  [b16, b32, b64, u16, u32, u64, s16, s32, s64, f16, f32, f64, bf16, f16x2, bf16x2]

/-- The pairs of types the decoder takes. -/
def pairs : List (DataType × DataType) :=
  allTypes.flatMap fun dt => (allTypes.filter (shape dt ·)).map (dt, ·)

example : pairs.length = 38 := by decide +kernel
-- The forms without a Boolean operator: each pair with each comparison of its source type,
-- with `.ftz` where it goes and without.
example : (pairs.map fun (dt, st) => (cmps st).length * (if ftzFits dt st then 2 else 1)).sum
    = 490 := by decide +kernel

end

/-! ### Availability

"Introduced in PTX ISA version 4.2", "Requires `sm_53` or higher";
"set.{u16, u32, s16, s32}.f16 and set.{u32, s32}.f16x2 are introduced in PTX ISA version 6.5";
the `.bf16` forms from PTX 7.8 on `sm_90` (and PTX 7.7 has no `sm_90`). -/

open PTX.Instructions in
example : (SetHalf.features ⟨.lt, true, f16, f32, .bucket, .bucket, .bucket, none⟩,
    SetHalf.features ⟨.lt, false, u32, f16, .bucket, .bucket, .bucket, none⟩,
    SetHalf.features ⟨.lt, false, bf16, f64, .bucket, .bucket, .bucket, none⟩,
    SetHalf.features ⟨.lt, false, s32, bf16x2, .bucket, .bucket, .bucket, none⟩)
    = ([⟨".f32"⟩, ⟨".f16"⟩, halfFeature],
       [⟨".f16"⟩, ⟨".u32"⟩, halfFeature, SetHalf.intFeature],
       [⟨".f64"⟩, ⟨".bf16"⟩, SetHalf.bf16Feature],
       [⟨".bf16x2"⟩, ⟨".s32"⟩, SetHalf.bf16x2Feature]) := by decide +kernel

/-- A kernel with one half-precision `set` of these modifiers, a destination of register type
`dt` and sources of register type `st`, is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) (dt st : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg dt "%d", reg st "%x",
        ins "set" mods [r "%d", r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨6, 4⟩, ⟨75, .base⟩), (⟨6, 5⟩, ⟨75, .base⟩), (⟨7, 8⟩, ⟨80, .base⟩), (⟨7, 7⟩, ⟨90, .base⟩),
      (⟨7, 8⟩, ⟨90, .base⟩)].map fun (v, a) =>
      (validOn v a ["lt", "f16", "f32"] f16 f32, validOn v a ["lt", "u32", "f16"] u32 f16,
       validOn v a ["lt", "bf16", "u32"] b16 u32, validOn v a ["lt", "u32", "bf16x2"] u32 b32))
    = [(true, false, false, false), (true, true, false, false), (true, true, false, false),
       (false, false, false, false), (true, true, true, true)] := by decide +kernel

end PTX.Tests.Instructions.SetHalf
