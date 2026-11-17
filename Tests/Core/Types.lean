module

import PTXLean.Core

/-!
# Checked examples for `PTXLean.Core.Types`

Each example is decided by computation. Those marked `ptxas` reproduce an accept or reject
verdict observed on 2026-11-16 with `ptxas` from CUDA 13.2 (PTX ISA 9.2, target `sm_120`), by
assembling a kernel with one declaration and one instruction.

Tables 27 and 28 of the spec are transcribed in full (the transcription was generated from
the spec text, not typed). For `ld` and `st`, `ptxas` agrees with the accept/reject pattern
of both tables in all 240 cells that can be tested; the `.f16` row cannot, because neither
instruction has an `.f16` form.

Two places where `ptxas` and the spec differ are marked DIFFERS. The definitions follow the spec.

Those marked `gpu` reproduce a result computed on an RTX 5090 on 2026-11-17 by the kernels in
`scripts/probes/`; `scripts/probes/run.sh` reruns them.
-/

namespace PTX.Tests.Types

open PTX.DataType

/-! ## The vocabulary -/

example : fundamental.length = 18 := by decide
example : named.length = 55 := by decide

-- Every named type is well formed, and names and types correspond one to one.
example : named.all (fun p => decide p.2.WellFormed) = true := by decide
example : named.all (fun p => ofName? p.1 == some p.2) = true := by decide
example : named.all (fun p => name? p.2 == some p.1) = true := by decide

example : ofName? "u8x4" = some u8x4 := by decide
example : ofName? "f8" = none := by decide
example : ofName? "s128" = none := by decide

-- Container widths, Table 9 (the register type each packed type needs).
example : f16x2.width = 32 := by decide
example : f32x2.width = 64 := by decide
example : bf16x2.width = 32 := by decide
example : e4m3x2.width = 16 := by decide
example : e5m2x2.width = 16 := by decide
example : e2m3x2.width = 16 := by decide
example : e3m2x2.width = 16 := by decide
example : ue8m0x2.width = 16 := by decide
example : ue5m3x2.width = 16 := by decide
example : s2f6x2.width = 16 := by decide
example : e2m1x2.width = 8 := by decide
example : e4m3x4.width = 32 := by decide
example : e5m2x4.width = 32 := by decide
example : e2m3x4.width = 32 := by decide
example : e3m2x4.width = 32 := by decide
example : e2m1p4x4.width = 32 := by decide
example : ue8m0x4.width = 32 := by decide
example : e2m1x4.width = 16 := by decide
example : u16x2.width = 32 := by decide
example : u8x4.width = 32 := by decide
-- 5.2.3: a single ue4m3 value is 7 bits in a `.b8` register.
example : ue4m3.width = 8 ∧ ue4m3.elem.width = 7 := by decide

/-! ## Variable declarations (`ptxas`) -/

example : isFundamental b128 = true := by decide
example : isFundamental f16x2 = true := by decide
example : isFundamental bf16 = false := by decide
example : isFundamental tf32 = false := by decide
example : isFundamental e4m3 = false := by decide
example : isFundamental u8x4 = false := by decide
example : isFundamental f32x2 = false := by decide
example : isFundamental u4 = false := by decide
example : isFundamental b1 = false := by decide

example : (VarType.mk pred 1).valid = true := by decide
example : (VarType.mk pred 2).valid = false := by decide
example : (VarType.mk f64 2).valid = true := by decide
example : (VarType.mk f64 4).valid = false := by decide
example : (VarType.mk b64 2).valid = true := by decide
example : (VarType.mk b64 4).valid = false := by decide
example : (VarType.mk b128 2).valid = false := by decide
example : (VarType.mk f16x2 2).valid = true := by decide
example : (VarType.mk f16x2 4).valid = true := by decide
example : (VarType.mk b8 4).valid = true := by decide
example : (VarType.mk f32 3).valid = false := by decide
example : (VarType.mk b8 8).valid = false := by decide

/-! ## Compatibility, 5.2.1 (`ptxas`, with `add` and `xor`) -/

example : s32.accepts u32 = true := by decide
example : s32.accepts b32 = true := by decide
example : s32.accepts f32 = false := by decide
example : f32.accepts b32 = true := by decide
example : f32.accepts u32 = false := by decide
example : s32.accepts u64 = false := by decide
example : s32.accepts b64 = false := by decide
example : s32.accepts u16 = false := by decide
example : b32.accepts f32 = true := by decide
example : b32.accepts u32 = true := by decide
example : b32.accepts f16x2 = true := by decide
example : b32.accepts u64 = false := by decide
example : s16.accepts f16 = false := by decide
example : f16.accepts f16 = true := by decide
example : f16.accepts b16 = true := by decide

-- `.f16x2` goes with itself and with `.b32` (Table 9), not with `.f32` or `.f16`.
example : f16x2.accepts f16x2 = true := by decide
example : f16x2.accepts b32 = true := by decide
example : f16x2.accepts f32 = false := by decide
example : f16x2.accepts u32 = false := by decide
example : f16x2.accepts b64 = false := by decide
example : f32.accepts f16x2 = false := by decide
example : f16.accepts f16x2 = false := by decide
example : s64.accepts f16x2 = false := by decide
example : s16.accepts f16x2 = false := by decide

-- DIFFERS: `ptxas` accepts an `.f16x2` register with `add.s32` and `add.u32`. The spec makes
-- a floating-point type compatible only with itself and with bit types.
example : s32.accepts f16x2 = false := by decide
example : u32.accepts f16x2 = false := by decide

-- Types that are not fundamental need a bit-typed register of exactly their width.
example : u16x2.accepts b32 = true := by decide
example : u16x2.accepts u32 = false := by decide
example : u16x2.accepts f32 = false := by decide
example : u8x4.accepts u32 = false := by decide

/-! ## The relaxed rule of `ld`, `st` and `cvt`, 9.4.1 -/

inductive Cell where
  /-- allowed, no conversion -/
  | o
  /-- chop -/
  | c
  /-- zero-extend -/
  | z
  /-- sign-extend -/
  | s
  /-- invalid -/
  | i
deriving DecidableEq

open Cell

/-- Row and column order of Tables 27 and 28. -/
def tys : List DataType :=
  [b8, b16, b32, b64, b128, s8, s16, s32, s64, u8, u16, u32, u64, f16, f32, f64]

/-- Table 27 as the definitions give it: instruction type `t`, source operand type `op`. -/
def srcCell (t op : DataType) : Cell :=
  if !t.acceptsWide op then i else if t.width = op.width then o else c

/-- Table 28 as the definitions give it: instruction type `t`, destination operand type `op`. -/
def dstCell (t op : DataType) : Cell :=
  if !t.acceptsWide op then i
  else if t.width = op.width then o
  else if t.signExtends then s else z

/-- Table 27, relaxed type-checking rules for source operands. -/
def table27 : List (List Cell) :=
  [[o, c, c, c, c, o, c, c, c, o, c, c, c, c, c, c],   -- b8
   [i, o, c, c, c, i, o, c, c, i, o, c, c, o, c, c],   -- b16
   [i, i, o, c, c, i, i, o, c, i, i, o, c, i, o, c],   -- b32
   [i, i, i, o, c, i, i, i, o, i, i, i, o, i, i, o],   -- b64
   [i, i, i, i, o, i, i, i, i, i, i, i, i, i, i, i],   -- b128
   [o, c, c, c, c, o, c, c, c, o, c, c, c, i, i, i],   -- s8
   [i, o, c, c, c, i, o, c, c, i, o, c, c, i, i, i],   -- s16
   [i, i, o, c, c, i, i, o, c, i, i, o, c, i, i, i],   -- s32
   [i, i, i, o, c, i, i, i, o, i, i, i, o, i, i, i],   -- s64
   [o, c, c, c, c, o, c, c, c, o, c, c, c, i, i, i],   -- u8
   [i, o, c, c, c, i, o, c, c, i, o, c, c, i, i, i],   -- u16
   [i, i, o, c, c, i, i, o, c, i, i, o, c, i, i, i],   -- u32
   [i, i, i, o, c, i, i, i, o, i, i, i, o, i, i, i],   -- u64
   [i, o, c, c, c, i, i, i, i, i, i, i, i, o, i, i],   -- f16
   [i, i, o, c, c, i, i, i, i, i, i, i, i, i, o, i],   -- f32
   [i, i, i, o, c, i, i, i, i, i, i, i, i, i, i, o]]   -- f64

/-- Table 28, relaxed type-checking rules for destination operands. -/
def table28 : List (List Cell) :=
  [[o, z, z, z, z, o, z, z, z, o, z, z, z, z, z, z],   -- b8
   [i, o, z, z, z, i, o, z, z, i, o, z, z, o, z, z],   -- b16
   [i, i, o, z, z, i, i, o, z, i, i, o, z, i, o, z],   -- b32
   [i, i, i, o, z, i, i, i, o, i, i, i, o, i, i, o],   -- b64
   [i, i, i, i, o, i, i, i, i, i, i, i, i, i, i, i],   -- b128
   [o, s, s, s, s, o, s, s, s, o, s, s, s, i, i, i],   -- s8
   [i, o, s, s, s, i, o, s, s, i, o, s, s, i, i, i],   -- s16
   [i, i, o, s, s, i, i, o, s, i, i, o, s, i, i, i],   -- s32
   [i, i, i, o, s, i, i, i, o, i, i, i, o, i, i, i],   -- s64
   [o, z, z, z, z, o, z, z, z, o, z, z, z, i, i, i],   -- u8
   [i, o, z, z, z, i, o, z, z, i, o, z, z, i, i, i],   -- u16
   [i, i, o, z, z, i, i, o, z, i, i, o, z, i, i, i],   -- u32
   [i, i, i, o, z, i, i, i, o, i, i, i, o, i, i, i],   -- u64
   [i, o, z, z, z, i, i, i, i, i, i, i, i, o, i, i],   -- f16
   [i, i, o, z, z, i, i, i, i, i, i, i, i, i, o, i],   -- f32
   [i, i, i, o, z, i, i, i, i, i, i, i, i, i, i, o]]   -- f64

-- The definitions reproduce both tables, all 256 cells each.
example : tys.map (fun t => tys.map (srcCell t)) = table27 := by decide
example : tys.map (fun t => tys.map (dstCell t)) = table28 := by decide

-- An `.f16x2` register as the data operand of `ld` and `st` (`ptxas`): accepted with bit
-- types up to 32 bits, rejected with floating-point types and with 64-bit types.
example : b8.acceptsWide f16x2 = true := by decide
example : b16.acceptsWide f16x2 = true := by decide
example : b32.acceptsWide f16x2 = true := by decide
example : b64.acceptsWide f16x2 = false := by decide
example : b128.acceptsWide f16x2 = false := by decide
example : s64.acceptsWide f16x2 = false := by decide
example : u64.acceptsWide f16x2 = false := by decide
example : f32.acceptsWide f16x2 = false := by decide
example : f64.acceptsWide f16x2 = false := by decide

-- DIFFERS: `ptxas` also accepts it with the integer types up to 32 bits (`ld.global.s8` to
-- `ld.global.u32`), as it does for `add` above.
example : s8.acceptsWide f16x2 = false := by decide
example : u32.acceptsWide f16x2 = false := by decide

-- Alternate and packed formats get no relaxation, in `cvt` either (`ptxas`).
example : bf16.acceptsWide b16 = true := by decide
example : bf16.acceptsWide b32 = false := by decide
example : bf16.acceptsWide u16 = false := by decide
example : bf16.acceptsWide f16 = false := by decide
example : tf32.acceptsWide b32 = true := by decide
example : tf32.acceptsWide f32 = false := by decide
example : tf32.acceptsWide b64 = false := by decide
example : e4m3x2.acceptsWide b16 = true := by decide
example : e4m3x2.acceptsWide b32 = false := by decide
example : e4m3x2.acceptsWide u16 = false := by decide

/-! ## Values of wide operands -/

-- 6.5.1, note 1: "cvt.s16.u32 targeting a 32-bit register first chops to 16-bit, then
-- sign-extends to 32-bit".
example : s16.widen 32 (s16.narrow (0x0001FFFF#32)) = 0xFFFFFFFF#32 := by decide
example : u16.widen 32 (u16.narrow (0x0001FFFF#32)) = 0x0000FFFF#32 := by decide
example : b8.widen 64 (b8.narrow (0x1234#16)) = 0x34#64 := by decide
-- Only signed integer types sign-extend.
example : f32.signExtends = false := by decide
example : s8x4.signExtends = false := by decide
example : s2f6.signExtends = false := by decide

/-! ## Elements of packed values

The width of a value of type `t` is `t.width`, so literals are written with that type and
results are compared as numbers. -/

example : (u8x4.lane (0x04030201 : BitVec u8x4.width) 0).toNat = 0x01 := by decide
example : (u8x4.lane (0x04030201 : BitVec u8x4.width) 3).toNat = 0x04 := by decide
example : (f16x2.lane (0x3C004000 : BitVec f16x2.width) 1).toNat = 0x3C00 := by decide
example : (u16x2.pack fun k => BitVec.ofNat _ (k + 1)).toNat = 0x00020001 := by decide

-- `.e2m1p4x4`: 4-bit elements, each in a byte with four zero bits above it.
example : (e2m1p4x4.lane (0x0D0C0B0A : BitVec e2m1p4x4.width) 2).toNat = 0xC := by decide
example : e2m1p4x4.Padded (0x0D0C0B0A : BitVec e2m1p4x4.width) := by decide
example : ¬ e2m1p4x4.Padded (0x1D0C0B0A : BitVec e2m1p4x4.width) := by decide
-- `.e2m1x4` has the same elements without padding, in 16 bits.
example : (e2m1x4.lane (0xDCBA : BitVec e2m1x4.width) 2).toNat = 0xC := by decide
example : e2m1x4.Padded (0xDCBA : BitVec e2m1x4.width) := by decide
-- `.e2m3x2`: 6-bit elements, "2 MSB bits padded with zeros".
example : (e2m3x2.lane (0x3F01 : BitVec e2m3x2.width) 1).toNat = 0x3F := by decide
example : e2m3x2.Padded (0x3F01 : BitVec e2m3x2.width) := by decide
example : ¬ e2m3x2.Padded (0x7F01 : BitVec e2m3x2.width) := by decide

/-! ## Lane layout on the GPU (`gpu`)

Lane-wise addition written with `lane` and `pack` gives what `add.u16x2` and `add.u8x4`
computed: the elements are adjacent bit fields and no carry crosses between them. -/

/-- Element-wise addition, as the packed integer `add` does it. -/
def addLanes (t : DataType) (a b : BitVec t.width) : BitVec t.width :=
  t.pack fun k => t.lane a k + t.lane b k

example : (addLanes u16x2 0x00FFFFFF 0x00010001).toNat = 0x01000000 := by decide
example : (addLanes u8x4 0x01FF02FE 0x01010102).toNat = 0x02000300 := by decide

-- `cvt.rn.satfinite.e2m3x2.f32` of (-1.0, 2.0) produced 0x2810: 6-bit elements with the sign
-- at bit 5 of each byte and two zero bits above it, as `stride = 8` describes.
example : e2m3x2.Padded (0x2810 : BitVec e2m3x2.width) := by decide
example : (e2m3x2.lane (0x2810 : BitVec e2m3x2.width) 1).toNat = 0b101000 := by decide
example : (e2m3x2.lane (0x2810 : BitVec e2m3x2.width) 0).toNat = 0b010000 := by decide
-- `cvt.rn.satfinite.e2m1x2.f32` of (-1.0, 2.0) produced 0xA4: two 4-bit elements, no padding.
example : (e2m1x2.lane (0xA4 : BitVec e2m1x2.width) 1).toNat = 0b1010 := by decide
example : (e2m1x2.lane (0xA4 : BitVec e2m1x2.width) 0).toNat = 0b0100 := by decide

/-! ## Vector components -/

-- `gpu`: storing the vector {1, 2, 3, 4} with `st.v4.u32` wrote the bytes
-- 01 00 00 00 02 00 00 00 03 00 00 00 04 00 00 00, lowest address first. Read as one
-- little-endian 128-bit value that is the number below, so component 0 is the low bits.
-- `ld.v4` into a vector register gave `.x` the element at the lowest address.

def v4f32 : VarType := ⟨f32, 4⟩

example : v4f32.width = 128 := by decide
example : (v4f32.component (0x00000004000000030000000200000001 : BitVec v4f32.width) 0).toNat
    = 1 := by decide
example : (v4f32.component (0x00000004000000030000000200000001 : BitVec v4f32.width) 3).toNat
    = 4 := by decide
set_option maxRecDepth 4096 in
example : (v4f32.ofComponents fun k => BitVec.ofNat _ (k + 1)).toNat
    = 0x00000004000000030000000200000001 := by decide

end PTX.Tests.Types
