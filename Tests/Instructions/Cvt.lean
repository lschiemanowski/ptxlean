module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `cvt` between integer types

What the decoder of `PTXLean/Instructions/Cvt.lean` says, with an example for each probe on
`cvt` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the conversion gives; and
kernels of one thread with what an RTX 5090 gave for them (`scripts/probes/cvt.py`).
-/

namespace PTX.Tests.Instructions.Cvt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

/-- The integer types, in the order of the probes. -/
def types : List String := ["u8", "u16", "u32", "u64", "s8", "s16", "s32", "s64"]

/-- A register of the probes that goes with the type: of its size, signed or not. -/
def regOf : String → String
  | "u8" | "s8" => "%b"
  | "u16"       => "%h"
  | "s16"       => "%sh"
  | "u32"       => "%r"
  | "s32"       => "%s"
  | _           => "%d"

/-- `cvt-D-A`, and with `sat` `cvt-sat-D-A`: `cvt{.sat}.D.A` with a register for each. -/
def pair (sat : Bool) (d a : String) : Verdict :=
  verdict (ins "cvt" ((if sat then ["sat"] else []) ++ [d, a])
    [.atom (.ident (regOf d)), .atom (.ident (regOf a))])

-- `cvt-u8-u8` to `cvt-s64-s64`: every pair of integer types is a form, as `ptxas` has it.
example : (types.all fun d => types.all fun a => pair false d a == .accepted) = true := by
  decide +kernel
-- `cvt-sat-u8-u8` to `cvt-sat-s64-s64`: `.sat` goes with a pair where the destination
-- type cannot hold every number of the source type, and with no other; the rest is
-- invalid. A row for each destination type, a column for each source type, as `ptxas`
-- answered.
example : (types.map fun d => types.map fun a => pair true d a == .accepted)
    = [[false, true, true, true, true, true, true, true],
       [false, false, true, true, true, true, true, true],
       [false, false, false, true, true, true, true, true],
       [false, false, false, false, true, true, true, true],
       [true, true, true, true, false, true, true, true],
       [false, true, true, true, false, false, true, true],
       [false, false, true, true, false, false, false, true],
       [false, false, false, true, false, false, false, false]] := by decide +kernel
example : (types.all fun d => types.all fun a =>
    pair true d a == .accepted || pair true d a == .invalid) = true := by decide +kernel

-- cvt-wide-source
example : verdict (ins "cvt" ["u32", "u8"] [.atom (.ident "%r"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- cvt-wide-destination
example : verdict (ins "cvt" ["s16", "u32"] [.atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- cvt-wide-both
example : verdict (ins "cvt" ["u8", "s8"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- cvt-narrow-source
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- cvt-narrow-destination
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-bits-source
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- cvt-bits-destination
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%bd"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- cvt-bits-wide
example : verdict (ins "cvt" ["u16", "u8"] [.atom (.ident "%br"), .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- cvt-float-source-register
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- cvt-float-destination-register
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%fd"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-pred-source
example : verdict (ins "cvt" ["u32", "u8"] [.atom (.ident "%r"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- cvt-constant
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.imm (.int 5))])
    = .accepted := by decide +kernel
-- cvt-negative-constant
example : verdict (ins "cvt" ["s64", "s32"] [.atom (.ident "%d"), .atom (.imm (.un .neg (.int 5)))])
    = .accepted := by decide +kernel
-- cvt-large-constant
example : verdict (ins "cvt" ["u64", "u8"] [.atom (.ident "%d"), .atom (.imm (.int 300))])
    = .accepted := by decide +kernel
-- cvt-float-constant
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- cvt-special-register
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%tid" (some 0))])
    = .accepted := by decide +kernel
-- cvt-special-register-whole
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%laneid")])
    = .accepted := by decide +kernel
-- cvt-special-register-vector
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%tid")])
    = .invalid := by decide +kernel
-- cvt-special-register-narrow
example : verdict (ins "cvt" ["u32", "u16"] [.atom (.ident "%r"), .atom (.ident "%tid" (some 0))])
    = .accepted := by decide +kernel
-- cvt-special-register-destination
example : verdict (ins "cvt" ["u32", "u32"] [.atom (.ident "%laneid"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-component-source
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%v" (some 1))])
    = .accepted := by decide +kernel
-- cvt-component-destination
example : verdict (ins "cvt" ["u32", "u16"] [.atom (.ident "%v" (some 0)), .atom (.ident "%h")])
    = .accepted := by decide +kernel
-- cvt-vector
example : verdict (ins "cvt" ["u32", "u32"] [.atom (.ident "%v"), .atom (.ident "%v")])
    = .invalid := by decide +kernel
-- cvt-bucket
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.bucket), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-guard
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- cvt-guard-component
example : verdict (ins "cvt" ["u32", "u16"] [.atom (.ident "%v" (some 0)), .atom (.ident "%h")] (gd "%p"))
    = .undefined := by decide +kernel
-- cvt-one-type
example : verdict (ins "cvt" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-three-types
example : verdict (ins "cvt" ["u64", "u32", "u16"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-no-type
example : verdict (ins "cvt" [] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-b32
example : verdict (ins "cvt" ["b32", "u32"] [.atom (.ident "%br"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-from-b32
example : verdict (ins "cvt" ["u64", "b32"] [.atom (.ident "%d"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- cvt-pred-type
example : verdict (ins "cvt" ["u32", "pred"] [.atom (.ident "%r"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- cvt-one-operand
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- cvt-three-operands
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-rni
example : verdict (ins "cvt" ["rni", "u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-rn
example : verdict (ins "cvt" ["rn", "u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-rz-narrow
example : verdict (ins "cvt" ["rzi", "u16", "u32"] [.atom (.ident "%h"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-ftz
example : verdict (ins "cvt" ["ftz", "u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-sat-twice
example : verdict (ins "cvt" ["sat", "sat", "u8", "u32"] [.atom (.ident "%b"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-sat-after-types
example : verdict (ins "cvt" ["u8", "u32", "sat"] [.atom (.ident "%b"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- cvt-sat-wide-registers
example : verdict (ins "cvt" ["sat", "s16", "u32"] [.atom (.ident "%r"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- cvt-relu
example : verdict (ins "cvt" ["relu", "u8", "u32"] [.atom (.ident "%b"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cvt-b128-destination
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%q"), .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- cvt-b128-source
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%q")])
    = .accepted := by decide +kernel
-- cvt-sat-component
example : verdict (ins "cvt" ["sat", "u8", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- cvt-sat-component-source
example : verdict (ins "cvt" ["sat", "u8", "u32"] [.atom (.ident "%r"), .atom (.ident "%v" (some 0))])
    = .accepted := by decide +kernel
-- cvt-label
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "k")])
    = .invalid := by decide +kernel
-- cvt-memory
example : verdict (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- cvt-f32-s32
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .undefined := by decide +kernel
-- cvt-f32-s32-unrounded
example : verdict (ins "cvt" ["f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-s32-f64
example : verdict (ins "cvt" ["rzi", "s32", "f64"] [.atom (.ident "%s"), .atom (.ident "%fd")])
    = .undefined := by decide +kernel
-- cvt-s32-f64-unrounded
example : verdict (ins "cvt" ["s32", "f64"] [.atom (.ident "%s"), .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- cvt-f32-f32-rni
example : verdict (ins "cvt" ["rni", "f32", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-f32-f32
example : verdict (ins "cvt" ["f32", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-f64-f32
example : verdict (ins "cvt" ["f64", "f32"] [.atom (.ident "%fd"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-f32-f64
example : verdict (ins "cvt" ["rn", "f32", "f64"] [.atom (.ident "%f"), .atom (.ident "%fd")])
    = .undefined := by decide +kernel
-- cvt-f16-f32
example : verdict (ins "cvt" ["rn", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-f16x2-f32
example : verdict (ins "cvt" ["rn", "f16x2", "f32"] [.atom (.ident "%hx"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-bf16-f32
example : verdict (ins "cvt" ["rn", "bf16", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-tf32-f32
example : verdict (ins "cvt" ["rna", "tf32", "f32"] [.atom (.ident "%br"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-float-three-operands
example : verdict (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- cvt-float-bad-type
example : verdict (ins "cvt" ["rn", "f32", "b32"] [.atom (.ident "%f"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- cvt-e4m3x2-f32
example : verdict (ins "cvt" ["rn", "satfinite", "e4m3x2", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- cvt-packed-one-operand
example : verdict (ins "cvt" ["rn", "f16x2", "f32"] [.atom (.ident "%hx")])
    = .invalid := by decide +kernel
/-! ### The types are features -/

example : PTX.Instructions.Cvt.features ⟨u64, u32, false, .bucket, .bucket⟩
    = u64.feature?.toList ++ u32.feature?.toList := by decide +kernel

/-! ### What the conversion gives

Table 15: sign extension from a signed type, zero extension from an unsigned one, the low
bits for a narrower type, and the same bits between types of one size. -/

open PTX.Instructions.Cvt in
example : [(convert u64 u32 false 0xf0f0f0f0#32).toNat,
    (convert s64 u32 false 0xf0f0f0f0#32).toNat,
    (convert u64 s32 false 0xf0f0f0f0#32).toNat,
    (convert s64 s32 false 0xf0f0f0f0#32).toNat]
    = [0xf0f0f0f0, 0xf0f0f0f0, 0xfffffffff0f0f0f0, 0xfffffffff0f0f0f0] := by
  decide +kernel
open PTX.Instructions.Cvt in
example : [(convert u8 u32 false 0x8000ff80#32).toNat,
    (convert s8 s64 false 0x1234567890abcdef#64).toNat,
    (convert u16 s32 false 0xffffffff#32).toNat,
    (convert s16 u64 false 0x1234567890abcdef#64).toNat]
    = [0x80, 0xef, 0xffff, 0xcdef] := by decide +kernel
open PTX.Instructions.Cvt in
example : [(convert u32 s32 false 0xffffffff#32).toNat,
    (convert s32 u32 false 0xffffffff#32).toNat,
    (convert s8 u8 false 0x80#8).toNat,
    (convert u64 u64 false 5#64).toNat]
    = [0xffffffff, 0xffffffff, 0x80, 5] := by decide +kernel
-- `.sat`: the number the source is, limited to the range of the destination type.
open PTX.Instructions.Cvt in
example : [(convert u32 u64 true 0x1234567890abcdef#64).toNat,
    (convert u32 s64 true 0xfffffffffffffff0#64).toNat,
    (convert s32 u64 true 0x1234567890abcdef#64).toNat,
    (convert s32 s64 true 0xfffffffffffffff0#64).toNat]
    = [0xffffffff, 0, 0x7fffffff, 0xfffffff0] := by decide +kernel
open PTX.Instructions.Cvt in
example : [(convert u32 s32 true 0xffffffff#32).toNat,
    (convert s32 u32 true 0x8000ff80#32).toNat,
    (convert u16 u64 true 0x1234567890abcdef#64).toNat,
    (convert s16 s64 true 0x1234567890abcdef#64).toNat]
    = [0, 0x7fffffff, 0xffff, 0x7fff] := by decide +kernel
open PTX.Instructions.Cvt in
example : [(convert s8 u32 true 0x8000ff80#32).toNat,
    (convert s8 s32 true 0x8000ff80#32).toNat,
    (convert u8 s16 true 0xfff0#16).toNat,
    (convert s64 u64 true 0xfffffffffffffff0#64).toNat]
    = [0x7f, 0x80, 0, 0x7fffffffffffffff] := by decide +kernel

/-! ### Kernels

One thread, as in `scripts/probes/cvt.py`, under the same names. The registers are `%r`
(`.u32`), `%big` and `%negd` (`.u64`), `%neg` (`.s32`), `%h` (`.u16`) and the vector `%v`
(`.v4 .u32`), in this order. Every kernel begins with

```
0  mov.u64 %big, 0x1234567890abcdef
1  mov.u64 %negd, 0xfffffffffffffff0
2  mov.s32 %neg, -1
3  mov.u16 %h, 0x80f0
4  mov.u32 %r, 0x8000ff80
5  mov.u32 %v.x, 0x11111111
6  mov.u32 %v.y, 0x22222222
7  mov.u32 %v.z, 0x33333333
8  mov.u32 %v.w, 0x44444444
```
-/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u32 "%r", reg u64 "%big", reg u64 "%negd", reg s32 "%neg", reg u16 "%h", vreg 4 "%v"]

def prologue : List Stmt :=
  [ins "mov" ["u64"] [r "%big", n 0x1234567890abcdef],
   ins "mov" ["u64"] [r "%negd", n 0xfffffffffffffff0],
   ins "mov" ["s32"] [r "%neg", neg 1], ins "mov" ["u16"] [r "%h", n 0x80f0],
   ins "mov" ["u32"] [r "%r", n 0x8000ff80],
   ins "mov" ["u32"] [.atom (.ident "%v" (some 0)), n 0x11111111],
   ins "mov" ["u32"] [.atom (.ident "%v" (some 1)), n 0x22222222],
   ins "mov" ["u32"] [.atom (.ident "%v" (some 2)), n 0x33333333],
   ins "mov" ["u32"] [.atom (.ident "%v" (some 3)), n 0x44444444]]

/-- The kernel with this instruction after the prologue, run by one thread: the state, or
why it stopped. -/
def run (i : Stmt) : Option (Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ [i, ret])])).toOption.bind
    fun m => (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m (List.replicate (prologue.length + 1) ⟨0, 0⟩) ⟨M, []⟩

/-- `%r`, `%big` and the vector `%v` (its components from `.w` down to `.x`) at the end. -/
def results (i : Stmt) : Option (List (Option Nat)) :=
  (run i).bind fun r => r.toOption.map fun s =>
    let th := s.machine.thread? ⟨0, 0⟩
    [th.bind fun th => (th.readReg ⟨0, ⟨u32, 1⟩⟩).map BitVec.toNat,
     th.bind fun th => (th.readReg ⟨1, ⟨u64, 1⟩⟩).map BitVec.toNat,
     th.bind fun th => (th.readReg ⟨5, ⟨u32, 4⟩⟩).map BitVec.toNat]

/-- `%r` at the end. -/
def r32 (i : Stmt) : Option Nat := (results i).bind fun l => (l[0]?).join
/-- `%big` at the end. -/
def r64 (i : Stmt) : Option Nat := (results i).bind fun l => (l[1]?).join
/-- `%v` at the end. -/
def rv (i : Stmt) : Option Nat := (results i).bind fun l => (l[2]?).join

def vx (i : Fin 4) : Operand := .atom (.ident "%v" (some i))

/-- The vector as it is after the prologue. -/
def v0 : Nat := 0x44444444333333332222222211111111

-- `r: sat.u32.u64`: the destination is written, and nothing else.
example : results (ins "cvt" ["sat", "u32", "u64"] [r "%r", r "%big"])
    = some [some 0xffffffff, some 0x1234567890abcdef, some v0] := by decide +kernel
-- `r: sat.u32.s64`, `r: sat.s32.u64`, `r: sat.s32.s64`
example : [ins "cvt" ["sat", "u32", "s64"] [r "%r", r "%negd"],
      ins "cvt" ["sat", "s32", "u64"] [r "%r", r "%big"],
      ins "cvt" ["sat", "s32", "s64"] [r "%r", r "%negd"]].map r32
    = [some 0, some 0x7fffffff, some 0xfffffff0] := by decide +kernel
-- `r: sat.u32.s32`, `r: sat.s32.u32`, `r: sat.u16.u64`, `r: sat.s16.s64`, `r: sat.s8.u32`
example : [ins "cvt" ["sat", "u32", "s32"] [r "%r", r "%neg"],
      ins "cvt" ["sat", "s32", "u32"] [r "%r", r "%r"],
      ins "cvt" ["sat", "u16", "u64"] [r "%r", r "%big"],
      ins "cvt" ["sat", "s16", "s64"] [r "%r", r "%big"],
      ins "cvt" ["sat", "s8", "u32"] [r "%r", r "%r"]].map r32
    = [some 0, some 0x7fffffff, some 0xffff, some 0x7fff, some 0x7f] := by decide +kernel
-- `r: s8.s16 wide`: a source register wider than the type is chopped, and the result is
-- extended by its sign to the width of the destination register: `0x8000ff80` as `.s16`
-- is `0xff80`, as `.s8` it is `0x80`, and in 32 bits `0xffffff80`.
example : r32 (ins "cvt" ["s8", "s16"] [r "%r", r "%r"]) = some 0xffffff80 := by
  decide +kernel
-- `d: u64.s32`, `d: s64.u32`, `d: s64.s32` (with `%r` = `0x8000ff80` here)
example : [ins "cvt" ["u64", "s32"] [r "%big", r "%r"],
      ins "cvt" ["s64", "u32"] [r "%big", r "%r"],
      ins "cvt" ["s64", "s32"] [r "%big", r "%r"]].map r64
    = [some 0xffffffff8000ff80, some 0x8000ff80, some 0xffffffff8000ff80] := by decide +kernel
-- `d: s16.s16 wide`, `d: u16.s16 wide` (with `%h` = `0x80f0` here): the extension goes by
-- the destination type.
example : [ins "cvt" ["s16", "s16"] [r "%big", r "%h"],
      ins "cvt" ["u16", "s16"] [r "%big", r "%h"]].map r64
    = [some 0xffffffffffff80f0, some 0x80f0] := by decide +kernel
-- `d: u64.u32 %laneid`, `d: s64.s32 %lanemask_ge`, `d: u64.u8 %lanemask_ge`,
-- `d: u64.u32 %tid.x`: a special register is a source. Thread 0 is lane 0.
example : [ins "cvt" ["u64", "u32"] [r "%big", r "%laneid"],
      ins "cvt" ["s64", "s32"] [r "%big", r "%lanemask_ge"],
      ins "cvt" ["u64", "u8"] [r "%big", r "%lanemask_ge"],
      ins "cvt" ["u64", "u32"] [r "%big", .atom (.ident "%tid" (some 0))]].map r64
    = [some 0, some 0xffffffffffffffff, some 0xff, some 0] := by decide +kernel
-- `v: s8.u8`, `v: u32.u64`, `v: s16.u16`: a component of a vector register as destination.
example : [ins "cvt" ["s8", "u8"] [vx 1, r "%h"], ins "cvt" ["u32", "u64"] [vx 1, r "%big"],
      ins "cvt" ["s16", "u16"] [vx 3, r "%h"]].map rv
    = [some 0x4444444433333333fffffff011111111, some 0x444444443333333390abcdef11111111,
       some 0xffff80f0333333332222222211111111] := by decide +kernel
-- `v: source`: and as source.
example : r64 (ins "cvt" ["u64", "u32"] [r "%big", vx 2]) = some 0x33333333 := by
  decide +kernel
end PTX.Tests.Instructions.Cvt
