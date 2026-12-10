module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `dp4a` (9.7.1.24)

What the decoder of `PTXLean/Instructions/Dp4a.lean` says, with one example for each probe
on `dp4a` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the bytes and of the sum; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/Dp4aVectors.lean`, which
`scripts/probes/dp4a-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Dp4a

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.atype = .btype = { .u32, .s32 }`, `.atype` and then `.btype`, once each. -/

-- dp4a-u32-u32
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- dp4a-u32-s32
example : verdict (ins "dp4a" ["u32", "s32"] [r "%s", r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- dp4a-s32-u32
example : verdict (ins "dp4a" ["s32", "u32"] [r "%s", r "%s", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- dp4a-s32-s32
example : verdict (ins "dp4a" ["s32", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- dp4a-one-type
example : verdict (ins "dp4a" ["u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-no-type
example : verdict (ins "dp4a" [] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-three-types
example : verdict (ins "dp4a" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-b32
example : verdict (ins "dp4a" ["b32", "b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- dp4a-b32-second
example : verdict (ins "dp4a" ["u32", "b32"] [r "%r", r "%r", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-u16
example : verdict (ins "dp4a" ["u16", "u16"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-u8
example : verdict (ins "dp4a" ["u8", "u8"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-s64
example : verdict (ins "dp4a" ["s64", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- dp4a-f32
example : verdict (ins "dp4a" ["f32", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- dp4a-sat
example : verdict (ins "dp4a" ["u32", "u32", "sat"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-sat-first
example : verdict (ins "dp4a" ["sat", "s32", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- dp4a-lo
example : verdict (ins "dp4a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel

/-! ### Operands

Registers of 32 bits of an integer or bit-size type (5.2.1), components of vector registers
of such a type, and integer constants, in every place whatever the two types. -/

-- dp4a-bits-registers
example : verdict (ins "dp4a" ["u32", "u32"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- dp4a-signed-registers
example : verdict (ins "dp4a" ["u32", "u32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- dp4a-unsigned-registers
example : verdict (ins "dp4a" ["s32", "s32"] [r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- dp4a-mixed-registers
example : verdict (ins "dp4a" ["u32", "s32"] [r "%r", r "%br", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- dp4a-wide-destination
example : verdict (ins "dp4a" ["u32", "u32"] [r "%d", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-wide-a
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%d", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-wide-c
example : verdict (ins "dp4a" ["s32", "s32"] [r "%s", r "%s", r "%s", r "%bd"])
    = .invalid := by decide +kernel
-- dp4a-narrow-source
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%h", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-narrow-signed
example : verdict (ins "dp4a" ["s32", "s32"] [r "%s", r "%s", r "%sh", r "%s"])
    = .invalid := by decide +kernel
-- dp4a-float-register
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-float-destination
example : verdict (ins "dp4a" ["u32", "u32"] [r "%f", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-float-c
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- dp4a-predicate-source
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%p", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-half-pair-register: STRICTER
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%hx", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-constants
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", n 1, n 2, n 3])
    = .accepted := by decide +kernel
-- dp4a-negative-constants
example : verdict (ins "dp4a" ["s32", "s32"] [r "%s", neg 1, neg 128, neg 5])
    = .accepted := by decide +kernel
-- dp4a-negative-c-u32
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", neg 1])
    = .accepted := by decide +kernel
-- dp4a-constant-beyond-32
example : verdict (ins "dp4a" ["u32", "s32"] [r "%r", n 8589934591, r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- dp4a-warp-size
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", .const .warpSize])
    = .accepted := by decide +kernel
-- dp4a-float-constant
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", dec 1.5, r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-single-constant
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- dp4a-component-operands
example : verdict (ins "dp4a" ["u32", "u32"] [sel "%v" 0, sel "%v" 1, sel "%v" 2, sel "%v" 3])
    = .accepted := by decide +kernel
-- dp4a-component-v2
example : verdict (ins "dp4a" ["s32", "u32"] [sel "%w" 0, sel "%w" 1, r "%r", sel "%vb" 0])
    = .accepted := by decide +kernel
-- dp4a-component-wide
example : verdict (ins "dp4a" ["u32", "u32"] [sel "%vd" 0, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-bucket
example : verdict (ins "dp4a" ["u32", "u32"] [.atom .bucket, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-special-register
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "%laneid"])
    = .invalid := by decide +kernel
-- dp4a-not-predicate
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", .atom (.not "%p"), r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-three-operands
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- dp4a-five-operands
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-vector-register
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%w", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-address-operand
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-variable
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "g"])
    = .invalid := by decide +kernel
-- dp4a-variable-offset: STRICTER
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- dp4a-function: STRICTER
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", r "inc", r "%r"])
    = .invalid := by decide +kernel
-- dp4a-kernel: STRICTER
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "k", r "%r2", r "%r"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- dp4a-guard
example : verdict (ins "dp4a" ["u32", "u32"] [r "%r", r "%r", n 3, r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- dp4a-guard-negated
example : verdict (ins "dp4a" ["s32", "s32"] [r "%s", r "%s", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- dp4a-guard-component-source
example : verdict (ins "dp4a" ["u32", "s32"] [r "%r", sel "%v" 1, r "%r", sel "%vb" 0] (gd "%p"))
    = .accepted := by decide +kernel
-- dp4a-guard-component: DEVICE: D1
example : verdict (ins "dp4a" ["u32", "u32"] [sel "%w" 1, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- dp4a-guard-first-component: DEVICE: D1
example : verdict (ins "dp4a" ["s32", "u32"] [sel "%w" 0, r "%s", r "%r", r "%s"] (gd "%p" true))
    = .undefined := by decide +kernel
-- dp4a-guard-not-ptx
example : verdict (ins "dp4a" ["u32", "u32"] [sel "%w" 1, r "%f", r "%r2", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### The type of `c` and of `d`

"Operand c has type .u32 if both .atype and .btype are .u32 else operand c has type .s32";
`d = c;` gives `d` the same. -/

open PTX.Instructions in
example : [DotProduct.accType .u32 .u32, DotProduct.accType .u32 .s32,
    DotProduct.accType .s32 .u32, DotProduct.accType .s32 .s32] = [u32, s32, s32, s32] := by
  decide +kernel

/-! ### The bytes

"Extract 4 bytes from a 32bit input and sign or zero extend based on input type": byte 0 the
lowest, zero-extended for `.u32`, sign-extended for `.s32`. -/

open PTX.Instructions in
example : (DotProduct.lanes .u32 8 4 (0x807F01FF : BitVec 32),
    DotProduct.lanes .s32 8 4 (0x807F01FF : BitVec 32))
    = ([255, 1, 127, 128], [-1, 1, 127, -128]) := by decide +kernel

/-! ### What the forms compute

`d = c + Va[0]*Vb[0] + ... + Va[3]*Vb[3]`, modulo `2^32`. -/

/-- `dp4a.ta.tb` of `a`, `b`, `c`, as a number. -/
def dp (ta tb : DataType) (a b c : Nat) : Nat :=
  (PTX.Instructions.Dp4a.value ta tb (n := 32) (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat 32 c)).toNat

-- The examples of the section: `dp4a.u32.u32 d0, a0, b0, c0;` and
-- `dp4a.u32.s32 d1, a1, b1, c1;`: 1*5 + 2*6 + 3*7 + 4*8 = 70, and with the bytes of `b`
-- -5, -6, -7, -8 as `.s32`, -70.
example : (dp u32 u32 0x04030201 0x08070605 100, dp u32 s32 0x04030201 0xF8F9FAFB 100)
    = (170, 30) := by decide +kernel

-- The same bytes, read by each type: `0x80` is 128 for `.u32` and -128 for `.s32`.
example : (dp u32 u32 0x80808080 0x80808080 0, dp s32 s32 0x80808080 0x80808080 0,
    dp u32 s32 0x80808080 0x80808080 0, dp s32 u32 0x80808080 0x80808080 0)
    = (0x10000, 0x10000, 0xFFFF0000, 0xFFFF0000) := by decide +kernel

-- Each type reads its own source: `a` of `.u32` and `b` of `.s32`, and the other way round.
example : (dp u32 s32 0xFFFFFFFF 0x80808080 0, dp s32 u32 0x80808080 0xFFFFFFFF 0,
    dp s32 u32 0xFFFFFFFF 0x80808080 0, dp u32 s32 0x80808080 0xFFFFFFFF 0)
    = (0xFFFE0200, 0xFFFE0200, 0xFFFFFE00, 0xFFFFFE00) := by decide +kernel

-- The sum wraps modulo 2^32, up and down, from `c` as an unsigned and as a signed number:
-- 0xffffffff + 4 * 255 * 255; 0x7fffffff + 4 * 128 * 128; 0x80000000 - 4 * 127 * 128;
-- 0 - 4 * 255 * 128.
example : (dp u32 u32 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF, dp s32 s32 0x80808080 0x80808080 0x7FFFFFFF,
    dp s32 s32 0x7F7F7F7F 0x80808080 0x80000000, dp u32 s32 0xFFFFFFFF 0x80808080 0)
    = (0x3F803, 0x8000FFFF, 0x7FFF0200, 0xFFFE0200) := by decide +kernel

-- One byte in each lane: lane `i` of `a` meets lane `i` of `b` and no other.
example : (dp u32 u32 0x000000FF 0xFF000000 7, dp u32 u32 0x0000FF00 0x0000FF00 7,
    dp s32 s32 0x00FF0000 0x00FF0000 7, dp s32 s32 0xFF000000 0x01000000 7)
    = (7, 7 + 0xFE01, 8, 6) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0x80808080
1  mov.s32 %b, 0x7fffffff
2  dp4a.s32.s32 %c, %a, %a, %b          // 0x7fffffff + 4 * (-128) * (-128): 0x8000ffff
3  dp4a.u32.u32 %d, %a, %a, 0           // 4 * 128 * 128: 0x10000
4  dp4a.u32.s32 %e, %a, -1, %b          // 0x7fffffff + 4 * 128 * (-1): 0x7ffffdff
5  dp4a.s32.u32 %b, %a, 0x01020304, %b  // the destination is c: 0x7fffffff - 128 * 10
6  setp.eq.u32 %q, %b, 0                // false
7  @%q dp4a.u32.u32 %b, %a, %a, %a      // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg s32 "%c", reg u32 "%d", reg b32 "%e", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0x80808080], ins "mov" ["s32"] [r "%b", n 0x7fffffff],
   ins "dp4a" ["s32", "s32"] [r "%c", r "%a", r "%a", r "%b"],
   ins "dp4a" ["u32", "u32"] [r "%d", r "%a", r "%a", n 0],
   ins "dp4a" ["u32", "s32"] [r "%e", r "%a", neg 1, r "%b"],
   ins "dp4a" ["s32", "u32"] [r "%b", r "%a", n 0x01020304, r "%b"],
   ins "setp" ["eq", "u32"] [r "%q", r "%b", n 0],
   ins "dp4a" ["u32", "u32"] [r "%b", r "%a", r "%a", r "%a"] (gd "%q")]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 4 (`%a` to `%e`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 5).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[u32, s32, s32, u32, b32].getD k u32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0x80808080, some 0x7ffffaff, some 0x8000ffff, some 0x10000,
    some 0x7ffffdff] := by
  decide +kernel

end PTX.Tests.Instructions.Dp4a
