module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `dp2a` (9.7.1.25)

What the decoder of `PTXLean/Instructions/Dp2a.lean` says, with one example for each probe
on `dp2a` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the halves, of the bytes and of the sum; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/Dp2aVectors.lean`, which
`scripts/probes/dp2a-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Dp2a

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Modes and types

`.mode = { .lo, .hi }` and then `.atype = .btype = { .u32, .s32 }`, once each. -/

-- dp2a-lo-u32-u32
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- dp2a-lo-u32-s32
example : verdict (ins "dp2a" ["lo", "u32", "s32"] [r "%s", r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- dp2a-lo-s32-u32
example : verdict (ins "dp2a" ["lo", "s32", "u32"] [r "%s", r "%s", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- dp2a-lo-s32-s32
example : verdict (ins "dp2a" ["lo", "s32", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- dp2a-hi-u32-u32
example : verdict (ins "dp2a" ["hi", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- dp2a-hi-u32-s32
example : verdict (ins "dp2a" ["hi", "u32", "s32"] [r "%s", r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- dp2a-hi-s32-u32
example : verdict (ins "dp2a" ["hi", "s32", "u32"] [r "%s", r "%s", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- dp2a-hi-s32-s32
example : verdict (ins "dp2a" ["hi", "s32", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- dp2a-no-mode
example : verdict (ins "dp2a" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-mode-last
example : verdict (ins "dp2a" ["u32", "u32", "lo"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-mode-between
example : verdict (ins "dp2a" ["u32", "hi", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-two-modes
example : verdict (ins "dp2a" ["lo", "hi", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-mode-twice
example : verdict (ins "dp2a" ["lo", "lo", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-mode-only
example : verdict (ins "dp2a" ["lo"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-one-type
example : verdict (ins "dp2a" ["lo", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-three-types
example : verdict (ins "dp2a" ["hi", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-other-mode
example : verdict (ins "dp2a" ["mid", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-upper-case-mode
example : verdict (ins "dp2a" ["LO", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-b32
example : verdict (ins "dp2a" ["lo", "b32", "b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- dp2a-b32-second
example : verdict (ins "dp2a" ["hi", "u32", "b32"] [r "%r", r "%r", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-u16
example : verdict (ins "dp2a" ["lo", "u16", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-u16-u8
example : verdict (ins "dp2a" ["lo", "u16", "u8"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-s64
example : verdict (ins "dp2a" ["hi", "s64", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- dp2a-sat
example : verdict (ins "dp2a" ["lo", "u32", "u32", "sat"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-sat-first
example : verdict (ins "dp2a" ["sat", "lo", "s32", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel

/-! ### Operands

Registers of 32 bits of an integer or bit-size type (5.2.1), components of vector registers
of such a type, and integer constants, in every place whatever the two types. -/

-- dp2a-bits-registers
example : verdict (ins "dp2a" ["hi", "u32", "u32"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- dp2a-signed-registers
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- dp2a-unsigned-registers
example : verdict (ins "dp2a" ["hi", "s32", "s32"] [r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- dp2a-mixed-registers
example : verdict (ins "dp2a" ["hi", "u32", "s32"] [r "%r", r "%br", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- dp2a-wide-destination
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%d", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-wide-a
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%d", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-wide-c
example : verdict (ins "dp2a" ["hi", "s32", "s32"] [r "%s", r "%s", r "%s", r "%bd"])
    = .invalid := by decide +kernel
-- dp2a-narrow-source
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%h", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-narrow-signed
example : verdict (ins "dp2a" ["lo", "s32", "s32"] [r "%s", r "%s", r "%sh", r "%s"])
    = .invalid := by decide +kernel
-- dp2a-float-register
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-float-destination
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%f", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-float-c
example : verdict (ins "dp2a" ["hi", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- dp2a-predicate-source
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%p", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-half-pair-register: STRICTER
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%hx", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-constants
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", n 1, n 2, n 3])
    = .accepted := by decide +kernel
-- dp2a-negative-constants
example : verdict (ins "dp2a" ["hi", "s32", "s32"] [r "%s", neg 1, neg 128, neg 5])
    = .accepted := by decide +kernel
-- dp2a-negative-c-u32
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", neg 1])
    = .accepted := by decide +kernel
-- dp2a-constant-beyond-32
example : verdict (ins "dp2a" ["lo", "u32", "s32"] [r "%r", n 8589934591, r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- dp2a-warp-size
example : verdict (ins "dp2a" ["hi", "u32", "u32"] [r "%r", r "%r", r "%r2", .const .warpSize])
    = .accepted := by decide +kernel
-- dp2a-float-constant
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", dec 1.5, r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-single-constant
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- dp2a-component-operands
example : verdict (ins "dp2a" ["hi", "u32", "u32"] [sel "%v" 0, sel "%v" 1, sel "%v" 2, sel "%v" 3])
    = .accepted := by decide +kernel
-- dp2a-component-v2
example : verdict (ins "dp2a" ["lo", "s32", "u32"] [sel "%w" 0, sel "%w" 1, r "%r", sel "%vb" 0])
    = .accepted := by decide +kernel
-- dp2a-component-wide
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [sel "%vd" 0, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-bucket
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [.atom .bucket, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-special-register
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%laneid"])
    = .invalid := by decide +kernel
-- dp2a-not-predicate
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", .atom (.not "%p"), r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-three-operands
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- dp2a-five-operands
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-vector-register
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%w", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-address-operand
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-variable
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", r "g"])
    = .invalid := by decide +kernel
-- dp2a-variable-offset: STRICTER
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- dp2a-function: STRICTER
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", r "inc", r "%r"])
    = .invalid := by decide +kernel
-- dp2a-kernel: STRICTER
example : verdict (ins "dp2a" ["hi", "u32", "u32"] [r "%r", r "k", r "%r2", r "%r"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- dp2a-guard
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [r "%r", r "%r", n 3, r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- dp2a-guard-negated
example : verdict (ins "dp2a" ["hi", "s32", "s32"] [r "%s", r "%s", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- dp2a-guard-component-source
example : verdict (ins "dp2a" ["hi", "u32", "s32"] [r "%r", sel "%v" 1, r "%r", sel "%vb" 0] (gd "%p"))
    = .accepted := by decide +kernel
-- dp2a-guard-component: DEVICE: D1
example : verdict (ins "dp2a" ["hi", "u32", "u32"] [sel "%w" 1, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- dp2a-guard-first-component: DEVICE: D1
example : verdict (ins "dp2a" ["lo", "s32", "u32"] [sel "%w" 0, r "%s", r "%r", r "%s"] (gd "%p" true))
    = .undefined := by decide +kernel
-- dp2a-guard-not-ptx
example : verdict (ins "dp2a" ["lo", "u32", "u32"] [sel "%w" 1, r "%f", r "%r2", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
/-! ### The halves of `a` and the bytes of `b`

"Operand a holds two 16-bits inputs in packed form and operand b holds 4 byte inputs in
packed form": half 0 and byte 0 the lowest, each zero-extended for `.u32` and sign-extended
for `.s32`. `b_select = (.mode == .lo) ? 0 : 2;`: `.lo` picks bytes 0 and 1, `.hi` bytes 2
and 3. -/

open PTX.Instructions in
example : (DotProduct.lanes .u32 16 2 (0x80017FFF : BitVec 32),
    DotProduct.lanes .s32 16 2 (0x80017FFF : BitVec 32))
    = ([32767, 32769], [32767, -32767]) := by decide +kernel

open PTX.Instructions in
example : (Dp2a.pick .lo [1, 2, 3, 4], Dp2a.pick .hi [1, 2, 3, 4], Dp2a.bSelect .lo,
    Dp2a.bSelect .hi) = ([1, 2], [3, 4], 0, 2) := by decide +kernel

/-! ### What the forms compute

`d = c + Va[0]*Vb[b_select] + Va[1]*Vb[b_select + 1]`, modulo `2^32`. -/

/-- `dp2a.mode.ta.tb` of `a`, `b`, `c`, as a number. -/
def dp (m : PTX.Instructions.Dp2a.Mode) (ta tb : DataType) (a b c : Nat) : Nat :=
  (PTX.Instructions.Dp2a.value m ta tb (n := 32) (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat 32 c)).toNat

-- The examples of the section, `dp2a.lo.u32.u32 d0, a0, b0, c0;` and
-- `dp2a.hi.u32.s32 d1, a1, b1, c1;`, with the halves 1 and 2 as `a`: 1*5 + 2*6 = 17 from the
-- lower half of `b`, and 1*(-7) + 2*(-8) = -23 from the upper half of the bytes -5 to -8.
example : (dp .lo u32 u32 0x00020001 0x08070605 100, dp .hi u32 s32 0x00020001 0xF8F9FAFB 100)
    = (117, 77) := by decide +kernel

-- The same halves and bytes, read by each type: `0x8000` is 32768 for `.u32` and -32768 for
-- `.s32`, `0x80` is 128 and -128.
example : (dp .lo u32 u32 0x80008000 0x80808080 0, dp .lo s32 s32 0x80008000 0x80808080 0,
    dp .lo u32 s32 0x80008000 0x80808080 0, dp .lo s32 u32 0x80008000 0x80808080 0)
    = (0x800000, 0x800000, 0xFF800000, 0xFF800000) := by decide +kernel

-- Which half of `a` meets which byte of `b`: the lower half meets byte 0 (`.lo`) or byte 2
-- (`.hi`), the upper half byte 1 or byte 3.
example : (dp .lo u32 u32 0x00000001 0x04030201 0, dp .hi u32 u32 0x00000001 0x04030201 0,
    dp .lo u32 u32 0x00010000 0x04030201 0, dp .hi u32 u32 0x00010000 0x04030201 0)
    = (1, 3, 2, 4) := by decide +kernel

-- The half of `b` the mode does not pick is not read.
example : (dp .lo u32 u32 0xFFFFFFFF 0xFFFF0000 5, dp .hi s32 s32 0xFFFFFFFF 0x0000FFFF 5)
    = (5, 5) := by decide +kernel

-- The sum wraps modulo 2^32, up and down, from `c` as an unsigned and as a signed number:
-- 0xffffffff + 2 * 65535 * 255; 0x7fffffff + 2 * (-32768) * (-128);
-- 0x80000000 + 2 * 32767 * (-128); 0 + 2 * 65535 * (-128).
example : (dp .lo u32 u32 0xFFFFFFFF 0x0000FFFF 0xFFFFFFFF,
    dp .hi u32 u32 0xFFFFFFFF 0xFFFF0000 0xFFFFFFFF,
    dp .lo s32 s32 0x80008000 0x00008080 0x7FFFFFFF,
    dp .hi s32 s32 0x7FFF7FFF 0x80800000 0x80000000, dp .lo u32 s32 0xFFFFFFFF 0x00008080 0)
    = (0x1FDFE01, 0x1FDFE01, 0x807FFFFF, 0x7F800100, 0xFF000100) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0x80008000
1  mov.s32 %b, 0x7fffffff
2  dp2a.lo.s32.s32 %c, %a, 0x8080, %b       // 0x7fffffff + 2 * (-32768) * (-128): 0x807fffff
3  dp2a.hi.u32.u32 %d, %a, 0x01020000, 0    // 32768 * 2 + 32768 * 1: 0x18000
4  dp2a.hi.u32.s32 %e, %a, -1, %b          // 0x7fffffff + 2 * 32768 * (-1): 0x7ffeffff
5  dp2a.lo.s32.u32 %b, %a, 0x01020304, %b  // the destination is c: 0x7fffffff - 32768 * 7
6  setp.eq.u32 %q, %b, 0                   // false
7  @%q dp2a.lo.u32.u32 %b, %a, %a, %a      // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg s32 "%c", reg u32 "%d", reg b32 "%e", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0x80008000], ins "mov" ["s32"] [r "%b", n 0x7fffffff],
   ins "dp2a" ["lo", "s32", "s32"] [r "%c", r "%a", n 0x8080, r "%b"],
   ins "dp2a" ["hi", "u32", "u32"] [r "%d", r "%a", n 0x01020000, n 0],
   ins "dp2a" ["hi", "u32", "s32"] [r "%e", r "%a", neg 1, r "%b"],
   ins "dp2a" ["lo", "s32", "u32"] [r "%b", r "%a", n 0x01020304, r "%b"],
   ins "setp" ["eq", "u32"] [r "%q", r "%b", n 0],
   ins "dp2a" ["lo", "u32", "u32"] [r "%b", r "%a", r "%a", r "%a"] (gd "%q")]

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

example : results = some [some 0x80008000, some 0x7ffc7fff, some 0x807fffff, some 0x18000,
    some 0x7ffeffff] := by
  decide +kernel

end PTX.Tests.Instructions.Dp2a
