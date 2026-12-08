module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `clz` (9.7.1.16)

What the decoder of `PTXLean/Instructions/Clz.lean` says, with one example for each probe
on `clz` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, and that
the loop of the semantics block as it is written gives the same; when they are there; and
a kernel, stepped.

What the device gives for the forms, at every position of the highest set bit, is in
`Tests/Instructions/ClzVectors.lean`, which `scripts/probes/clz-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Clz

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .b32, .b64 }`, one modifier: the type. -/

-- clz-b32: the example of the section, `clz.b32 d, a;`
example : verdict (ins "clz" ["b32"] [r "%r", r "%r2"]) = .accepted := by decide +kernel
-- clz-b64: the example of the section, `clz.b64 cnt, X;  // cnt is .u32`
example : verdict (ins "clz" ["b64"] [r "%r", r "%d"]) = .accepted := by decide +kernel
-- clz-u32
example : verdict (ins "clz" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-s32
example : verdict (ins "clz" ["s32"] [r "%r", r "%s"]) = .invalid := by decide +kernel
-- clz-u64
example : verdict (ins "clz" ["u64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- clz-s64
example : verdict (ins "clz" ["s64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- clz-b16
example : verdict (ins "clz" ["b16"] [r "%r", r "%bh"]) = .invalid := by decide +kernel
-- clz-b16-16
example : verdict (ins "clz" ["b16"] [r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- clz-b8
example : verdict (ins "clz" ["b8"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- clz-b128
example : verdict (ins "clz" ["b128"] [r "%r", r "%q"]) = .invalid := by decide +kernel
-- clz-pred
example : verdict (ins "clz" ["pred"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- clz-f32
example : verdict (ins "clz" ["f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- clz-f64
example : verdict (ins "clz" ["f64"] [r "%r", r "%fd"]) = .invalid := by decide +kernel
-- clz-no-type
example : verdict (ins "clz" [] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-type-twice
example : verdict (ins "clz" ["b32", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-two-types
example : verdict (ins "clz" ["b32", "b64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- clz-type-and-pred
example : verdict (ins "clz" ["b32", "pred"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-pred-and-type
example : verdict (ins "clz" ["pred", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-sat
example : verdict (ins "clz" ["sat", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-ftz
example : verdict (ins "clz" ["ftz", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-rounded
example : verdict (ins "clz" ["rn", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-cc
example : verdict (ins "clz" ["cc", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-wide
example : verdict (ins "clz" ["wide", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-hi
example : verdict (ins "clz" ["hi", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-sat-after
example : verdict (ins "clz" ["b32", "sat"] [r "%r", r "%r"]) = .invalid := by decide +kernel
/-! ### Operands

"Operand a has the instruction type, and destination d has type .u32": `a` is a register of a type compatible with the type of the instruction (5.2.1: every fundamental type of its size, floating-point ones among them), and `d` a register of a type compatible with `.u32`, with `.b64` as with `.b32`. -/

-- clz-same-register
example : verdict (ins "clz" ["b32"] [r "%r", r "%r"]) = .accepted := by decide +kernel
-- clz-signed-destination
example : verdict (ins "clz" ["b32"] [r "%s", r "%r"]) = .accepted := by decide +kernel
-- clz-bits-destination
example : verdict (ins "clz" ["b32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- clz-b64-signed-destination
example : verdict (ins "clz" ["b64"] [r "%s", r "%d"]) = .accepted := by decide +kernel
-- clz-b64-bits-destination
example : verdict (ins "clz" ["b64"] [r "%br", r "%bd"]) = .accepted := by decide +kernel
-- clz-b64-wide-destination: the destination is `.u32` with `.b64` too
example : verdict (ins "clz" ["b64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- clz-b64-bits64-destination
example : verdict (ins "clz" ["b64"] [r "%bd", r "%d"]) = .invalid := by decide +kernel
-- clz-wide-destination
example : verdict (ins "clz" ["b32"] [r "%d", r "%r"]) = .invalid := by decide +kernel
-- clz-16-destination
example : verdict (ins "clz" ["b32"] [r "%h", r "%r"]) = .invalid := by decide +kernel
-- clz-b64-16-destination
example : verdict (ins "clz" ["b64"] [r "%sh", r "%d"]) = .invalid := by decide +kernel
-- clz-float-destination
example : verdict (ins "clz" ["b32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- clz-b64-float-destination
example : verdict (ins "clz" ["b64"] [r "%f", r "%d"]) = .invalid := by decide +kernel
-- clz-b64-double-destination
example : verdict (ins "clz" ["b64"] [r "%fd", r "%d"]) = .invalid := by decide +kernel
-- clz-predicate-destination
example : verdict (ins "clz" ["b32"] [r "%p", r "%r"]) = .invalid := by decide +kernel
-- clz-half-pair-destination
example : verdict (ins "clz" ["b32"] [r "%hx", r "%r"]) = .invalid := by decide +kernel
-- clz-signed-source
example : verdict (ins "clz" ["b32"] [r "%r", r "%s"]) = .accepted := by decide +kernel
-- clz-bits-source
example : verdict (ins "clz" ["b64"] [r "%r", r "%bd"]) = .accepted := by decide +kernel
-- clz-float-source: a register of a floating-point type of the size: its bits are counted (`scripts/probes/clz.py`)
example : verdict (ins "clz" ["b32"] [r "%r", r "%f"]) = .accepted := by decide +kernel
-- clz-double-source
example : verdict (ins "clz" ["b64"] [r "%s", r "%fd"]) = .accepted := by decide +kernel
-- clz-16-source
example : verdict (ins "clz" ["b32"] [r "%r", r "%h"]) = .invalid := by decide +kernel
-- clz-64-source
example : verdict (ins "clz" ["b32"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- clz-b64-32-source
example : verdict (ins "clz" ["b64"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- clz-b64-double-pair
example : verdict (ins "clz" ["b64"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- clz-half-source
example : verdict (ins "clz" ["b32"] [r "%r", r "%fh"]) = .invalid := by decide +kernel
-- clz-b128-source
example : verdict (ins "clz" ["b64"] [r "%r", r "%q"]) = .invalid := by decide +kernel
-- clz-predicate-source
example : verdict (ins "clz" ["b32"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- clz-not-predicate
example : verdict (ins "clz" ["b32"] [r "%r", .atom (.not "%p")]) = .invalid := by decide +kernel
-- clz-half-pair-source: a register of type `.f16x2`, which is compatible with `.b32` (`DataType.compatible`): its bits are counted (`scripts/probes/clz.py`)
example : verdict (ins "clz" ["b32"] [r "%r", r "%hx"]) = .accepted := by decide +kernel
-- clz-constant
example : verdict (ins "clz" ["b32"] [r "%r", n 5]) = .accepted := by decide +kernel
-- clz-negative-constant: the low 32 bits: `0xffffffff`, no leading zero
example : verdict (ins "clz" ["b32"] [r "%r", neg 1]) = .accepted := by decide +kernel
-- clz-constant-too-big: a constant is cut to the type: 0, and 32 leading zeros
example : verdict (ins "clz" ["b32"] [r "%r", n 0x100000000]) = .accepted := by decide +kernel
-- clz-b64-constant
example : verdict (ins "clz" ["b64"] [r "%r", n 0xffffffffffffffff])
    = .accepted := by decide +kernel
-- clz-b64-negative-constant
example : verdict (ins "clz" ["b64"] [r "%r", neg 1]) = .accepted := by decide +kernel
-- clz-constant-expression
example : verdict (ins "clz" ["b32"] [r "%r", .const (.bin .add (.int 1) (.int 2))])
    = .accepted := by decide +kernel
-- clz-warp-size
example : verdict (ins "clz" ["b32"] [r "%r", .const .warpSize]) = .accepted := by decide +kernel
-- clz-single-constant: the bits of a floating-point constant of the size, for a bit-size type (`Const.toBits?`)
example : verdict (ins "clz" ["b32"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- clz-double-constant
example : verdict (ins "clz" ["b64"] [r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .accepted := by decide +kernel
-- clz-double-constant-32
example : verdict (ins "clz" ["b32"] [r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- clz-single-constant-64
example : verdict (ins "clz" ["b64"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- clz-decimal-constant
example : verdict (ins "clz" ["b32"] [r "%r", dec 1.5]) = .invalid := by decide +kernel
-- clz-b64-decimal-constant: a decimal constant is a double (4.5.2): with `.b64` its bits are counted, 2 for 1.5 (`scripts/probes/clz.py`)
example : verdict (ins "clz" ["b64"] [r "%r", dec 1.5]) = .accepted := by decide +kernel
-- clz-b64-negative-decimal-constant
example : verdict (ins "clz" ["b64"] [r "%r", .const (.un .neg (.float 2.5))])
    = .accepted := by decide +kernel
-- clz-b64-decimal-exponent
example : verdict (ins "clz" ["b64"] [r "%r", dec 1000]) = .accepted := by decide +kernel
-- clz-component-source
example : verdict (ins "clz" ["b32"] [r "%r", sel "%v" 0]) = .accepted := by decide +kernel
-- clz-b64-component-source
example : verdict (ins "clz" ["b64"] [r "%r", sel "%vd" 1]) = .accepted := by decide +kernel
-- clz-component-destination
example : verdict (ins "clz" ["b32"] [sel "%v" 1, sel "%v" 0]) = .accepted := by decide +kernel
-- clz-b64-component-destination
example : verdict (ins "clz" ["b64"] [sel "%v" 1, sel "%vd" 0]) = .accepted := by decide +kernel
-- clz-bits-component-destination
example : verdict (ins "clz" ["b32"] [sel "%vb" 1, r "%r"]) = .accepted := by decide +kernel
-- clz-b64-wide-component-destination
example : verdict (ins "clz" ["b64"] [sel "%vd" 0, r "%d"]) = .invalid := by decide +kernel
-- clz-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'clz'"
example : verdict (ins "clz" ["b32"] [.atom .bucket, r "%r"]) = .invalid := by decide +kernel
-- clz-special-register
example : verdict (ins "clz" ["b32"] [r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- clz-vector-register
example : verdict (ins "clz" ["b32"] [r "%w", r "%r"]) = .invalid := by decide +kernel
-- clz-vector-register-source
example : verdict (ins "clz" ["b32"] [r "%r", r "%w"]) = .invalid := by decide +kernel
-- clz-address-operand
example : verdict (ins "clz" ["b32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- clz-vector-operand
example : verdict (ins "clz" ["b32"] [r "%r", .braces [.ident "%r"]])
    = .invalid := by decide +kernel
-- clz-variable
example : verdict (ins "clz" ["b64"] [r "%r", r "g"]) = .invalid := by decide +kernel
-- clz-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "clz" ["b64"] [r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- clz-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "clz" ["b64"] [r "%r", r "inc"]) = .invalid := by decide +kernel
-- clz-function-32: STRICTER
example : verdict (ins "clz" ["b32"] [r "%r", r "inc"]) = .invalid := by decide +kernel
-- clz-kernel: STRICTER
example : verdict (ins "clz" ["b64"] [r "%r", r "k"]) = .invalid := by decide +kernel
-- clz-one-operand
example : verdict (ins "clz" ["b32"] [r "%r"]) = .invalid := by decide +kernel
-- clz-three-operands
example : verdict (ins "clz" ["b32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
/-! ### Guards, and writes to a component of a vector register -/

-- clz-guard
example : verdict (ins "clz" ["b32"] [r "%r", r "%r2"] (gd "%p")) = .accepted := by decide +kernel
-- clz-guard-negated
example : verdict (ins "clz" ["b64"] [r "%s", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- clz-guard-same-register
example : verdict (ins "clz" ["b32"] [r "%r", r "%r"] (gd "%p")) = .accepted := by decide +kernel
-- clz-guard-component-source
example : verdict (ins "clz" ["b32"] [r "%r", sel "%v" 0] (gd "%p"))
    = .accepted := by decide +kernel
-- clz-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/clz.py`).
example : verdict (ins "clz" ["b32"] [sel "%v" 1, r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- clz-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "clz" ["b32"] [sel "%v" 0, r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- clz-guard-b64-component: DEVICE: D1
example : verdict (ins "clz" ["b64"] [sel "%v" 1, r "%d"] (gd "%p" true))
    = .undefined := by decide +kernel
-- clz-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "clz" ["b32"] [sel "%v" 1, r "%h"] (gd "%p")) = .invalid := by decide +kernel

/-! ### What the forms compute

"Count the number of leading zeros in a starting with the most-significant bit": 0 to 32
for `.b32`, 0 to 64 for `.b64`, so zero gives the width. The count is `Clz.count`
(`BitVec.clz`); `Clz.block` is the loop of the semantics block as it is written, and the
two agree on every value here. -/

open PTX.Instructions in
/-- The result of `clz.t` for a value. -/
def value (t : DataType) (x : BitVec t.width) : Nat := (PTX.Instructions.Clz.value t x).toNat

open PTX.Instructions in
-- The highest set bit at every position, with the bits below it clear and set: the count
-- is the number of positions above it, and the block has the same.
example : ((List.range 32).all fun p =>
      value b32 (BitVec.ofNat 32 (2 ^ p)) == 31 - p &&
      value b32 (BitVec.ofNat 32 (2 ^ (p + 1) - 1)) == 31 - p &&
      PTX.Instructions.Clz.block (BitVec.ofNat 32 (2 ^ p)) == 31 - p &&
      PTX.Instructions.Clz.block (BitVec.ofNat 32 (2 ^ (p + 1) - 1)) == 31 - p) = true := by decide +kernel
open PTX.Instructions in
example : ((List.range 64).all fun p =>
      value b64 (BitVec.ofNat 64 (2 ^ p)) == 63 - p &&
      value b64 (BitVec.ofNat 64 (2 ^ (p + 1) - 1)) == 63 - p &&
      PTX.Instructions.Clz.block (BitVec.ofNat 64 (2 ^ p)) == 63 - p &&
      PTX.Instructions.Clz.block (BitVec.ofNat 64 (2 ^ (p + 1) - 1)) == 63 - p) = true := by decide +kernel
open PTX.Instructions in
-- Zero: the width, "between 0 and 32 [64], inclusively".
example : (value b32 0, value b64 0, PTX.Instructions.Clz.block (0 : BitVec 32), PTX.Instructions.Clz.block (0 : BitVec 64))
    = (32, 64, 32, 64) := by decide +kernel
-- Patterns of bits.
example : (value b32 0xcafef00d, value b32 0x0000ffff, value b32 0x00f00000,
    value b64 0x00000000f0000000, value b64 0x0123456789abcdef, value b64 0xffffffffffffffff)
    = (0, 16, 8, 32, 7, 0) := by decide +kernel
-- The result is the count as a `.u32`, whatever the type: 64 fits.
example : ((PTX.Instructions.Clz.value b64 (0 : BitVec 64)).toNat,
    PTX.Instructions.Clz.dstType.width) = (64, 32) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 2.0", "requires `sm_20` or higher": a form names its type and
the feature `clz`, which the feature table has as the section says. Every version and target
in the range of the project (PTX 7.0 to 9.5) has it, so the row decides nothing there; a
module of an older version or target is checked against it too. `scripts/probes/clz.py`
asks `ptxas` the two forms at eight pairs of version and target from PTX 7.0 and `sm_75`,
and it takes each. -/

open PTX.Instructions in
example : (PTX.Instructions.Clz.features ⟨b32, .bucket, .bucket⟩, PTX.Instructions.Clz.features ⟨b64, .bucket, .bucket⟩)
    = ([⟨".b32"⟩, ⟨"clz"⟩], [⟨".b64"⟩, ⟨"clz"⟩]) := by decide +kernel
open PTX.Instructions in
example : (PTX.Instructions.table PTX.Instructions.Clz.feature).isSome = true := by decide +kernel

/-- Whether `clz` is there for a version and a target. -/
def there (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } PTX.Instructions.Clz.feature

example : ([(⟨2, 0⟩, ⟨20, .base⟩), (⟨1, 4⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩),
      (⟨7, 0⟩, ⟨75, .base⟩), (⟨7, 0⟩, ⟨80, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩),
      (⟨9, 2⟩, ⟨120, .f⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map there)
    = [true, false, false, true, true, true, true, true] := by decide +kernel

/-- A kernel with one `clz` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%r", reg b64 "%x",
        ins "clz" [t] [r "%r", if t == "b32" then r "%r" else r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨75, .base⟩), (⟨7, 8⟩, ⟨90, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩),
      (⟨9, 2⟩, ⟨120, .f⟩)].map fun (v, a) => ["b32", "b64"].map (validOn v a))
    = List.replicate 4 [true, true] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0x00f00000
1  clz.b32 %c, %a                 // 8
2  mov.b64 %x, 0xf0000000
3  clz.b64 %d, %x                 // 32, to a .s32 register
4  clz.b32 %e, 0                  // 32
5  clz.b64 %f, 0                  // 64
6  clz.b32 %a, %a                 // the destination is the source: 8
7  setp.eq.u32 %q, %c, 8          // true
8  @!%q clz.b32 %c, %e            // not executed: %c stays 8
```
-/

def regs : List Stmt :=
  [reg b32 "%a", reg u32 "%c", reg b64 "%x", reg s32 "%d", reg b32 "%e", reg u32 "%f",
   reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0x00f00000],
   ins "clz" ["b32"] [r "%c", r "%a"],
   ins "mov" ["b64"] [r "%x", n 0xf0000000],
   ins "clz" ["b64"] [r "%d", r "%x"],
   ins "clz" ["b32"] [r "%e", n 0],
   ins "clz" ["b64"] [r "%f", n 0],
   ins "clz" ["b32"] [r "%a", r "%a"],
   ins "setp" ["eq", "u32"] [r "%q", r "%c", n 8],
   ins "clz" ["b32"] [r "%c", r "%e"] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 5 (`%a` to `%f`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 6).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[b32, u32, b64, s32, b32, u32].getD k u32, 1⟩⟩).map BitVec.toNat

example : results = some [some 8, some 8, some 0xf0000000, some 32, some 32, some 64] := by
  decide +kernel

end PTX.Tests.Instructions.Clz
