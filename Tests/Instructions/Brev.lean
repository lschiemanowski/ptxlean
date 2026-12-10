module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `brev` (9.7.1.19)

What the decoder of `PTXLean/Instructions/Brev.lean` says, with one example for each probe
on `brev` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, and the
block of the section beside the definition; from which version and on which targets the
forms are there; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/BrevVectors.lean`, which
`scripts/probes/brev-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Brev

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .b32, .b64 }`, once. -/

-- brev-b32: the example of the section, `brev.b32  d, a;`
example : verdict (ins "brev" ["b32"] [r "%r", r "%r2"]) = .accepted := by decide +kernel
-- brev-b64
example : verdict (ins "brev" ["b64"] [r "%d", r "%d"]) = .accepted := by decide +kernel
-- brev-no-type
example : verdict (ins "brev" [] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- brev-u32
example : verdict (ins "brev" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- brev-s32
example : verdict (ins "brev" ["s32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- brev-u64
example : verdict (ins "brev" ["u64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- brev-s64
example : verdict (ins "brev" ["s64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- brev-b16
example : verdict (ins "brev" ["b16"] [r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- brev-u16
example : verdict (ins "brev" ["u16"] [r "%h", r "%h"]) = .invalid := by decide +kernel
-- brev-b8
example : verdict (ins "brev" ["b8"] [r "%b", r "%b"]) = .invalid := by decide +kernel
-- brev-b128
example : verdict (ins "brev" ["b128"] [r "%q", r "%q"]) = .invalid := by decide +kernel
-- brev-pred
example : verdict (ins "brev" ["pred"] [r "%p", r "%p"]) = .invalid := by decide +kernel
-- brev-f32
example : verdict (ins "brev" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- brev-type-twice
example : verdict (ins "brev" ["b32", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- brev-two-types
example : verdict (ins "brev" ["b32", "b64"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- brev-sat
example : verdict (ins "brev" ["sat", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- brev-cc
example : verdict (ins "brev" ["cc", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel

/-! ### Operands

`d` and `a` have the type of the instruction: a register of a type of its size, which with
a bit-size type is every type of its size (5.2.1), and none wider or narrower. -/

-- brev-signed-destination
example : verdict (ins "brev" ["b32"] [r "%s", r "%br"]) = .accepted := by decide +kernel
-- brev-float-destination
example : verdict (ins "brev" ["b32"] [r "%f", r "%r"]) = .accepted := by decide +kernel
-- brev-float-source
example : verdict (ins "brev" ["b32"] [r "%r", r "%f"]) = .accepted := by decide +kernel
-- brev-half-pair
example : verdict (ins "brev" ["b32"] [r "%hx", r "%hx"]) = .accepted := by decide +kernel
-- brev-b64-double
example : verdict (ins "brev" ["b64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- brev-b64-bits
example : verdict (ins "brev" ["b64"] [r "%bd", r "%d"]) = .accepted := by decide +kernel
-- brev-wide-destination: the ordinary rule, not the relaxed one of `ld`, `st` and `cvt`
example : verdict (ins "brev" ["b32"] [r "%d", r "%r"]) = .invalid := by decide +kernel
-- brev-wide-bits-destination
example : verdict (ins "brev" ["b32"] [r "%bd", r "%r"]) = .invalid := by decide +kernel
-- brev-wide-source
example : verdict (ins "brev" ["b32"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- brev-b64-narrow-destination
example : verdict (ins "brev" ["b64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- brev-b64-narrow-source
example : verdict (ins "brev" ["b64"] [r "%d", r "%r"]) = .invalid := by decide +kernel
-- brev-narrow-destination
example : verdict (ins "brev" ["b32"] [r "%h", r "%r"]) = .invalid := by decide +kernel
-- brev-narrow-source
example : verdict (ins "brev" ["b32"] [r "%r", r "%h"]) = .invalid := by decide +kernel
-- brev-half-destination
example : verdict (ins "brev" ["b32"] [r "%fh", r "%r"]) = .invalid := by decide +kernel
-- brev-half-source
example : verdict (ins "brev" ["b32"] [r "%r", r "%fh"]) = .invalid := by decide +kernel
-- brev-b64-single-destination
example : verdict (ins "brev" ["b64"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- brev-b64-single-source
example : verdict (ins "brev" ["b64"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- brev-b128-source
example : verdict (ins "brev" ["b32"] [r "%r", r "%q"]) = .invalid := by decide +kernel
-- brev-b64-b128-destination
example : verdict (ins "brev" ["b64"] [r "%q", r "%d"]) = .invalid := by decide +kernel
-- brev-predicate-destination
example : verdict (ins "brev" ["b32"] [r "%p", r "%r"]) = .invalid := by decide +kernel
-- brev-predicate-source
example : verdict (ins "brev" ["b32"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- brev-not-predicate
example : verdict (ins "brev" ["b32"] [r "%r", .atom (.not "%p")]) = .invalid := by decide +kernel
-- brev-constant
example : verdict (ins "brev" ["b32"] [r "%r", n 7]) = .accepted := by decide +kernel
-- brev-negative-constant
example : verdict (ins "brev" ["b32"] [r "%r", neg 1]) = .accepted := by decide +kernel
-- brev-constant-too-big: its low 32 bits, 3
example : verdict (ins "brev" ["b32"] [r "%r", n 4294967299]) = .accepted := by decide +kernel
-- brev-constant-64-bits
example : verdict (ins "brev" ["b32"] [r "%r", n 0xffffffffffffffff]) = .accepted := by
  decide +kernel
-- brev-b64-constant
example : verdict (ins "brev" ["b64"] [r "%d", n 1]) = .accepted := by decide +kernel
-- brev-b64-negative-constant
example : verdict (ins "brev" ["b64"] [r "%d", neg 1]) = .accepted := by decide +kernel
-- brev-b64-largest-constant
example : verdict (ins "brev" ["b64"] [r "%d", n 0xffffffffffffffff]) = .accepted := by
  decide +kernel
-- brev-warp-size
example : verdict (ins "brev" ["b32"] [r "%r", .const .warpSize]) = .accepted := by decide +kernel
-- brev-b64-warp-size
example : verdict (ins "brev" ["b64"] [r "%d", .const .warpSize]) = .accepted := by decide +kernel
-- brev-single-constant: its bits
example : verdict (ins "brev" ["b32"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- brev-double-constant
example : verdict (ins "brev" ["b64"] [r "%d", .const (.f64Bits 0x3FF0000000000000)])
    = .accepted := by decide +kernel
-- brev-decimal-constant: a double
example : verdict (ins "brev" ["b64"] [r "%d", dec 1.5]) = .accepted := by decide +kernel
-- brev-decimal-constant-32: a double is not of the size of `.b32`
example : verdict (ins "brev" ["b32"] [r "%r", dec 1.5]) = .invalid := by decide +kernel
-- brev-double-constant-32
example : verdict (ins "brev" ["b32"] [r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- brev-single-constant-64
example : verdict (ins "brev" ["b64"] [r "%d", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- brev-constant-destination
example : verdict (ins "brev" ["b32"] [n 7, r "%r"]) = .invalid := by decide +kernel
-- brev-component
example : verdict (ins "brev" ["b32"] [sel "%v" 0, sel "%v" 1]) = .accepted := by decide +kernel
-- brev-last-component
example : verdict (ins "brev" ["b32"] [sel "%v" 3, r "%r"]) = .accepted := by decide +kernel
-- brev-b64-component
example : verdict (ins "brev" ["b64"] [sel "%vd" 1, sel "%vd" 0]) = .accepted := by
  decide +kernel
-- brev-float-component-source
example : verdict (ins "brev" ["b32"] [r "%r", sel "%vf" 2]) = .accepted := by decide +kernel
-- brev-float-component-destination
example : verdict (ins "brev" ["b32"] [sel "%vf" 0, r "%r"]) = .accepted := by decide +kernel
-- brev-half-component-destination
example : verdict (ins "brev" ["b32"] [sel "%vh" 0, r "%r"]) = .invalid := by decide +kernel
-- brev-half-component-source
example : verdict (ins "brev" ["b32"] [r "%r", sel "%vh" 0]) = .invalid := by decide +kernel
-- brev-wide-component-destination
example : verdict (ins "brev" ["b32"] [sel "%vd" 0, r "%r"]) = .invalid := by decide +kernel
-- brev-b64-narrow-component-destination
example : verdict (ins "brev" ["b64"] [sel "%v" 0, r "%d"]) = .invalid := by decide +kernel
-- brev-vector-register
example : verdict (ins "brev" ["b32"] [r "%r", r "%vb"]) = .invalid := by decide +kernel
-- brev-vector-destination
example : verdict (ins "brev" ["b32"] [r "%w", r "%r"]) = .invalid := by decide +kernel
-- brev-bucket
example : verdict (ins "brev" ["b32"] [.atom .bucket, r "%r"]) = .invalid := by decide +kernel
-- brev-b64-bucket
example : verdict (ins "brev" ["b64"] [.atom .bucket, r "%d"]) = .invalid := by decide +kernel
-- brev-special-register
example : verdict (ins "brev" ["b32"] [r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- brev-special-register-tid
example : verdict (ins "brev" ["b32"] [r "%r", sel "%tid" 0]) = .invalid := by decide +kernel
-- brev-special-register-64
example : verdict (ins "brev" ["b64"] [r "%d", r "%clock64"]) = .invalid := by decide +kernel
-- brev-one-operand
example : verdict (ins "brev" ["b32"] [r "%r"]) = .invalid := by decide +kernel
-- brev-three-operands
example : verdict (ins "brev" ["b32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- brev-constant-third
example : verdict (ins "brev" ["b32"] [r "%r", r "%r2", n 1]) = .invalid := by decide +kernel
-- brev-address-operand
example : verdict (ins "brev" ["b32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- brev-vector-operand
example : verdict (ins "brev" ["b32"] [r "%r", .braces [.ident "%r"]]) = .invalid := by
  decide +kernel
-- brev-variable
example : verdict (ins "brev" ["b64"] [r "%d", r "g"]) = .invalid := by decide +kernel
-- brev-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "brev" ["b64"] [r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- brev-variable-offset-32: STRICTER
example : verdict (ins "brev" ["b32"] [r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- brev-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "brev" ["b64"] [r "%d", r "inc"]) = .invalid := by decide +kernel
-- brev-function-32: STRICTER
example : verdict (ins "brev" ["b32"] [r "%r", r "inc"]) = .invalid := by decide +kernel
-- brev-kernel: STRICTER
example : verdict (ins "brev" ["b64"] [r "%d", r "k"]) = .invalid := by decide +kernel
-- brev-kernel-32: STRICTER
example : verdict (ins "brev" ["b32"] [r "%r", r "k"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- brev-guard
example : verdict (ins "brev" ["b32"] [r "%r", r "%r"] (gd "%p")) = .accepted := by decide +kernel
-- brev-guard-negated
example : verdict (ins "brev" ["b64"] [r "%d", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- brev-guard-component-source
example : verdict (ins "brev" ["b32"] [r "%r", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- brev-guard-component: DEVICE: D1. Where the guard is false a later component gets the value of the first (`scripts/probes/brev.py`).
example : verdict (ins "brev" ["b32"] [sel "%v" 1, r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- brev-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "brev" ["b32"] [sel "%v" 0, r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- brev-guard-b64-component: DEVICE: D1
example : verdict (ins "brev" ["b64"] [sel "%vd" 1, r "%d"] (gd "%p" true))
    = .undefined := by decide +kernel
-- brev-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "brev" ["b32"] [sel "%v" 1, r "%d"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

"Perform bitwise reversal of input." -/

/-- The value of `brev.t` for an operand, as a number. -/
def value (t : DataType) (x : BitVec t.width) : Nat :=
  (PTX.Instructions.Brev.value t x).toNat

-- Zero, all ones, the ends, and patterns that are not palindromes.
example : [value b32 0, value b32 0xffffffff, value b32 1, value b32 0x80000000,
    value b32 0x3, value b32 0x12345678, value b32 0xdeadbeef, value b32 0xcafef00d]
    = [0, 0xffffffff, 0x80000000, 1, 0xc0000000, 0x1e6a2c48, 0xf77db57b, 0xb00f7f53] := by
  decide +kernel
example : [value b64 0, value b64 0xffffffffffffffff, value b64 1, value b64 0x8000000000000000,
    value b64 0x0123456789abcdef, value b64 0xdeadbeefcafef00d]
    = [0, 0xffffffffffffffff, 0x8000000000000000, 1, 0xf7b3d591e6a2c480,
       0xb00f7f53f77db57b] := by decide +kernel

-- Every single bit goes to the place the block says, and every pair of adjacent bits too.
example : ((List.range 32).all fun i => value b32 (1#32 <<< i) == 2 ^ (31 - i)) = true := by
  decide +kernel
example : ((List.range 64).all fun i => value b64 (1#64 <<< i) == 2 ^ (63 - i)) = true := by
  decide +kernel
example : ((List.range 31).all fun i => value b32 (3#32 <<< i) == 3 * 2 ^ (30 - i)) = true := by
  decide +kernel
example : ((List.range 63).all fun i => value b64 (3#64 <<< i) == 3 * 2 ^ (62 - i)) = true := by
  decide +kernel

-- The bits of a floating-point value, read as bits: `1.0` as a single and as a double.
example : (value b32 0x3F800000, value b64 0x3FF0000000000000) = (0x1fc, 0xffc) := by
  decide +kernel

-- Reversing twice gives the operand back (`Brev.value_value`), here for one value of each
-- type, and for every value by the theorem.
example : (PTX.Instructions.Brev.value b64 (PTX.Instructions.Brev.value b64 0x0123456789abcdef))
    = 0x0123456789abcdef := by decide +kernel
example (t : DataType) (x : BitVec t.width) :
    PTX.Instructions.Brev.value t (PTX.Instructions.Brev.value t x) = x :=
  PTX.Instructions.Brev.value_value t x

/-! ### The block of the section

`Brev.block` is the semantics block of the section as it is written, a loop over `i` from
`0` to `msb` that sets `d[i]` to `a[msb-i]`, starting from what the destination held;
`Brev.block_eq` says that it is the definition, whatever the destination held. Here are
some values of the block itself, with different destinations before. -/

open PTX.Instructions in
example : (Brev.block (0xdeadbeef : BitVec 32) 0, Brev.block (0xdeadbeef : BitVec 32) 0xffffffff,
    Brev.block (0x0123456789abcdef : BitVec 64) 0x5a5a5a5a5a5a5a5a,
    Brev.block (0 : BitVec 64) 0xffffffffffffffff)
    = (0xf77db57b, 0xf77db57b, 0xf7b3d591e6a2c480, 0) := by decide +kernel

-- The block and the definition give the same, for every operand and every destination.
example (a d : BitVec 64) : PTX.Instructions.Brev.block a d = PTX.Instructions.Brev.value b64 a :=
  PTX.Instructions.Brev.block_eq a d
example (a d : BitVec 32) : PTX.Instructions.Brev.block a d = PTX.Instructions.Brev.value b32 a :=
  PTX.Instructions.Brev.block_eq a d

/-! ### Availability

"Introduced in PTX ISA version 2.0", "brev requires sm_20 or higher": every form names the
feature `brev`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : (Brev.features ⟨b32, .bucket, .bucket⟩, Brev.features ⟨b64, .bucket, .bucket⟩)
    = ([⟨".b32"⟩, ⟨"brev"⟩], [⟨".b64"⟩, ⟨"brev"⟩]) := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75` and PTX 6.3: the `ptxas` at hand takes none.
example : ([(⟨1, 5⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩), (⟨2, 0⟩, ⟨20, .base⟩),
      (⟨7, 0⟩, ⟨13, .base⟩), (⟨7, 0⟩, ⟨20, .base⟩), (⟨7, 0⟩, ⟨75, .base⟩),
      (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map (there PTX.Instructions.Brev.feature))
    = [false, false, true, false, true, true, true, true] := by decide +kernel

/-- A kernel with one `brev` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%x", reg b64 "%y",
        ins "brev" [t] (if t == "b64" then [r "%y", r "%y"] else [r "%x", r "%x"]), ret]]
        version with target := { arch } }).toOption.isSome

-- The versions and targets `scripts/probes/brev.py` asks `ptxas` about.
example : (["b32", "b64"].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨7, 8⟩ ⟨90, .base⟩ t &&
      validOn ⟨8, 0⟩ ⟨90, .a⟩ t && validOn ⟨8, 6⟩ ⟨100, .base⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 2⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0x12345678
1  mov.b64 %b, 0x0123456789abcdef
2  brev.b32 %c, %a                 // 0x1e6a2c48
3  brev.b64 %d, %b                 // 0xf7b3d591e6a2c480, into an `.s64` register
4  mov.f32 %f, 0f3F800000
5  brev.b32 %e, %f                 // the bits of 1.0 reversed: 0x1fc, into an `.f32` register
6  brev.b32 %a, %c                 // twice: 0x12345678 again
7  brev.b64 %g, -2                 // a constant: 0x7fffffffffffffff
8  setp.eq.u32 %q, %a, 0           // false
9  @%q brev.b64 %d, %b             // not executed
```
-/

def regs : List Stmt :=
  [reg b32 "%a", reg b64 "%b", reg u32 "%c", reg s64 "%d", reg f32 "%e", reg f32 "%f",
   reg u64 "%g", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0x12345678], ins "mov" ["b64"] [r "%b", n 0x0123456789abcdef],
   ins "brev" ["b32"] [r "%c", r "%a"],
   ins "brev" ["b64"] [r "%d", r "%b"],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0x3F800000)],
   ins "brev" ["b32"] [r "%e", r "%f"],
   ins "brev" ["b32"] [r "%a", r "%c"],
   ins "brev" ["b64"] [r "%g", neg 2],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 0],
   ins "brev" ["b64"] [r "%d", r "%b"] (gd "%q")]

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
          (th.readReg ⟨k, ⟨[b32, b64, u32, s64, f32, f32, u64].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0x12345678, some 0x0123456789abcdef, some 0x1e6a2c48,
    some 0xf7b3d591e6a2c480, some 0x1fc, some 0x3F800000, some 0x7fffffffffffffff] := by
  decide +kernel

end PTX.Tests.Instructions.Brev
