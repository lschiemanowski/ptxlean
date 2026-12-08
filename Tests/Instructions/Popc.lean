module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `popc` (9.7.1.15)

What the decoder of `PTXLean/Instructions/Popc.lean` says, with one example for each probe
on `popc` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, and the
block of the section beside the definition; from which version and on which targets the
forms are there; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/PopcVectors.lean`, which
`scripts/probes/popc-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Popc

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .b32, .b64 }`, once. -/

-- popc-b32: the example of the section, `popc.b32 d, a;`
example : verdict (ins "popc" ["b32"] [r "%r", r "%r2"]) = .accepted := by decide +kernel
-- popc-b64: the example of the section, `popc.b64 cnt, X;  // cnt is .u32`
example : verdict (ins "popc" ["b64"] [r "%r", r "%d"]) = .accepted := by decide +kernel
-- popc-no-type
example : verdict (ins "popc" [] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- popc-u32
example : verdict (ins "popc" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- popc-s32
example : verdict (ins "popc" ["s32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- popc-u64
example : verdict (ins "popc" ["u64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- popc-s64
example : verdict (ins "popc" ["s64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- popc-b16
example : verdict (ins "popc" ["b16"] [r "%r", r "%bh"]) = .invalid := by decide +kernel
-- popc-b16-16
example : verdict (ins "popc" ["b16"] [r "%h", r "%bh"]) = .invalid := by decide +kernel
-- popc-u16
example : verdict (ins "popc" ["u16"] [r "%h", r "%h"]) = .invalid := by decide +kernel
-- popc-b8
example : verdict (ins "popc" ["b8"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- popc-b128
example : verdict (ins "popc" ["b128"] [r "%r", r "%q"]) = .invalid := by decide +kernel
-- popc-pred
example : verdict (ins "popc" ["pred"] [r "%p", r "%p"]) = .invalid := by decide +kernel
-- popc-f32
example : verdict (ins "popc" ["f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- popc-type-twice
example : verdict (ins "popc" ["b32", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- popc-two-types
example : verdict (ins "popc" ["b32", "b64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- popc-sat
example : verdict (ins "popc" ["sat", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- popc-cc
example : verdict (ins "popc" ["cc", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel

/-! ### Operands

"Operand a has the instruction type and destination d has type .u32": `a` a register of a
type of the size of the type, which with a bit-size type is every type of its size, and `d`
one of an integer or bit-size type of 32 bits, with `.b64` as with `.b32` (5.2.1). -/

-- popc-signed-destination
example : verdict (ins "popc" ["b32"] [r "%s", r "%br"]) = .accepted := by decide +kernel
-- popc-bits-destination
example : verdict (ins "popc" ["b32"] [r "%br", r "%s"]) = .accepted := by decide +kernel
-- popc-b64-signed-destination
example : verdict (ins "popc" ["b64"] [r "%s", r "%bd"]) = .accepted := by decide +kernel
-- popc-b64-bits-destination
example : verdict (ins "popc" ["b64"] [r "%br", r "%bd"]) = .accepted := by decide +kernel
-- popc-b64-wide-destination: "destination d has type .u32" with `.b64` as well
example : verdict (ins "popc" ["b64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- popc-b64-wide-bits-destination
example : verdict (ins "popc" ["b64"] [r "%bd", r "%d"]) = .invalid := by decide +kernel
-- popc-wide-destination
example : verdict (ins "popc" ["b32"] [r "%d", r "%r"]) = .invalid := by decide +kernel
-- popc-narrow-destination
example : verdict (ins "popc" ["b32"] [r "%h", r "%r"]) = .invalid := by decide +kernel
-- popc-b64-narrow-destination
example : verdict (ins "popc" ["b64"] [r "%sh", r "%d"]) = .invalid := by decide +kernel
-- popc-float-destination: `.f32` is not compatible with `.u32`
example : verdict (ins "popc" ["b32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- popc-b64-float-destination
example : verdict (ins "popc" ["b64"] [r "%f", r "%d"]) = .invalid := by decide +kernel
-- popc-b64-double-destination
example : verdict (ins "popc" ["b64"] [r "%fd", r "%d"]) = .invalid := by decide +kernel
-- popc-half-destination
example : verdict (ins "popc" ["b32"] [r "%fh", r "%r"]) = .invalid := by decide +kernel
-- popc-half-pair-destination
example : verdict (ins "popc" ["b32"] [r "%hx", r "%r"]) = .invalid := by decide +kernel
-- popc-predicate-destination
example : verdict (ins "popc" ["b32"] [r "%p", r "%r"]) = .invalid := by decide +kernel
-- popc-float-source: a bit-size type goes with every type of its size
example : verdict (ins "popc" ["b32"] [r "%r", r "%f"]) = .accepted := by decide +kernel
-- popc-double-source
example : verdict (ins "popc" ["b64"] [r "%r", r "%fd"]) = .accepted := by decide +kernel
-- popc-half-pair-source
example : verdict (ins "popc" ["b32"] [r "%r", r "%hx"]) = .accepted := by decide +kernel
-- popc-signed-source
example : verdict (ins "popc" ["b32"] [r "%r", r "%s"]) = .accepted := by decide +kernel
-- popc-b64-unsigned-source
example : verdict (ins "popc" ["b64"] [r "%r", r "%d"]) = .accepted := by decide +kernel
-- popc-narrow-source
example : verdict (ins "popc" ["b32"] [r "%r", r "%h"]) = .invalid := by decide +kernel
-- popc-half-source
example : verdict (ins "popc" ["b32"] [r "%r", r "%fh"]) = .invalid := by decide +kernel
-- popc-wide-source
example : verdict (ins "popc" ["b32"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- popc-b64-narrow-source
example : verdict (ins "popc" ["b64"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- popc-b64-single-source
example : verdict (ins "popc" ["b64"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- popc-b128-source
example : verdict (ins "popc" ["b64"] [r "%r", r "%q"]) = .invalid := by decide +kernel
-- popc-predicate-source
example : verdict (ins "popc" ["b32"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- popc-not-predicate
example : verdict (ins "popc" ["b32"] [r "%r", .atom (.not "%p")]) = .invalid := by decide +kernel
-- popc-constant
example : verdict (ins "popc" ["b32"] [r "%r", n 7]) = .accepted := by decide +kernel
-- popc-negative-constant
example : verdict (ins "popc" ["b32"] [r "%r", neg 1]) = .accepted := by decide +kernel
-- popc-constant-too-big: its low 32 bits, 3
example : verdict (ins "popc" ["b32"] [r "%r", n 4294967299]) = .accepted := by decide +kernel
-- popc-b64-constant
example : verdict (ins "popc" ["b64"] [r "%r", n 1]) = .accepted := by decide +kernel
-- popc-b64-negative-constant
example : verdict (ins "popc" ["b64"] [r "%r", neg 1]) = .accepted := by decide +kernel
-- popc-b64-largest-constant
example : verdict (ins "popc" ["b64"] [r "%r", n 0xffffffffffffffff]) = .accepted := by
  decide +kernel
-- popc-warp-size
example : verdict (ins "popc" ["b32"] [r "%r", .const .warpSize]) = .accepted := by decide +kernel
-- popc-single-constant: its bits
example : verdict (ins "popc" ["b32"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- popc-double-constant
example : verdict (ins "popc" ["b64"] [r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .accepted := by decide +kernel
-- popc-decimal-constant: a double
example : verdict (ins "popc" ["b64"] [r "%r", dec 1.5]) = .accepted := by decide +kernel
-- popc-decimal-constant-32: a double is not of the size of `.b32`
example : verdict (ins "popc" ["b32"] [r "%r", dec 1.5]) = .invalid := by decide +kernel
-- popc-double-constant-32
example : verdict (ins "popc" ["b32"] [r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- popc-single-constant-64
example : verdict (ins "popc" ["b64"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- popc-component
example : verdict (ins "popc" ["b32"] [sel "%v" 0, sel "%v" 1]) = .accepted := by decide +kernel
-- popc-b64-component
example : verdict (ins "popc" ["b64"] [sel "%v" 0, sel "%vd" 1]) = .accepted := by decide +kernel
-- popc-float-component-source
example : verdict (ins "popc" ["b32"] [r "%r", sel "%vf" 0]) = .accepted := by decide +kernel
-- popc-float-component-destination
example : verdict (ins "popc" ["b32"] [sel "%vf" 0, r "%r"]) = .invalid := by decide +kernel
-- popc-b64-wide-component-destination
example : verdict (ins "popc" ["b64"] [sel "%vd" 0, r "%d"]) = .invalid := by decide +kernel
-- popc-half-component-destination
example : verdict (ins "popc" ["b32"] [sel "%vh" 0, r "%r"]) = .invalid := by decide +kernel
-- popc-half-component-source
example : verdict (ins "popc" ["b32"] [r "%r", sel "%vh" 0]) = .invalid := by decide +kernel
-- popc-vector-register
example : verdict (ins "popc" ["b32"] [r "%r", r "%vb"]) = .invalid := by decide +kernel
-- popc-vector-destination
example : verdict (ins "popc" ["b32"] [r "%w", r "%r"]) = .invalid := by decide +kernel
-- popc-bucket
example : verdict (ins "popc" ["b32"] [.atom .bucket, r "%r"]) = .invalid := by decide +kernel
-- popc-b64-bucket
example : verdict (ins "popc" ["b64"] [.atom .bucket, r "%d"]) = .invalid := by decide +kernel
-- popc-special-register
example : verdict (ins "popc" ["b32"] [r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- popc-special-register-tid
example : verdict (ins "popc" ["b32"] [r "%r", sel "%tid" 0]) = .invalid := by decide +kernel
-- popc-one-operand
example : verdict (ins "popc" ["b32"] [r "%r"]) = .invalid := by decide +kernel
-- popc-three-operands
example : verdict (ins "popc" ["b32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- popc-address-operand
example : verdict (ins "popc" ["b32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- popc-vector-operand
example : verdict (ins "popc" ["b32"] [r "%r", .braces [.ident "%r"]]) = .invalid := by
  decide +kernel
-- popc-variable
example : verdict (ins "popc" ["b64"] [r "%r", r "g"]) = .invalid := by decide +kernel
-- popc-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "popc" ["b64"] [r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- popc-variable-offset-32: STRICTER
example : verdict (ins "popc" ["b32"] [r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- popc-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "popc" ["b64"] [r "%r", r "inc"]) = .invalid := by decide +kernel
-- popc-function-32: STRICTER
example : verdict (ins "popc" ["b32"] [r "%r", r "inc"]) = .invalid := by decide +kernel
-- popc-kernel: STRICTER
example : verdict (ins "popc" ["b64"] [r "%r", r "k"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- popc-guard
example : verdict (ins "popc" ["b32"] [r "%r", r "%r"] (gd "%p")) = .accepted := by decide +kernel
-- popc-guard-negated
example : verdict (ins "popc" ["b64"] [r "%r", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- popc-guard-component-source
example : verdict (ins "popc" ["b32"] [r "%r", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- popc-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/popc.py`).
example : verdict (ins "popc" ["b32"] [sel "%v" 1, r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- popc-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "popc" ["b32"] [sel "%v" 0, r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- popc-guard-b64-component: DEVICE: D1
example : verdict (ins "popc" ["b64"] [sel "%v" 3, r "%d"] (gd "%p" true))
    = .undefined := by decide +kernel
-- popc-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "popc" ["b32"] [sel "%v" 1, r "%d"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

"Count the number of one bits in a and place the resulting population count in 32-bit
destination register d." -/

/-- The value of `popc.t` for an operand, as a number. -/
def value (t : DataType) (x : BitVec t.width) : Nat :=
  (PTX.Instructions.Popc.value t x).toNat

-- The destination is a `.u32`, whatever the type.
example : PTX.Instructions.Popc.dstType = u32 := by decide +kernel

-- Zero, one bit, all ones, and patterns.
example : (value b32 0, value b32 1, value b32 0x80000000, value b32 0xffffffff,
    value b32 0xaaaaaaaa, value b32 0xdeadbeef, value b32 0xcafef00d)
    = (0, 1, 1, 32, 16, 24, 18) := by decide +kernel
example : (value b64 0, value b64 1, value b64 0x8000000000000000,
    value b64 0xffffffffffffffff, value b64 0x8000000000000001, value b64 0xdeadbeefcafef00d,
    value b64 0x0123456789abcdef)
    = (0, 1, 1, 64, 2, 42, 32) := by decide +kernel

-- Every single bit counts 1, and every word of the `k` low bits counts `k`.
example : ((List.range 32).all fun i => value b32 (1#32 <<< i) == 1) = true := by decide +kernel
example : ((List.range 64).all fun i => value b64 (1#64 <<< i) == 1) = true := by decide +kernel
example : ((List.range 33).all fun k => value b32 (BitVec.ofNat 32 (2 ^ k - 1)) == k)
    = true := by decide +kernel
example : ((List.range 65).all fun k => value b64 (BitVec.ofNat 64 (2 ^ k - 1)) == k)
    = true := by decide +kernel

-- The bits of a floating-point value, read as bits: `1.0` as a single, `1.5` as a double.
example : (value b32 0x3F800000, value b64 0x3FF8000000000000) = (7, 11) := by decide +kernel

/-! ### The block of the section

`Popc.block` is the semantics block of the section as it is written, with a bound on the
passes of its loop; `Popc.block_eq` says that with a bound of the width or more it is the
count. Here are some values of the block itself. -/

open PTX.Instructions in
example : (Popc.block 32 (0xdeadbeef : BitVec 32) 0, Popc.block 64 (0xdeadbeefcafef00d : BitVec 64) 0,
    Popc.block 100 (0xffffffffffffffff : BitVec 64) 0, Popc.block 64 (0 : BitVec 64) 0)
    = (24, 42, 64, 0) := by decide +kernel

-- With fewer passes than the width the loop has not ended: of all ones, 31 passes count 31.
open PTX.Instructions in
example : Popc.block 31 (0xffffffff : BitVec 32) 0 = 31 := by decide +kernel

-- The block and the definition give the same, for every bound of the width or more.
open PTX.Instructions in
example (x : BitVec 64) : Popc.block 64 x 0 = Popc.count x := Popc.block_eq 64 (Nat.le_refl _) x

/-! ### Availability

"Introduced in PTX ISA version 2.0", "popc requires sm_20 or higher": every form names the
feature `popc`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : (Popc.features ⟨b32, .bucket, .bucket⟩, Popc.features ⟨b64, .bucket, .bucket⟩)
    = ([⟨".b32"⟩, ⟨"popc"⟩], [⟨".b64"⟩, ⟨"popc"⟩]) := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75` and PTX 6.3: the `ptxas` at hand takes none.
example : ([(⟨1, 5⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩), (⟨2, 0⟩, ⟨20, .base⟩),
      (⟨7, 0⟩, ⟨13, .base⟩), (⟨7, 0⟩, ⟨20, .base⟩), (⟨7, 0⟩, ⟨75, .base⟩),
      (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map (there PTX.Instructions.Popc.feature))
    = [false, false, true, false, true, true, true, true] := by decide +kernel

/-- A kernel with one `popc` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%x", reg b64 "%y",
        ins "popc" [t] [r "%x", if t == "b64" then r "%y" else r "%x"], ret]]
        version with target := { arch } }).toOption.isSome

example : (["b32", "b64"].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 0⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0xf0f0f0f1
1  mov.b64 %b, 0xffff0000ffff0001
2  popc.b32 %c, %a                 // 17
3  popc.b64 %d, %b                 // 33, into an `.s32` register
4  mov.f32 %f, 0f3F800000
5  popc.b32 %e, %f                 // the bits of 1.0: 7
6  popc.b32 %a, %a                 // the destination is the source: 17
7  popc.b64 %g, -1                 // a constant: 64
8  setp.eq.u32 %q, %a, 0           // false
9  @%q popc.b64 %c, %b             // not executed
```
-/

def regs : List Stmt :=
  [reg b32 "%a", reg b64 "%b", reg u32 "%c", reg s32 "%d", reg b32 "%e", reg f32 "%f",
   reg u32 "%g", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0xf0f0f0f1], ins "mov" ["b64"] [r "%b", n 0xffff0000ffff0001],
   ins "popc" ["b32"] [r "%c", r "%a"],
   ins "popc" ["b64"] [r "%d", r "%b"],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0x3F800000)],
   ins "popc" ["b32"] [r "%e", r "%f"],
   ins "popc" ["b32"] [r "%a", r "%a"],
   ins "popc" ["b64"] [r "%g", neg 1],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 0],
   ins "popc" ["b64"] [r "%c", r "%b"] (gd "%q")]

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
          (th.readReg ⟨k, ⟨[b32, b64, u32, s32, b32, f32, u32].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 17, some 0xffff0000ffff0001, some 17, some 33, some 7,
    some 0x3F800000, some 64] := by
  decide +kernel

end PTX.Tests.Instructions.Popc
