module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `mad24` (9.7.1.7)

What the decoder of `PTXLean/Instructions/Mad24.lean` says, with one example for each probe
on `mad24` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the sum with `.sat` and without; and kernels, stepped, one of which stops.

What the device gives for the forms is in `Tests/Instructions/Mad24Vectors.lean`, which
`scripts/probes/mad24-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Mad24

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Modes and types

`.mode = { .hi, .lo }` and `.type = { .u32, .s32 }`, a mode and then a type, once each; or
`.hi`, `.sat` and `.s32` in this order. -/

-- mad24-hi-u32
example : verdict (ins "mad24" ["hi", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- mad24-hi-s32
example : verdict (ins "mad24" ["hi", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mad24-lo-u32
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- mad24-lo-s32: the example of the section, `mad24.lo.s32 d,a,b,c;`
example : verdict (ins "mad24" ["lo", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mad24-hi-sat-s32
example : verdict (ins "mad24" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mad24-lo-sat-s32: `.sat` "applies only to .s32 type in .hi mode"
example : verdict (ins "mad24" ["lo", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mad24-hi-sat-u32
example : verdict (ins "mad24" ["hi", "sat", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-lo-sat-u32
example : verdict (ins "mad24" ["lo", "sat", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-sat-after-type: STRICTER: the syntax has `.sat` between `.hi` and `.s32` only
example : verdict (ins "mad24" ["hi", "s32", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mad24-sat-twice: STRICTER
example : verdict (ins "mad24" ["hi", "sat", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mad24-sat-before-and-after: STRICTER
example : verdict (ins "mad24" ["hi", "sat", "s32", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mad24-sat-first
example : verdict (ins "mad24" ["sat", "hi", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mad24-sat-no-mode
example : verdict (ins "mad24" ["sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mad24-u64
example : verdict (ins "mad24" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- mad24-s64
example : verdict (ins "mad24" ["lo", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- mad24-b32
example : verdict (ins "mad24" ["lo", "b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mad24-u16
example : verdict (ins "mad24" ["lo", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- mad24-f32
example : verdict (ins "mad24" ["lo", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mad24-wide: `.mode = { .hi, .lo }`
example : verdict (ins "mad24" ["wide", "u32"] [r "%d", r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- mad24-wide-32
example : verdict (ins "mad24" ["wide", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-no-mode: the mode is required
example : verdict (ins "mad24" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-no-type
example : verdict (ins "mad24" ["lo"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-no-modifier
example : verdict (ins "mad24" [] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-type-first: the mode comes before the type
example : verdict (ins "mad24" ["u32", "lo"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-two-modes
example : verdict (ins "mad24" ["lo", "hi", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-type-twice
example : verdict (ins "mad24" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-cc
example : verdict (ins "mad24" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-rounded
example : verdict (ins "mad24" ["lo", "rn", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-ftz
example : verdict (ins "mad24" ["lo", "ftz", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### Operands

"All operands are of the same type and size": registers of an integer or bit-size type of
32 bits (5.2.1), components of vector registers of such a type, and integer constants; `a`
and `b` hold 24-bit values of the type, `c` any 32-bit value. -/

-- mad24-bits-registers
example : verdict (ins "mad24" ["lo", "u32"] [r "%br", r "%br", r "%r", r "%br"])
    = .accepted := by decide +kernel
-- mad24-signed-unsigned
example : verdict (ins "mad24" ["hi", "s32"] [r "%r", r "%br", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- mad24-wide-addend
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- mad24-wide-destination
example : verdict (ins "mad24" ["lo", "u32"] [r "%d", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-wide-source
example : verdict (ins "mad24" ["hi", "s32"] [r "%s", r "%d", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mad24-narrow-addend
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%h"])
    = .invalid := by decide +kernel
-- mad24-narrow-source
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- mad24-float-addend
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- mad24-float-destination
example : verdict (ins "mad24" ["lo", "u32"] [r "%f", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-float-constant
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- mad24-single-constant
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- mad24-predicate-addend
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- mad24-not-predicate
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- mad24-half-pair-addend: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- mad24-half-pair-source: STRICTER
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%hx", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-half-pair-destination: STRICTER
example : verdict (ins "mad24" ["lo", "u32"] [r "%hx", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-constants
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", n 3, n 5, n 7])
    = .accepted := by decide +kernel
-- mad24-negative-constants
example : verdict (ins "mad24" ["hi", "s32"] [r "%s", neg 7, r "%s", neg 1])
    = .accepted := by decide +kernel
-- mad24-addend-beyond-32: `c` is a 32-bit value, a constant cut to its low 32 bits: 5
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", n 4294967301])
    = .accepted := by decide +kernel
-- mad24-negative-addend-u32: `0xffffffff`, a 32-bit value
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", neg 1])
    = .accepted := by decide +kernel
-- mad24-sat-addend-min
example : verdict (ins "mad24" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s", neg 2147483648])
    = .accepted := by decide +kernel
-- mad24-sat-addend-2-31: its 32 bits are -2^31
example : verdict (ins "mad24" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s", n 2147483648])
    = .accepted := by decide +kernel
-- mad24-constant-beyond-24: PART: 2^24 is no 24-bit value, and the section gives no result for it (`Mul24.constant24`)
example : verdict (ins "mad24" ["hi", "u32"] [r "%r", n 16777216, r "%r", r "%r"])
    = .undefined := by decide +kernel
-- mad24-constant-b-beyond-24: PART
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", n 16777216, r "%r"])
    = .undefined := by decide +kernel
-- mad24-negative-constant-u32: PART: -1 is `0xffffffff` for `.u32`, no 24-bit value
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", neg 1, r "%r", r "%r"])
    = .undefined := by decide +kernel
-- mad24-constant-s32-bit23: PART: 2^23 is a 24-bit value of `.u32` and not of `.s32`
example : verdict (ins "mad24" ["hi", "sat", "s32"] [r "%s", r "%s", n 8388608, r "%s"])
    = .undefined := by decide +kernel
-- mad24-constant-s32-min: -2^23, the smallest 24-bit value of `.s32`
example : verdict (ins "mad24" ["hi", "sat", "s32"] [r "%s", neg 8388608, r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mad24-constant-beyond-not-ptx: the operands are checked before the constants
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", n 16777216, r "%r", r "%f"])
    = .invalid := by decide +kernel
-- mad24-warp-size
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", .const .warpSize, .const .warpSize])
    = .accepted := by decide +kernel
-- mad24-component-source
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", sel "%v" 0, sel "%w" 1, sel "%v" 3])
    = .accepted := by decide +kernel
-- mad24-component-destination
example : verdict (ins "mad24" ["hi", "u32"] [sel "%v" 2, r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- mad24-component-destination-wide
example : verdict (ins "mad24" ["lo", "u32"] [sel "%vd" 0, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-sat-component: DEVICE: D2. The device does not limit the sum where the destination is a component (`scripts/probes/mad24.py`).
example : verdict (ins "mad24" ["hi", "sat", "s32"] [sel "%vb" 1, r "%s", r "%s", r "%s"])
    = .undefined := by decide +kernel
-- mad24-bucket: ptxas: "Result discard mode is not allowed for instruction 'mad24.lo'"
example : verdict (ins "mad24" ["lo", "u32"] [.atom .bucket, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-special-register
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- mad24-three-operands
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-five-operands
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mad24-vector-register
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%w"])
    = .invalid := by decide +kernel
-- mad24-address-operand
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- mad24-variable
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "g"])
    = .invalid := by decide +kernel
-- mad24-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- mad24-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "inc"])
    = .invalid := by decide +kernel
-- mad24-kernel: STRICTER
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "k", r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- mad24-guard
example : verdict (ins "mad24" ["lo", "u32"] [r "%r", r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- mad24-guard-negated
example : verdict (ins "mad24" ["hi", "s32"] [r "%s", r "%s", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- mad24-guard-sat
example : verdict (ins "mad24" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- mad24-guard-component-source
example : verdict (ins "mad24" ["hi", "u32"] [r "%r", sel "%v" 1, r "%r", sel "%v" 0] (gd "%p"))
    = .accepted := by decide +kernel
-- mad24-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/mad24.py`).
example : verdict (ins "mad24" ["lo", "u32"] [sel "%w" 1, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- mad24-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "mad24" ["hi", "s32"] [sel "%w" 0, r "%s", r "%s", r "%s"] (gd "%p" true))
    = .undefined := by decide +kernel
-- mad24-guard-sat-component: DEVICE: D1 and D2
example : verdict (ins "mad24" ["hi", "sat", "s32"] [sel "%vb" 1, r "%s", r "%s", r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- mad24-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "mad24" ["lo", "u32"] [sel "%w" 1, r "%r", r "%r", r "%f"] (gd "%p"))
    = .invalid := by decide +kernel

-- Every `mad24` is this file's: no other section has the opcode, and integer `mad` claims
-- none (`Tests/Instructions/MadInt.lean`).
open PTX.Instructions in
example : (MadInt.claims { opcode := "mad24", mods := ["hi", "sat", "s32"] }) = false := by
  decide +kernel

/-! ### What the forms compute

"t = a * b; d = t<47..16> + c; // for .hi variant; d = t<31..0> + c; // for .lo variant",
the sum modulo 2^32; with `.sat` the high part and `c`, as signed 32-bit numbers, added and
limited to MININT..MAXINT. -/

/-- The value of `mad24.mode{.sat}.t` for three operands. -/
def value (mode : PTX.Instructions.Mul24.Mode) (sat : Bool) (t : DataType)
    (x y z : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.Mad24.value ⟨mode, sat, t, .bucket, .bucket, .bucket, .bucket⟩ x y z

-- The largest high part of `.s32`, of `-2^23 * -2^23 = 2^46`, is `2^30`; the smallest, of
-- `-2^23 * (2^23 - 1)`, is `0xc0000080`, `-2^30 + 2^7`. With `c` at both ends of its range,
-- and with the `c` that puts the sum at either bound of the range and one past it, `.sat`
-- limits and the form without it wraps.
example : ([(0x7fffffff : BitVec 32), 0x80000000, 0x3fffffff, 0x40000000].map fun z =>
      (value .hi true s32 0xff800000 0xff800000 z, value .hi false s32 0xff800000 0xff800000 z))
    = [(0x7fffffff, 0xbfffffff), (0xc0000000, 0xc0000000), (0x7fffffff, 0x7fffffff),
       (0x7fffffff, 0x80000000)] := by decide +kernel
example : ([(0x7fffffff : BitVec 32), 0x80000000, 0xbfffff80, 0xbfffff7f].map fun z =>
      (value .hi true s32 0x7fffff 0xff800000 z, value .hi false s32 0x7fffff 0xff800000 z))
    = [(0x4000007f, 0x4000007f), (0x80000000, 0x40000080), (0x80000000, 0x80000000),
       (0x80000000, 0x7fffffff)] := by decide +kernel

-- `.u32`: the largest high part, of `0xffffff * 0xffffff = 0xfffffe000001`, is
-- `0xfffffe00`, and the sum wraps past `2^32 - 1`; `.lo` adds `c` to the low 32 bits.
example : ([(0 : BitVec 32), 0x1ff, 0x200, 0xffffffff].map fun z =>
      (value .hi false u32 0xffffff 0xffffff z, value .lo false u32 0xffffff 0xffffff z))
    = [(0xfffffe00, 0xfe000001), (0xffffffff, 0xfe000200), (0, 0xfe000201),
       (0xfffffdff, 0xfe000000)] := by decide +kernel

-- `.lo.s32`: of `-2^23 * (2^23 - 1)` the low 32 bits are `0x800000`; the example of the
-- section, `mad24.lo.s32`, of `0xff800001`, `0x7fffff` and `0x12345678`.
example : (value .lo false s32 0xff800000 0x7fffff 0x7fffffff,
    value .lo false s32 0xff800001 0x7fffff 0x12345678) = (0x807fffff, 0x13345677) := by
  decide +kernel

-- Without `.sat`, `mad24` is `mul24` plus `c` (`Mad24.value_eq_mul24`); with it the sum is
-- limited where `mul24.hi` plus `c` wraps.
open PTX.Instructions in
example : (value .hi false s32 0xff800000 0xff800000 0x7fffffff,
    Mul24.Mode.hi.value s32 (0xff800000 : BitVec 32) 0xff800000 + 0x7fffffff,
    value .hi true s32 0xff800000 0xff800000 0x7fffffff)
    = (0xbfffffff, 0xbfffffff, 0x7fffffff) := by decide +kernel

-- `.lo` and integer `mad.lo` of the same type agree on 24-bit values
-- (`Mad24.lo_eq_mad_u32`, `Mad24.lo_eq_mad_s32`); `.hi` is not `mad.hi`.
open PTX.Instructions in
example : (value .lo false s32 0xff800000 0x7fffff 5,
    MadInt.value ⟨.lo, false, s32, .bucket, .bucket, .bucket, .bucket⟩ (0xff800000 : BitVec 32) 0x7fffff 5,
    value .hi false s32 0x7fffff 0x7fffff 5,
    MadInt.value ⟨.hi, false, s32, .bucket, .bucket, .bucket, .bucket⟩ (0x7fffff : BitVec 32) 0x7fffff 5)
    = (0x800005, 0x800005, 0x3fffff05, 0x4004) := by decide +kernel

-- Review, finding 1: the true extremes of the part of `.lo`, which the sixteen edges miss.
-- `256 * -2^23 = -2^31`, so `mad24.lo.s32 d, -8388608, 256, -1` is `0x7fffffff`;
-- `1961 * -5475481` has the low 32 bits `0x7fffffff`, and `257 * 16711935 = 2^32 - 1`.
example : (value .lo false s32 0xff800000 256 0xffffffff, value .lo false s32 1961 0xffac7367 0,
    value .lo false u32 257 16711935 0) = (0x7fffffff, 0x7fffffff, 0xffffffff) := by
  decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", "supported on all target architectures": a form names
its type, and nothing else. -/

open PTX.Instructions in
example : (Mad24.features ⟨.hi, true, s32, .bucket, .bucket, .bucket, .bucket⟩,
    Mad24.features ⟨.lo, false, u32, .bucket, .bucket, .bucket, .bucket⟩)
    = ([⟨".s32"⟩], [⟨".u32"⟩]) := by decide +kernel

/-- A kernel with one `mad24` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg s32 "%x", ins "mad24" mods [r "%x", r "%x", r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      (validOn v a ["lo", "u32"], validOn v a ["hi", "sat", "s32"]))
    = List.replicate 3 (true, true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.s32 %a, -8388608              // 0xff800000
1  mov.s32 %b, 8388607               // 0x7fffff
2  mad24.hi.sat.s32 %c, %a, %a, 2147483647   // 2^30 + 2^31 - 1, limited: 0x7fffffff
3  mad24.hi.s32 %d, %a, %a, 2147483647       // wraps: 0xbfffffff
4  mad24.hi.sat.s32 %e, %a, %b, -2147483648  // -2^30 + 2^7 - 2^31, limited: 0x80000000
5  mad24.lo.u32 %f, %b, 3, %d                // 0x17ffffd + 0xbfffffff: 0xc17ffffc
6  mad24.lo.s32 %b, %b, %b, %b               // the destination is a source: 0xff000001 + 0x7fffff
7  setp.eq.u32 %q, %b, 0                     // false
8  @%q mad24.lo.u32 %b, %a, %a, %b           // not executed, so it does not stop: %a,
                                             // 0xff800000, is no 24-bit value of .u32
```
-/

def regs : List Stmt :=
  [reg s32 "%a", reg s32 "%b", reg s32 "%c", reg s32 "%d", reg s32 "%e", reg u32 "%f",
   reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["s32"] [r "%a", neg 8388608], ins "mov" ["s32"] [r "%b", n 8388607],
   ins "mad24" ["hi", "sat", "s32"] [r "%c", r "%a", r "%a", n 2147483647],
   ins "mad24" ["hi", "s32"] [r "%d", r "%a", r "%a", n 2147483647],
   ins "mad24" ["hi", "sat", "s32"] [r "%e", r "%a", r "%b", neg 2147483648],
   ins "mad24" ["lo", "u32"] [r "%f", r "%b", n 3, r "%d"],
   ins "mad24" ["lo", "s32"] [r "%b", r "%b", r "%b", r "%b"],
   ins "setp" ["eq", "u32"] [r "%q", r "%b", n 0],
   ins "mad24" ["lo", "u32"] [r "%b", r "%a", r "%a", r "%b"] (gd "%q")]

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
          (th.readReg ⟨k, ⟨[s32, s32, s32, s32, s32, u32].getD k u32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0xff800000, some 0xff800000, some 0x7fffffff, some 0xbfffffff,
    some 0x80000000, some 0xc17ffffc] := by
  decide +kernel

/-! ### A source that is not a 24-bit value

As for `mul24`, the section gives no result where `a` or `b`, as it is read, is not a 24-bit
value of the type (`Mul24.is24`). A constant that is none the decoder refuses, naming the
source; with a register that holds none the form decodes, and its program stops as
unsupported naming the first source that is none (`Mad24.behaves_exec_wide_a`,
`Mad24.behaves_exec_wide_b`). `c` is any 32-bit value.

```
0  mov.u32 %a, A
1  mad24.MODE.T %a, %a, 1, %a     or     mad24.MODE.T %a, 1, %a, %a
```
-/

/-- What the decoder of `mad24` says of `mad24.lo.u32` with these operands: `accepted`, or
the reason it gives for `unsupported`. -/
def decodeWhy (mods : List String) (ops : List LAtom) : String :=
  let i : LInstr := ⟨"mad24", mods, ops.map OperandOf.atom, false⟩
  match PTX.Instructions.Mad24.decode i with
  | .error (.unsupported why) => why
  | .ok _ => "accepted"
  | .error _ => "other"

/-- A `.u32` register, and a component of a `.v2 .s32` register. -/
def dr : LAtom := .reg ⟨0, ⟨u32, 1⟩⟩
def dv : LAtom := .reg ⟨1, ⟨s32, 2⟩⟩ (some 1)

-- The decoder names the constant: `a` where `a` is none (whatever `b` is), else `b`; a `c`
-- of any 32 bits is accepted, and so is one with bits above 32, read as its low 32 bits. A
-- component as destination of `.sat` is refused (D2) before the constants are looked at.
open PTX.Instructions in
example : ([(["lo", "u32"], [dr, .imm (.u64 0x1000000), dr, dr]),
      (["lo", "u32"], [dr, dr, .imm (.s64 (-1)), dr]),
      (["lo", "u32"], [dr, .imm (.u64 5), .imm (.u64 0x1000000), dr]),
      (["lo", "u32"], [dr, dr, dr, .imm (.s64 (-1))]),
      (["lo", "u32"], [dr, dr, dr, .imm (.u64 0x100000005)]),
      (["hi", "sat", "s32"], [dr, .imm (.u64 0x800000), dr, dr]),
      (["hi", "sat", "s32"], [dr, .imm (.s64 (-0x800000)), dr, .imm (.u64 0x80000000)]),
      (["hi", "sat", "s32"], [dv, .imm (.u64 0x800000), dr, dr]),
      (["hi", "s32"], [dv, dr, dr, dr])].map fun (mods, ops) => decodeWhy mods ops)
    = [Mad24.wideReason "a", Mad24.wideReason "b", Mad24.wideReason "b", "accepted",
       "accepted", Mad24.wideReason "a", "accepted",
       "mad24.hi.sat.s32: a component of a vector register as destination", "accepted"] := by
  decide +kernel

/-- The module with `A` in `%a`, which is `a`, or `b` with `first` false, and `c`. -/
def wideModule (mods : List String) (a : Nat) (first : Bool := true) : Module :=
  modOf [kernel [reg u32 "%a", ins "mov" ["u32"] [r "%a", n a],
    ins "mad24" mods
      (if first then [r "%a", r "%a", n 1, r "%a"] else [r "%a", n 1, r "%a", r "%a"]), ret]]

/-- How the run ended: with this value in `%a`, or stopped as unsupported for this reason. -/
inductive Outcome where
  | value (v : Nat)
  | stopped (why : String)
deriving DecidableEq

/-- After the two instructions, run by one thread: `%a`, or `stopped` if the program stopped
as unsupported; nothing if the module is not valid or the run stops otherwise. -/
def wideResult (mods : List String) (a : Nat) (first : Bool := true) : Option Outcome :=
  ((PTX.Instructions.checkModule (wideModule mods a first)).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (List.replicate 2 ⟨0, 0⟩) ⟨M, []⟩ with
    | .ok s => ((s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨0, ⟨u32, 1⟩⟩).map fun v => .value v.toNat)
    | .error (.failed (.unsupported why)) => some (.stopped why)
    | .error _ => none

-- `0x800000` is `2^23` with `.u32` (`.lo`: `2^23 + 2^23`) and no 24-bit value with `.s32`;
-- `0xff800000` is `-2^23` with `.s32` (`.hi.sat`: the high part of `-2^23` is `0xffffff80`,
-- plus `c`, `-2^23`, is `-2^23 - 2^7`) and none with `.u32`; `0x1000000` is none with
-- either. The program names the source.
open PTX.Instructions in
example : (wideResult ["lo", "u32"] 0x800000, wideResult ["lo", "s32"] 0x800000,
    wideResult ["hi", "sat", "s32"] 0xff800000, wideResult ["hi", "u32"] 0xff800000,
    wideResult ["lo", "u32"] 0x1000000, wideResult ["hi", "sat", "s32"] 0x1000000 false)
    = (some (.value 0x1000000), some (.stopped (Mad24.wideReason "a")),
       some (.value 0xff7fff80), some (.stopped (Mad24.wideReason "a")),
       some (.stopped (Mad24.wideReason "a")), some (.stopped (Mad24.wideReason "b"))) := by
  decide +kernel

end PTX.Tests.Instructions.Mad24
