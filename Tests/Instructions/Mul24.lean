module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `mul24` (9.7.1.6)

What the decoder of `PTXLean/Instructions/Mul24.lean` says, with one example for each probe
on `mul24` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; which
sources are 24-bit values; and kernels, stepped, one of which stops.

What the device gives for the forms is in `Tests/Instructions/Mul24Vectors.lean`, which
`scripts/probes/mul24-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Mul24

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Modes and types

`.mode = { .hi, .lo }` and `.type = { .u32, .s32 }`, a mode and then a type, once each. -/

-- mul24-hi-u32
example : verdict (ins "mul24" ["hi", "u32"] [r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- mul24-hi-s32
example : verdict (ins "mul24" ["hi", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mul24-lo-u32
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- mul24-lo-s32: the example of the section, `mul24.lo.s32 d,a,b;`
example : verdict (ins "mul24" ["lo", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mul24-u64: `.type = { .u32, .s32 }`; ptxas: "Unexpected instruction types specified for 'mul24.lo'"
example : verdict (ins "mul24" ["lo", "u64"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- mul24-s64
example : verdict (ins "mul24" ["lo", "s64"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- mul24-b32
example : verdict (ins "mul24" ["lo", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mul24-u16
example : verdict (ins "mul24" ["lo", "u16"] [r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- mul24-s16
example : verdict (ins "mul24" ["lo", "s16"] [r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- mul24-u8
example : verdict (ins "mul24" ["lo", "u8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- mul24-b64
example : verdict (ins "mul24" ["lo", "b64"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mul24-f32
example : verdict (ins "mul24" ["lo", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mul24-pred
example : verdict (ins "mul24" ["lo", "pred"] [r "%p", r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- mul24-wide: `.mode = { .hi, .lo }`; ptxas: "Unknown modifier '.wide'"
example : verdict (ins "mul24" ["wide", "u32"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-wide-32
example : verdict (ins "mul24" ["wide", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-no-mode: the mode is required
example : verdict (ins "mul24" ["u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-no-type
example : verdict (ins "mul24" ["lo"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-no-modifier
example : verdict (ins "mul24" [] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-type-first: the mode comes before the type
example : verdict (ins "mul24" ["u32", "lo"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-two-modes
example : verdict (ins "mul24" ["lo", "hi", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-type-twice
example : verdict (ins "mul24" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-two-types
example : verdict (ins "mul24" ["lo", "u32", "s32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-hi-sat: `mad24` has `.hi.sat.s32`, `mul24` does not
example : verdict (ins "mul24" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mul24-cc
example : verdict (ins "mul24" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-rounded
example : verdict (ins "mul24" ["lo", "rn", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-ftz
example : verdict (ins "mul24" ["lo", "ftz", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel

/-! ### Operands

"All operands are of the same type and size": registers of an integer or bit-size type of 32 bits (5.2.1), components of vector registers of such a type, and integer constants. -/

-- mul24-bits-registers
example : verdict (ins "mul24" ["lo", "u32"] [r "%br", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- mul24-signed-unsigned
example : verdict (ins "mul24" ["hi", "s32"] [r "%r", r "%br", r "%s"])
    = .accepted := by decide +kernel
-- mul24-unsigned-signed
example : verdict (ins "mul24" ["hi", "u32"] [r "%s", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- mul24-wide-destination
example : verdict (ins "mul24" ["lo", "u32"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-wide-source
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%d", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-bits64-source
example : verdict (ins "mul24" ["hi", "s32"] [r "%s", r "%s", r "%bd"])
    = .invalid := by decide +kernel
-- mul24-narrow-source
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%h", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-narrow-destination
example : verdict (ins "mul24" ["lo", "u32"] [r "%h", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-float-register
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%f", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-float-destination
example : verdict (ins "mul24" ["lo", "u32"] [r "%f", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-predicate-source
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%p", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%hx", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-constants
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", n 3, n 5])
    = .accepted := by decide +kernel
-- mul24-negative-constant
example : verdict (ins "mul24" ["hi", "s32"] [r "%s", neg 7, r "%s"])
    = .accepted := by decide +kernel
-- mul24-constant-beyond-24: PART: 2^24 is no 24-bit value, and the section gives no result for it (`Mul24.constant24`)
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", n 16777216])
    = .undefined := by decide +kernel
-- mul24-constant-first-beyond-24: PART
example : verdict (ins "mul24" ["hi", "u32"] [r "%r", n 16777216, r "%r"])
    = .undefined := by decide +kernel
-- mul24-negative-constant-u32: PART: -1 is `0xffffffff` for `.u32`, no 24-bit value
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", neg 1])
    = .undefined := by decide +kernel
-- mul24-constant-s32-bit23: PART: 2^23 is a 24-bit value of `.u32` and not of `.s32`
example : verdict (ins "mul24" ["lo", "s32"] [r "%s", r "%s", n 8388608])
    = .undefined := by decide +kernel
-- mul24-constant-u32-bit23
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", n 8388608])
    = .accepted := by decide +kernel
-- mul24-constant-s32-min: -2^23, the smallest 24-bit value of `.s32`
example : verdict (ins "mul24" ["hi", "s32"] [r "%s", neg 8388608, r "%s"])
    = .accepted := by decide +kernel
-- mul24-constant-beyond-not-ptx: the operands are checked before the constants
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%f", n 16777216])
    = .invalid := by decide +kernel
-- mul24-constant-beyond-32: a constant is cut to the type, its low 32 bits: 5
example : verdict (ins "mul24" ["lo", "s32"] [r "%s", r "%s", n 4294967301])
    = .accepted := by decide +kernel
-- mul24-warp-size
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", .const .warpSize, r "%r"])
    = .accepted := by decide +kernel
-- mul24-float-constant
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- mul24-single-constant
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- mul24-component-source
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", sel "%v" 0, sel "%v" 3])
    = .accepted := by decide +kernel
-- mul24-component-source-v2
example : verdict (ins "mul24" ["hi", "s32"] [r "%s", sel "%w" 1, sel "%vb" 0])
    = .accepted := by decide +kernel
-- mul24-component-destination
example : verdict (ins "mul24" ["hi", "u32"] [sel "%v" 2, r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- mul24-component-destination-wide
example : verdict (ins "mul24" ["lo", "u32"] [sel "%vd" 0, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-bucket: ptxas: "Result discard mode is not allowed for instruction 'mul24.lo'"
example : verdict (ins "mul24" ["lo", "u32"] [.atom .bucket, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-special-register
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%laneid", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-not-predicate
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", .atom (.not "%p"), r "%r2"])
    = .invalid := by decide +kernel
-- mul24-two-operands
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-four-operands
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mul24-vector-register
example : verdict (ins "mul24" ["lo", "u32"] [r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- mul24-address-operand
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r2"])
    = .invalid := by decide +kernel
-- mul24-variable
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "g", r "%r2"])
    = .invalid := by decide +kernel
-- mul24-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r2"])
    = .invalid := by decide +kernel
-- mul24-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", r "inc"])
    = .invalid := by decide +kernel
-- mul24-kernel: STRICTER
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "k", r "%r2"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- mul24-guard
example : verdict (ins "mul24" ["lo", "u32"] [r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- mul24-guard-negated
example : verdict (ins "mul24" ["hi", "s32"] [r "%s", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- mul24-guard-component-source
example : verdict (ins "mul24" ["hi", "u32"] [r "%r", sel "%v" 1, r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- mul24-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/mul24.py`).
example : verdict (ins "mul24" ["lo", "u32"] [sel "%w" 1, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- mul24-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "mul24" ["hi", "s32"] [sel "%w" 0, r "%s", r "%s"] (gd "%p" true))
    = .undefined := by decide +kernel
-- mul24-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "mul24" ["lo", "u32"] [sel "%w" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

-- Every `mul24` is this file's: no other section has the opcode, and integer `mul` claims
-- none.
open PTX.Instructions in
example : (MulInt.claims { opcode := "mul24", mods := ["lo", "u32"] }) = false := by decide +kernel

/-! ### Which sources are 24-bit values

"the product of two 24-bit integer values held in 32-bit source registers": for `.u32` a
number 0..2^24-1, whose bits 31..24 are 0; for `.s32` a number -2^23..2^23-1, whose bits
31..24 are copies of the bit 23. -/

open PTX.Instructions.Mul24 in
example : ([(0 : BitVec 32), 0xffffff, 0x800000, 0x1000000, 0xff800000, 0xffffffff].map (is24 u32),
    [(0 : BitVec 32), 0x7fffff, 0xff800000, 0xffffffff, 0x800000, 0xffffff, 0xff7fffff,
      0x1000000, 0x80000000].map (is24 s32))
    = ([true, true, true, false, false, false],
       [true, true, true, true, false, false, false, false, false]) := by decide +kernel

/-! ### What the forms compute

"t = a * b; d = t<47..16>; // for .hi variant; d = t<31..0>; // for .lo variant", with `t`
the 48-bit product. For `.s32` it is the 48-bit two's complement of the product, so `.hi`
is not the high half of `mul.hi.s32`: of `0x7fffff * 0x7fffff = 0x3fffff000001` it is
`0x3fffff00`, where `mul.hi.s32` gives `0x3fff`. -/

/-- The value of `mul24.mode.t` for two operands. -/
def value (mode : PTX.Instructions.Mul24.Mode) (t : DataType) (x y : BitVec t.width) :
    BitVec t.width :=
  mode.value t x y

-- The edges of `.s32`: `0x7fffff * 0x7fffff = 0x3fffff000001`, `-0x800000 * -0x800000 =
-- 2^46 = 0x400000000000`, `-0x800000 * 0x7fffff = -0x3fffff800000`, whose 48 bits are
-- `0xc00000800000`, and `-1 * 1 = -1`, 48 bits of ones.
example : ([((0x7fffff : BitVec 32), (0x7fffff : BitVec 32)), (0xff800000, 0xff800000),
      (0xff800000, 0x7fffff), (0xffffffff, 1)].map fun (x, y) =>
        (value .hi s32 x y, value .lo s32 x y))
    = [(0x3fffff00, 0xff000001), (0x40000000, 0), (0xc0000080, 0x800000),
       (0xffffffff, 0xffffffff)] := by decide +kernel

-- `.u32`: `0xffffff * 0xffffff = 0xfffffe000001`; `0x800000` is `2^23` here, and `-2^23`
-- with `.s32`.
example : ([((0xffffff : BitVec 32), (0xffffff : BitVec 32)), (0x800000, 0x800000),
      (0x7fffff, 3)].map fun (x, y) => (value .hi u32 x y, value .lo u32 x y))
    = [(0xfffffe00, 0xfe000001), (0x40000000, 0), (0x17f, 0x17ffffd)] := by decide +kernel

-- `.hi` and `mul.hi.s32` of the same 24-bit values.
open PTX.Instructions in
example : (value .hi s32 (0x7fffff : BitVec 32) 0x7fffff,
    IntArith.Mode.hi.value s32 (0x7fffff : BitVec 32) 0x7fffff) = (0x3fffff00, 0x3fff) := by
  decide +kernel

-- `.lo` and `mul.lo` of the same type agree on 24-bit values (`Mul24.lo_eq_mul_u32`,
-- `Mul24.lo_eq_mul_s32`).
open PTX.Instructions in
example : (value .lo s32 (0xff800000 : BitVec 32) 0x7fffff,
    IntArith.Mode.lo.value s32 (0xff800000 : BitVec 32) 0x7fffff) = (0x800000, 0x800000) := by
  decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", "supported on all target architectures": a form names
its type, and nothing else. -/

open PTX.Instructions in
example : (Mul24.features ⟨.hi, s32, .bucket, .bucket, .bucket⟩,
    Mul24.features ⟨.lo, u32, .bucket, .bucket, .bucket⟩)
    = ([⟨".s32"⟩], [⟨".u32"⟩]) := by decide +kernel

/-- A kernel with one `mul24` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%x", ins "mul24" mods [r "%x", r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      (validOn v a ["lo", "u32"], validOn v a ["hi", "s32"]))
    = List.replicate 3 (true, true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0x7fffff
1  mov.s32 %b, -8388608              // 0xff800000
2  mul24.hi.s32 %c, %a, %b           // -0x800000 * 0x7fffff: 0xc0000080
3  mul24.lo.s32 %d, %a, %b           // 0x800000
4  mul24.hi.u32 %e, %a, %a           // 0x3fffff00
5  mul24.lo.u32 %f, %a, 3            // a constant: 0x17ffffd
6  mul24.lo.u32 %a, %a, %a           // the destination is a source: 0xff000001
7  setp.eq.u32 %q, %a, 0             // false
8  @%q mul24.lo.u32 %a, %a, %b      // not executed, so it does not stop: %b, 0xff800000,
                                    // is no 24-bit value of .u32
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg s32 "%c", reg s32 "%d", reg u32 "%e", reg u32 "%f",
   reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0x7fffff], ins "mov" ["s32"] [r "%b", neg 8388608],
   ins "mul24" ["hi", "s32"] [r "%c", r "%a", r "%b"],
   ins "mul24" ["lo", "s32"] [r "%d", r "%a", r "%b"],
   ins "mul24" ["hi", "u32"] [r "%e", r "%a", r "%a"],
   ins "mul24" ["lo", "u32"] [r "%f", r "%a", n 3],
   ins "mul24" ["lo", "u32"] [r "%a", r "%a", r "%a"],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 0],
   ins "mul24" ["lo", "u32"] [r "%a", r "%a", r "%b"] (gd "%q")]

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
          (th.readReg ⟨k, ⟨[u32, s32, s32, s32, u32, u32].getD k u32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0xff000001, some 0xff800000, some 0xc0000080, some 0x800000,
    some 0x3fffff00, some 0x17ffffd] := by
  decide +kernel

/-! ### A source that is not a 24-bit value

The section gives no result where a source, as it is read, is not a 24-bit value of the type
(`Mul24.is24`): it does not say what the instruction makes of the bits above 23. A constant
that is none the decoder refuses, naming the source (`Mul24.constant24`); with a register
that holds none the form decodes, and its program stops as unsupported naming the first
source that is none (`Mul24.behaves_exec_wide_a`, `Mul24.behaves_exec_wide_b`).

```
0  mov.u32 %a, A
1  mul24.MODE.T %a, %a, 1     or     mul24.MODE.T %a, 1, %a
```
-/

/-- What the decoder of `mul24` says of `mul24.lo.u32` with these operands: `accepted`, or
the reason it gives for `unsupported`. -/
def decodeWhy (ops : List LAtom) : String :=
  let i : LInstr := ⟨"mul24", ["lo", "u32"], ops.map OperandOf.atom, false⟩
  match PTX.Instructions.Mul24.decode i with
  | .error (.unsupported why) => why
  | .ok _ => "accepted"
  | .error _ => "other"

/-- A `.u32` register. -/
def dr : LAtom := .reg ⟨0, ⟨u32, 1⟩⟩

-- The decoder names the constant: `a` where `a` is none (whatever `b` is), else `b`. A
-- constant with bits above 32 is read as its low 32 bits: `0x100000005` is 5.
open PTX.Instructions in
example : [[dr, .imm (.u64 0x1000000), dr], [dr, dr, .imm (.s64 (-1))],
      [dr, .imm (.u64 5), .imm (.u64 0x1000000)],
      [dr, .imm (.u64 0x1000000), .imm (.u64 0x1000000)], [dr, .imm (.u64 0x100000005), dr]].map
      decodeWhy
    = [Mul24.wideReason "a", Mul24.wideReason "b", Mul24.wideReason "b", Mul24.wideReason "a",
       "accepted"] := by decide +kernel

/-- The module with `A` in `%a`, which is `a`, or `b` with `first` false. -/
def wideModule (mode t : String) (a : Nat) (first : Bool := true) : Module :=
  modOf [kernel [reg u32 "%a", ins "mov" ["u32"] [r "%a", n a],
    ins "mul24" [mode, t] (if first then [r "%a", r "%a", n 1] else [r "%a", n 1, r "%a"]), ret]]

/-- How the run ended: with this value in `%a`, or stopped as unsupported for this reason. -/
inductive Outcome where
  | value (v : Nat)
  | stopped (why : String)
deriving DecidableEq

/-- After the two instructions, run by one thread: `%a`, or `stopped` if the program stopped
as unsupported; nothing if the module is not valid or the run stops otherwise. -/
def wideResult (mode t : String) (a : Nat) (first : Bool := true) : Option Outcome :=
  ((PTX.Instructions.checkModule (wideModule mode t a first)).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (List.replicate 2 ⟨0, 0⟩) ⟨M, []⟩ with
    | .ok s => ((s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨0, ⟨u32, 1⟩⟩).map fun v => .value v.toNat)
    | .error (.failed (.unsupported why)) => some (.stopped why)
    | .error _ => none

-- `0x800000` is `2^23` with `.u32` and no 24-bit value with `.s32` (whose bits 31..24 would
-- be ones); `0xff800000` is `-2^23` with `.s32` and no 24-bit value with `.u32`; `0x1000000`
-- is none with either. The program names the source.
open PTX.Instructions in
example : (wideResult "lo" "u32" 0x800000, wideResult "lo" "s32" 0x800000,
    wideResult "hi" "s32" 0xff800000, wideResult "hi" "u32" 0xff800000,
    wideResult "lo" "u32" 0x1000000, wideResult "hi" "s32" 0x1000000 false)
    = (some (.value 0x800000), some (.stopped (Mul24.wideReason "a")), some (.value 0xffffff80),
       some (.stopped (Mul24.wideReason "a")), some (.stopped (Mul24.wideReason "a")),
       some (.stopped (Mul24.wideReason "b"))) := by decide +kernel

end PTX.Tests.Instructions.Mul24
