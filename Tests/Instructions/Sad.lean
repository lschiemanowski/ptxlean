module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `sad` (9.7.1.8)

What the decoder of `PTXLean/Instructions/Sad.lean` says, with one example for each probe on
`sad` of `scripts/probes/instructions.sh`, under the same name (`Tests/Instructions/Common.lean`
says how to read them); what the forms compute, at the edges of the types; where the block and
"the absolute value of a-b" taken in the type differ; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/SadVectors.lean`, which
`scripts/probes/sad-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Sad

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .u16, .u32, .u64, .s16, .s32, .s64 }`, one modifier. `ptxas` refuses every other type ("Unexpected instruction types specified for 'sad'", "Unknown modifier") and every other modifier ("Illegal modifier", "Comparison qualifier is not allowed", "Illegal rounding modifier", "Vector qualifier is not allowed"). -/

-- sad-u16
example : verdict (ins "sad" ["u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- sad-u32
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- sad-u64
example : verdict (ins "sad" ["u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- sad-s16
example : verdict (ins "sad" ["s16"] [r "%sh", r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- sad-s32
example : verdict (ins "sad" ["s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- sad-s64
example : verdict (ins "sad" ["s64"] [r "%bd", r "%d", r "%bd", r "%d"])
    = .accepted := by decide +kernel
-- sad-example: the example of the section, `sad.s32 d,a,b,c;`
example : verdict (ins "sad" ["s32"] [r "%s", r "%r", r "%r2", r "%br"])
    = .accepted := by decide +kernel
-- sad-example-running-sum: the example of the section, `sad.u32 d,a,b,d; // running sum`
example : verdict (ins "sad" ["u32"] [r "%r", r "%r2", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- sad-b16
example : verdict (ins "sad" ["b16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- sad-b32
example : verdict (ins "sad" ["b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- sad-b64
example : verdict (ins "sad" ["b64"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- sad-u8
example : verdict (ins "sad" ["u8"] [r "%h", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- sad-s8
example : verdict (ins "sad" ["s8"] [r "%h", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- sad-f16
example : verdict (ins "sad" ["f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- sad-f32
example : verdict (ins "sad" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sad-f64
example : verdict (ins "sad" ["f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- sad-pred
example : verdict (ins "sad" ["pred"] [r "%p", r "%p", r "%p2", r "%p"])
    = .invalid := by decide +kernel
-- sad-u16x2
example : verdict (ins "sad" ["u16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- sad-s16x2
example : verdict (ins "sad" ["s16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- sad-u8x4
example : verdict (ins "sad" ["u8x4"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- sad-u128
example : verdict (ins "sad" ["u128"] [r "%q", r "%q", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- sad-no-type
example : verdict (ins "sad" [] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-type-twice
example : verdict (ins "sad" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-two-types
example : verdict (ins "sad" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-sat
example : verdict (ins "sad" ["sat", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-sat-last
example : verdict (ins "sad" ["s32", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- sad-hi
example : verdict (ins "sad" ["hi", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-lo
example : verdict (ins "sad" ["lo", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- sad-lo-last
example : verdict (ins "sad" ["u32", "lo"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-wide
example : verdict (ins "sad" ["wide", "u32"] [r "%d", r "%r", r "%r2", r "%d"])
    = .invalid := by decide +kernel
-- sad-cc
example : verdict (ins "sad" ["cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-rounded
example : verdict (ins "sad" ["rn", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-ftz
example : verdict (ins "sad" ["ftz", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- sad-relu
example : verdict (ins "sad" ["relu", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- sad-vector
example : verdict (ins "sad" ["v2", "u32"] [r "%w", r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel

/-! ### Operands

`a`, `b`, `c` and `d` have the type of the instruction: a register of an integer or bit-size type of its size (5.2.1), a component of a vector register of such a type, or, as a source, an integer constant. -/

-- sad-bits-registers
example : verdict (ins "sad" ["u32"] [r "%br", r "%br", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- sad-signed-unsigned-16
example : verdict (ins "sad" ["s16"] [r "%h", r "%bh", r "%sh", r "%h"])
    = .accepted := by decide +kernel
-- sad-narrow-source
example : verdict (ins "sad" ["u32"] [r "%r", r "%h", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-wide-addend
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- sad-wide-destination
example : verdict (ins "sad" ["u32"] [r "%d", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-wide-addend-16
example : verdict (ins "sad" ["u16"] [r "%h", r "%h", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- sad-byte-addend
example : verdict (ins "sad" ["u16"] [r "%h", r "%h", r "%h", r "%b"])
    = .invalid := by decide +kernel
-- sad-b128-register
example : verdict (ins "sad" ["u64"] [r "%q", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- sad-predicate-addend
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- sad-float-register
example : verdict (ins "sad" ["u32"] [r "%r", r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-float-addend
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- sad-float-destination
example : verdict (ins "sad" ["u32"] [r "%f", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-double-addend
example : verdict (ins "sad" ["u64"] [r "%d", r "%d", r "%d", r "%fd"])
    = .invalid := by decide +kernel
-- sad-half-addend
example : verdict (ins "sad" ["u16"] [r "%h", r "%h", r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- sad-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "sad" ["u32"] [r "%r", r "%hx", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-half-pair-addend: STRICTER
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- sad-half-pair-destination: STRICTER
example : verdict (ins "sad" ["s32"] [r "%hx", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- sad-constants
example : verdict (ins "sad" ["u32"] [r "%r", n 3, n 5, n 7])
    = .accepted := by decide +kernel
-- sad-constants-16: the low 16 bits of 70000: 4464
example : verdict (ins "sad" ["s16"] [r "%sh", neg 7, n 70000, neg 1])
    = .accepted := by decide +kernel
-- sad-constant-addend: the low 32 bits: 1
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", n 0x100000001])
    = .accepted := by decide +kernel
-- sad-negative-constant
example : verdict (ins "sad" ["u64"] [r "%d", neg 1, r "%d", r "%d"])
    = .accepted := by decide +kernel
-- sad-warp-size
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- sad-float-constant
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- sad-single-constant
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- sad-double-constant
example : verdict (ins "sad" ["u64"] [r "%d", r "%d", r "%d", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- sad-component-sources
example : verdict (ins "sad" ["u32"] [r "%r", sel "%v" 0, sel "%v" 1, sel "%v" 2])
    = .accepted := by decide +kernel
-- sad-component-destination
example : verdict (ins "sad" ["u32"] [sel "%v" 3, r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- sad-component-64
example : verdict (ins "sad" ["u64"] [sel "%vd" 0, sel "%vd" 1, r "%d", sel "%vd" 0])
    = .accepted := by decide +kernel
-- sad-component-16
example : verdict (ins "sad" ["u16"] [sel "%vh" 1, sel "%vh" 0, n 7, r "%h"])
    = .accepted := by decide +kernel
-- sad-component-bits
example : verdict (ins "sad" ["s32"] [r "%r", r "%r", r "%r", sel "%vb" 0])
    = .accepted := by decide +kernel
-- sad-component-float
example : verdict (ins "sad" ["u32"] [r "%r", sel "%vb" 1, sel "%vf" 0, r "%r"])
    = .invalid := by decide +kernel
-- sad-bucket
example : verdict (ins "sad" ["u32"] [.atom .bucket, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-special-register
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- sad-not-predicate
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- sad-three-operands
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-five-operands
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-address-operand
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- sad-vector-operand
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- sad-vector-register
example : verdict (ins "sad" ["u32"] [r "%w", r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- sad-variable
example : verdict (ins "sad" ["u64"] [r "%d", r "%d", r "%d", r "g"])
    = .invalid := by decide +kernel
-- sad-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "sad" ["u64"] [r "%d", r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- sad-variable-offset-32: STRICTER
example : verdict (ins "sad" ["u32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r", r "%r"])
    = .invalid := by decide +kernel
-- sad-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "sad" ["u64"] [r "%d", r "%d", r "inc", r "%d"])
    = .invalid := by decide +kernel
-- sad-kernel: STRICTER
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- sad-guard
example : verdict (ins "sad" ["u32"] [r "%r", r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- sad-guard-negated
example : verdict (ins "sad" ["s64"] [r "%d", r "%d", r "%bd", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- sad-guard-running-sum
example : verdict (ins "sad" ["u32"] [r "%r", r "%r2", r "%br", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- sad-guard-component-source
example : verdict (ins "sad" ["u32"] [r "%r", sel "%v" 0, r "%r", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- sad-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/sad.py`).
example : verdict (ins "sad" ["u32"] [sel "%v" 1, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- sad-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "sad" ["s32"] [sel "%v" 0, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- sad-guard-16-component: DEVICE: D1
example : verdict (ins "sad" ["u16"] [sel "%vh" 1, r "%h", r "%h", r "%h"] (gd "%p" true))
    = .undefined := by decide +kernel
-- sad-guard-64-component: DEVICE: D1
example : verdict (ins "sad" ["s64"] [sel "%vd" 0, r "%d", r "%d", r "%d"] (gd "%p"))
    = .undefined := by decide +kernel
-- sad-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "sad" ["u32"] [sel "%v" 1, r "%f", r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

"d = c + ((a<b) ? b-a : a-b);": `a<b` in the type, signed for a signed type; the difference
and the sum modulo `2^n`. -/

/-- The value of `sad.t` for three operands. -/
def value (t : DataType) (x y z : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.Sad.value t x y z

-- The examples of the section, on the inputs the probe runs them with (`scripts/probes/sad.py`):
-- `sad.s32` of -7, 5 and 100 is 112; the running sum `sad.u32 d,a,b,d` of 3, 10 and 1000 is
-- 1007.
example : (value s32 (0xfffffff9 : BitVec 32) 5 100, value u32 (3 : BitVec 32) 10 1000)
    = (112, 1007) := by decide +kernel

-- Unsigned: the absolute difference of the numbers, plus `c`, modulo `2^n`.
example : (value u32 (10 : BitVec 32) 3 1000, value u16 (0 : BitVec 16) 0xffff 1,
    value u64 (0xffffffffffffffff : BitVec 64) 0 1, value u32 (0x80000000 : BitVec 32) 0x7fffffff 0,
    value u16 (0x7fff : BitVec 16) 0x8000 0xfffe, value u32 (0xffffffff : BitVec 32) 0xffffffff 5)
    = (1007, 0, 0, 1, 0xffff, 5) := by decide +kernel

-- Signed: `a<b` as signed numbers. The largest and the smallest number differ by `2^n - 1`,
-- which does not fit the type; the block gives it modulo `2^n`, all ones, where the unsigned
-- type gives 1 for the same bits.
example : (value s32 (0x80000000 : BitVec 32) 0x7fffffff 0, value s32 (0x7fffffff : BitVec 32) 0x80000000 0,
    value s16 (0x7fff : BitVec 16) 0x8000 0, value s16 (0x8000 : BitVec 16) 0x7fff 1,
    value s64 (0x7fffffffffffffff : BitVec 64) 0x8000000000000000 1,
    value s64 (0x8000000000000000 : BitVec 64) 0x8000000000000001 0x7fffffffffffffff)
    = (0xffffffff, 0xffffffff, 0xffff, 0, 0, 0x8000000000000000) := by decide +kernel
-- -1 and 1 differ by 2; the smallest number and 0 by `2^(n-1)`, whose bits are those of the
-- smallest number.
example : (value s16 (0xffff : BitVec 16) 1 0, value s32 (0 : BitVec 32) 0x80000000 0,
    value s64 (0x8000000000000000 : BitVec 64) 0 0)
    = (2, 0x80000000, 0x8000000000000000) := by decide +kernel

/-! ### "The absolute value of a-b"

The block takes the absolute value of the exact difference: `Sad.toNat_valueW_false` (the
unsigned types) and `Sad.toInt_valueW_true` (the signed types) prove that it is that plus `c`,
modulo `2^n`. Read as the absolute value of `a-b` taken in the type (as integer `abs` takes it,
`AbsInt.value`), it is the same where `a-b` fits the type (`Sad.valueW_true_eq_abs`), and where
it does not, it can differ: of the largest and the smallest number the difference in the type
is -1, whose absolute value is 1, where the block gives `2^n - 1`. Where the difference is
`2^(n-1)`, which does not fit either, the two agree. The definition is the block. -/

/-- `c` plus the absolute value of `a-b` taken in the type. -/
def absOfDifference (t : DataType) (x y z : BitVec t.width) : BitVec t.width :=
  z + PTX.Instructions.AbsInt.value t (x - y)

example : (value s32 (0x7fffffff : BitVec 32) 0x80000000 0,
      absOfDifference s32 (0x7fffffff : BitVec 32) 0x80000000 0,
      value s16 (0x8000 : BitVec 16) 0x7fff 0, absOfDifference s16 (0x8000 : BitVec 16) 0x7fff 0)
    = (0xffffffff, 1, 0xffff, 1) := by decide +kernel
example : (value s32 (0 : BitVec 32) 0x80000000 0, absOfDifference s32 (0 : BitVec 32) 0x80000000 0)
    = (0x80000000, 0x80000000) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", "supported on all target architectures": a form names
its type, and nothing else. -/

open PTX.Instructions in
example : [u16, u32, u64, s16, s32, s64].map
      (fun t => Sad.features ⟨t, .bucket, .bucket, .bucket, .bucket⟩)
    = [[⟨".u16"⟩], [⟨".u32"⟩], [⟨".u64"⟩], [⟨".s16"⟩], [⟨".s32"⟩], [⟨".s64"⟩]] := by decide +kernel

/-- A kernel with one `sad` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) (name : String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", ins "sad" [name] [r "%x", r "%x", r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      [(u16, "u16"), (u32, "u32"), (u64, "u64"), (s16, "s16"), (s32, "s32"), (s64, "s64")].map
        fun (t, name) => validOn v a t name)
    = List.replicate 3 (List.replicate 6 true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 3
1  mov.u32 %b, 10
2  mov.u32 %c, 1000
3  sad.u32 %c, %a, %b, %c        // the running sum of the section: 1000 + 7 = 1007
4  sad.u32 %c, %b, %a, %c        // 1007 + 7 = 1014
5  mov.s32 %d, -7
6  sad.s32 %e, %d, 5, 100        // the example of the section: 100 + 12 = 112
7  mov.s32 %f, 0x7fffffff
8  sad.s32 %g, %f, %h, 0         // %h = 0x80000000: 2^32 - 1, all ones
9  sad.u32 %i, %f, %h, 0         // the same bits, unsigned: 1
10 mov.u16 %j, 0xffff
11 sad.u16 %j, %j, 0, 1          // 0xffff + 1: 0
12 setp.eq.u32 %q, %c, 0         // false
13 @%q sad.u32 %c, %c, %c, %c    // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg u32 "%b", reg u32 "%c", reg s32 "%d", reg s32 "%e", reg s32 "%f",
   reg s32 "%g", reg s32 "%h", reg u32 "%i", reg u16 "%j", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 3], ins "mov" ["u32"] [r "%b", n 10],
   ins "mov" ["u32"] [r "%c", n 1000],
   ins "sad" ["u32"] [r "%c", r "%a", r "%b", r "%c"],
   ins "sad" ["u32"] [r "%c", r "%b", r "%a", r "%c"],
   ins "mov" ["s32"] [r "%d", neg 7],
   ins "sad" ["s32"] [r "%e", r "%d", n 5, n 100],
   ins "mov" ["s32"] [r "%f", n 0x7fffffff],
   ins "sad" ["s32"] [r "%g", r "%f", r "%h", n 0],
   ins "sad" ["u32"] [r "%i", r "%f", r "%h", n 0],
   ins "mov" ["u16"] [r "%j", n 0xffff],
   ins "sad" ["u16"] [r "%j", r "%j", n 0, n 1],
   ins "setp" ["eq", "u32"] [r "%q", r "%c", n 0],
   ins "sad" ["u32"] [r "%c", r "%c", r "%c", r "%c"] (gd "%q")]

def kernelModule : Module :=
  modOf [kernel (regs ++ [ins "mov" ["s32"] [r "%h", neg 0x80000000]] ++ body ++ [ret])]

/-- The registers 0 to 9 (`%a` to `%j`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate (body.length + 1) ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 10).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[u32, u32, u32, s32, s32, s32, s32, s32, u32, u16].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 3, some 10, some 1014, some 0xfffffff9, some 112, some 0x7fffffff,
    some 0xffffffff, some 0x80000000, some 1, some 0] := by
  decide +kernel

end PTX.Tests.Instructions.Sad
