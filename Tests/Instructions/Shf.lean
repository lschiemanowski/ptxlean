module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `shf` (9.7.9.7)

What the decoder of `PTXLean/Instructions/Shf.lean` says, with one example for each probe
on `shf` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the shift amount, and that the code of the section and its description (the
64-bit value `b:a` shifted) agree; the uses the notes of the section give (a rotate, and
shifts of 128 bits); from which version and on which targets the forms are there; and a
kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/ShfVectors.lean`, which
`scripts/probes/shf-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Shf

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Modifiers

`shf.l.mode.b32` and `shf.r.mode.b32`, `.mode = { .clamp, .wrap }`: a direction, a mode
and the type, in this order, and no other modifier. -/

-- shf-l-clamp
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- shf-l-wrap
example : verdict (ins "shf" ["l", "wrap", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- shf-r-clamp
example : verdict (ins "shf" ["r", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- shf-r-wrap
example : verdict (ins "shf" ["r", "wrap", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- shf-example: the example of the section, `shf.l.clamp.b32 r3,r1,r0,16;`
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%br", r "%r", r "%r2", n 16])
    = .accepted := by decide +kernel
-- shf-no-mode: `ptxas`: "Clamp modifier required for instruction 'shf.l'"
example : verdict (ins "shf" ["l", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-no-direction
example : verdict (ins "shf" ["clamp", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-no-type
example : verdict (ins "shf" ["l", "clamp"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-no-modifier
example : verdict (ins "shf" [] [r "%r", r "%r", r "%r2", r "%r"]) = .invalid := by decide +kernel
-- shf-mode-first
example : verdict (ins "shf" ["clamp", "l", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-type-first
example : verdict (ins "shf" ["b32", "l", "clamp"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-type-before-mode: STRICTER: the syntax of 9.7.9.7 has the mode before the type,
--   `shf.l.mode.b32`
example : verdict (ins "shf" ["l", "b32", "clamp"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-r-type-before-mode: STRICTER
example : verdict (ins "shf" ["r", "b32", "wrap"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-two-modes
example : verdict (ins "shf" ["l", "wrap", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-two-directions
example : verdict (ins "shf" ["l", "r", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-type-twice
example : verdict (ins "shf" ["l", "clamp", "b32", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-other-direction
example : verdict (ins "shf" ["c", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-other-mode
example : verdict (ins "shf" ["l", "sat", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-cc
example : verdict (ins "shf" ["l", "clamp", "cc", "b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-u32
example : verdict (ins "shf" ["l", "clamp", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-s32
example : verdict (ins "shf" ["r", "wrap", "s32"] [r "%s", r "%s", r "%s", r "%r"])
    = .invalid := by decide +kernel
-- shf-b16
example : verdict (ins "shf" ["l", "clamp", "b16"] [r "%bh", r "%bh", r "%bh", r "%r"])
    = .invalid := by decide +kernel
-- shf-b64
example : verdict (ins "shf" ["l", "clamp", "b64"] [r "%bd", r "%bd", r "%bd", r "%r"])
    = .invalid := by decide +kernel
-- shf-f32
example : verdict (ins "shf" ["l", "clamp", "f32"] [r "%f", r "%f", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- shf-vector-modifier
example : verdict (ins "shf" ["l", "clamp", "v2", "b32"] [r "%w", r "%w", r "%w", r "%r"])
    = .invalid := by decide +kernel

/-! ### Registers

`d`, `a` and `b`: a register of any fundamental type of 32 bits. `c`, "the unsigned 32-bit
value": a register of an integer or bit type of 32 bits. -/

-- shf-mixed-registers
example : verdict (ins "shf" ["l", "wrap", "b32"] [r "%f", r "%hx", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- shf-float-registers
example : verdict (ins "shf" ["r", "clamp", "b32"] [r "%f", r "%f", r "%f", r "%r"])
    = .accepted := by decide +kernel
-- shf-half-pair-registers
example : verdict (ins "shf" ["r", "wrap", "b32"] [r "%hx", r "%hx", r "%hx", r "%r"])
    = .accepted := by decide +kernel
-- shf-signed-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .accepted := by decide +kernel
-- shf-bits-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%br"])
    = .accepted := by decide +kernel
-- shf-float-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- shf-half-pair-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%hx"])
    = .invalid := by decide +kernel
-- shf-component-sources
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", sel "%v" 0, sel "%v" 1, sel "%v" 2])
    = .accepted := by decide +kernel
-- shf-component-destination
example : verdict (ins "shf" ["r", "wrap", "b32"] [sel "%v" 3, r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- shf-component-bits
example : verdict (ins "shf" ["r", "wrap", "b32"]
      [sel "%vb" 0, sel "%vb" 1, sel "%vb" 0, sel "%vb" 1]) = .accepted := by decide +kernel
-- shf-wider-source
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%d", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-wider-second-source
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%bd", r "%r"])
    = .invalid := by decide +kernel
-- shf-wider-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%d"])
    = .invalid := by decide +kernel
-- shf-wider-destination
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%d", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-narrower-source
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%bh", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-narrower-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%h"])
    = .invalid := by decide +kernel
-- shf-byte-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%b"])
    = .invalid := by decide +kernel
-- shf-predicate-source
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%p", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-predicate-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .invalid := by decide +kernel
-- shf-predicate-destination
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%p", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-vector-register
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%w", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-vector-destination
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%w", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-special-register: special registers are "accessed through mov or cvt instructions"
--   (chapter 10)
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%laneid", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-special-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%laneid"])
    = .invalid := by decide +kernel
-- shf-bucket
example : verdict (ins "shf" ["l", "clamp", "b32"] [.atom .bucket, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-constant-destination
example : verdict (ins "shf" ["l", "clamp", "b32"] [n 0, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-not-source
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", .atom (.not "%p"), r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-not-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", .atom (.not "%p")])
    = .invalid := by decide +kernel

/-! ### Constants

An integer constant is cut to 32 bits, as any source. A floating-point constant is a
source of 32 bits as `a` or `b` (`0f...`), and not as `c`. -/

-- shf-negative-amount
example : verdict (ins "shf" ["r", "wrap", "b32"] [r "%r", r "%r", r "%r2", neg 1])
    = .accepted := by decide +kernel
-- shf-wide-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", n 0x100000000])
    = .accepted := by decide +kernel
-- shf-warp-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", .const .warpSize])
    = .accepted := by decide +kernel
-- shf-single-amount
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", r "%r", r "%r2", .const (.f32Bits 0x3F800000)]) = .invalid := by decide +kernel
-- shf-double-amount
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", r "%r", r "%r2", .const (.f64Bits 0x3FF0000000000000)]) = .invalid := by
  decide +kernel
-- shf-decimal-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", dec 1.5])
    = .invalid := by decide +kernel
-- shf-constant-sources
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", n 1, n 2, n 3])
    = .accepted := by decide +kernel
-- shf-negative-source
example : verdict (ins "shf" ["r", "clamp", "b32"] [r "%r", r "%r", neg 1, r "%r"])
    = .accepted := by decide +kernel
-- shf-wide-source
example : verdict (ins "shf" ["r", "clamp", "b32"] [r "%r", n 0x100000000, r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- shf-single-source
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", .const (.f32Bits 0x3F800000), r "%r2", r "%r"]) = .accepted := by decide +kernel
-- shf-single-second-source
example : verdict (ins "shf" ["l", "wrap", "b32"]
      [r "%r", r "%r", .const (.f32Bits 0xBF800000), r "%r"]) = .accepted := by decide +kernel
-- shf-double-source
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", .const (.f64Bits 0x3FF0000000000000), r "%r2", r "%r"]) = .invalid := by
  decide +kernel
-- shf-decimal-source
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", dec 1.5, r "%r2", r "%r"])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- shf-three-operands
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- shf-five-operands
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- shf-address-operand
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", .brackets [.atom (.ident "%r")], r "%r2", r "%r"]) = .invalid := by decide +kernel
-- shf-vector-operand
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r2", r "%r"]) = .invalid := by
  decide +kernel
-- shf-variable
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "g", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-variable-second-source
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "g", r "%r"])
    = .invalid := by decide +kernel
-- shf-variable-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "g"])
    = .invalid := by decide +kernel
-- shf-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1,
--   9.7.10.3)
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", .atom (.sum "g" (.int 4)), r "%r2", r "%r"]) = .invalid := by decide +kernel
-- shf-variable-offset-second-source: STRICTER
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", r "%r", .atom (.sum "g" (.int 4)), r "%r"]) = .invalid := by decide +kernel
-- shf-variable-offset-amount: STRICTER
example : verdict (ins "shf" ["l", "clamp", "b32"]
      [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))]) = .invalid := by decide +kernel
-- shf-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "inc", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- shf-kernel: STRICTER: the address of the entry function is an operand of `mov`
--   (9.7.10.3). `k` is the kernel the instruction is in.
example : verdict (ins "shf" ["r", "wrap", "b32"] [r "%r", r "%r", r "k", r "%r"])
    = .invalid := by decide +kernel
-- shf-function-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "inc"])
    = .invalid := by decide +kernel
-- shf-kernel-amount
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "k"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- shf-guard
example : verdict (ins "shf" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r2", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- shf-guard-negated
example : verdict (ins "shf" ["r", "wrap", "b32"] [r "%r", r "%r", r "%r2", r "%r"]
      (gd "%p" true)) = .accepted := by decide +kernel
-- shf-guard-component: DEVICE: D1. Where the guard is false the second component gets the
--   value of the first (`scripts/probes/shf.py`).
example : verdict (ins "shf" ["l", "clamp", "b32"] [sel "%v" 1, r "%r", r "%r2", r "%r"]
      (gd "%p")) = .undefined := by decide +kernel
-- shf-guard-first-component: DEVICE: D1. The first component keeps its value on the
--   device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "shf" ["r", "wrap", "b32"] [sel "%v" 0, r "%r", r "%r2", r "%r"]
      (gd "%p")) = .undefined := by decide +kernel

-- A guarded write to any component is refused, in each direction and mode, and without a
-- guard a component is a destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      ([["l", "clamp"], ["l", "wrap"], ["r", "clamp"], ["r", "wrap"]].map fun m =>
        (verdict (ins "shf" (m ++ ["b32"]) [sel "%v" i, r "%r", r "%r2", r "%r"] (gd "%p")),
         verdict (ins "shf" (m ++ ["b32"]) [sel "%v" i, r "%r", r "%r2", r "%r"]))))
    = List.replicate 4 (List.replicate 4 (.undefined, .accepted)) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined.
example : (verdict (ins "shf" ["l", "clamp", "u32"] [sel "%v" 1, r "%r", r "%r2", r "%r"] (gd "%p")),
    verdict (ins "shf" ["l", "clamp", "b32"] [sel "%v" 1, r "%r", r "%r2", r "%f"] (gd "%p")),
    verdict (ins "shf" ["l", "clamp", "b32"] [sel "%v" 1, r "%d", r "%r2", r "%r"] (gd "%p")),
    verdict (ins "shf" ["l", "b32"] [sel "%v" 1, r "%r", r "%r2", r "%r"] (gd "%p")))
    = (.invalid, .invalid, .invalid, .invalid) := by decide +kernel

/-! ### What the forms compute

`n` is `min(c, 32)` with `.clamp` and `c & 0x1f` with `.wrap`; `shf.l` gives
`(b << n) | (a >> (32-n))` and `shf.r` gives `(b << (32-n)) | (a >> n)`. -/

section Values
open PTX.Instructions.Shf

/-- The four forms: `(left, clamp)`. -/
def modes : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

-- The amount, at the edges: with `.clamp` 32 from 32 up, with `.wrap` modulo 32.
example : ([0, 1, 31, 32, 33, 63, 64, 0x7fffffff, 0x80000000, 0xffffffff].map fun c =>
      (amount true (BitVec.ofNat 32 c), amount false (BitVec.ofNat 32 c)))
    = [(0, 0), (1, 1), (31, 31), (32, 0), (32, 1), (32, 31), (32, 0), (32, 31), (32, 0),
       (32, 31)] := by decide +kernel

-- `a = 0x01234567`, `b = 0x89abcdef`, at the edges of the amount, in the order of `modes`.
example : ([0, 1, 4, 16, 31, 32, 33, 36, 63, 64, 0xffffffff].map fun c =>
      modes.map fun (l, m) => (value l m 0x01234567 0x89abcdef (BitVec.ofNat 32 c)).toNat)
    = [[0x89abcdef, 0x89abcdef, 0x01234567, 0x01234567],   -- 0: `b` to the left, `a` to the right
       [0x13579bde, 0x13579bde, 0x8091a2b3, 0x8091a2b3],
       [0x9abcdef0, 0x9abcdef0, 0xf0123456, 0xf0123456],
       [0xcdef0123, 0xcdef0123, 0xcdef0123, 0xcdef0123],
       [0x8091a2b3, 0x8091a2b3, 0x13579bde, 0x13579bde],
       [0x01234567, 0x89abcdef, 0x89abcdef, 0x01234567],   -- 32: `a`, and `b`; wrapped, as 0
       [0x01234567, 0x13579bde, 0x89abcdef, 0x8091a2b3],   -- 33: as 32, or as 1
       [0x01234567, 0x9abcdef0, 0x89abcdef, 0xf0123456],
       [0x01234567, 0x8091a2b3, 0x89abcdef, 0x13579bde],
       [0x01234567, 0x89abcdef, 0x89abcdef, 0x01234567],
       [0x01234567, 0x8091a2b3, 0x89abcdef, 0x13579bde]] := by decide +kernel

/-- The description of the section: the 64-bit value with `b` in bits 63:32 and `a` in bits
31:0, shifted by the amount; `shf.l` writes its 32 most significant bits, `shf.r` its 32
least significant. -/
def concat (left clamp : Bool) (a b c : BitVec 32) : BitVec 32 :=
  let x : BitVec 64 := b ++ a
  let n := amount clamp c
  if left then ((x <<< n) >>> 32).setWidth 32 else (x >>> n).setWidth 32

/-- The code of the section and its description agree, for these sources and amounts. -/
def agrees (sources : List (Nat × Nat)) (amounts : List Nat) : Bool :=
  modes.all fun (l, m) => sources.all fun (a, b) => amounts.all fun c =>
    value l m (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 c) ==
      concat l m (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 c)

-- The two readings agree on every amount from 0 to 70, and at the top of the range: a
-- shift of 32 bits by 32 in the code is 0, as the description has it.
example : agrees [(0x01234567, 0x89abcdef), (0xffffffff, 0), (0, 0xffffffff),
      (0x80000001, 0x80000001), (0xdeadbeef, 0xcafef00d)]
      ((List.range 71) ++ [0x7fffffff, 0x80000000, 0x80000020, 0xffffffe0, 0xffffffff])
    = true := by decide +kernel

-- Bits of `c` above the fifth: with `.wrap` they do not count, with `.clamp` any of them
-- makes the amount 32.
example : (List.range 32).all (fun c =>
      [32, 64, 0x100, 0x80000000, 0xffffffe0].all fun hi =>
        value true false 0xdeadbeef 0xcafef00d (BitVec.ofNat 32 (hi + c)) ==
          value true false 0xdeadbeef 0xcafef00d (BitVec.ofNat 32 c) &&
        value false true 0xdeadbeef 0xcafef00d (BitVec.ofNat 32 (hi + c)) == 0xcafef00d)
    = true := by decide +kernel

-- **A rotate**: "use funnel shift to perform 32-bit left or right rotate by supplying the
-- same value for source arguments a and b". For every amount below 32, in both modes.
example : ([0x80000001, 0x01234567, 0xdeadbeef].all fun x =>
      (List.range 32).all fun c =>
        let a := BitVec.ofNat 32 x
        let n := BitVec.ofNat 32 c
        value true true a a n == a.rotateLeft c && value true false a a n == a.rotateLeft c &&
          value false true a a n == a.rotateRight c && value false false a a n == a.rotateRight c)
    = true := by decide +kernel

/-- **Shifts of 128 bits**, as the examples of the section give them, for `n < 32`:
`[r7,r6,r5,r4] = [r3,r2,r1,r0] << n` with three `shf.l.clamp` and a `shl`, and the
arithmetic `>> n` with three `shf.r.clamp` and a `shr.s32`, "operating from
least-significant word toward most-significant word". -/
def words (x : BitVec 128) : List (BitVec 32) :=
  [x.extractLsb' 0 32, x.extractLsb' 32 32, x.extractLsb' 64 32, x.extractLsb' 96 32]

def shiftLeft128 (r : List (BitVec 32)) (n : BitVec 32) : List (BitVec 32) :=
  let r0 := r[0]!; let r1 := r[1]!; let r2 := r[2]!; let r3 := r[3]!
  [r0 <<< n.toNat, value true true r0 r1 n, value true true r1 r2 n, value true true r2 r3 n]

def shiftRight128 (r : List (BitVec 32)) (n : BitVec 32) : List (BitVec 32) :=
  let r0 := r[0]!; let r1 := r[1]!; let r2 := r[2]!; let r3 := r[3]!
  [value false true r0 r1 n, value false true r1 r2 n, value false true r2 r3 n,
   r3.sshiftRight n.toNat]

example : ([0x0123456789abcdeffedcba9876543210, 0x80000001800000018000000180000001,
      0xffffffff00000000ffffffff00000000].all fun x =>
        (List.range 32).all fun c =>
          let v := BitVec.ofNat 128 x
          shiftLeft128 (words v) (BitVec.ofNat 32 c) == words (v <<< c) &&
            shiftRight128 (words v) (BitVec.ofNat 32 c) == words (v.sshiftRight c))
    = true := by decide +kernel

end Values

/-! ### Availability

"Introduced in PTX ISA version 3.1", "requires `sm_32` or higher": every form names the
feature `shf`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : Shf.features ⟨true, false, .bucket, .bucket, .bucket, .bucket⟩
    = [⟨".b32"⟩, ⟨"shf"⟩] := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75` and PTX 6.3: the `ptxas` at hand takes none.
example : ([(⟨3, 0⟩, ⟨32, .base⟩), (⟨3, 1⟩, ⟨30, .base⟩), (⟨3, 1⟩, ⟨32, .base⟩),
      (⟨3, 1⟩, ⟨35, .base⟩), (⟨7, 0⟩, ⟨20, .base⟩), (⟨7, 0⟩, ⟨75, .base⟩),
      (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map (there PTX.Instructions.Shf.feature))
    = [false, false, true, true, false, true, true, true] := by decide +kernel

/-- A kernel with one `shf` of this form is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%x", ins "shf" mods [r "%x", r "%x", r "%x", r "%x"], ret]]
        version with target := { arch } }).toOption.isSome

example : ([["l", "clamp", "b32"], ["l", "wrap", "b32"], ["r", "clamp", "b32"],
      ["r", "wrap", "b32"]].all fun m =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ m && validOn ⟨7, 0⟩ ⟨80, .base⟩ m && validOn ⟨8, 3⟩ ⟨90, .a⟩ m &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ m && validOn ⟨9, 2⟩ ⟨120, .f⟩ m && validOn ⟨9, 5⟩ ⟨121, .a⟩ m)
    = true := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0x01234567
1  mov.b32 %b, 0x89abcdef
2  mov.u32 %c, 33
3  shf.l.clamp.b32 %x, %a, %b, %c        // 33 clamped to 32: a, 0x01234567
4  shf.l.wrap.b32 %y, %a, %b, %c         // 33 wrapped to 1: 0x13579bde
5  shf.r.clamp.b32 %z, %a, %b, %c        // 32: b, 0x89abcdef
6  shf.r.wrap.b32 %w, %a, %b, %c         // 1: 0x8091a2b3
7  shf.l.clamp.b32 %f, %a, %a, 8         // a rotate, into an `.f32` register: 0x23456701
8  shf.r.wrap.b32 %s, %a, %b, 0          // into an `.s32` register: a
9  shf.l.wrap.b32 %u, 0f3F800000, 0, 0x100000004   // the amount cut to 4: 0x3
10 setp.eq.u32 %p, %c, 0                 // false
11 @%p shf.l.clamp.b32 %x, %a, %b, 0     // not executed
12 @!%p shf.r.clamp.b32 %y, %a, %b, -1   // executed: 0xffffffff clamped to 32, b
``` -/

def regs : List (String × DataType) :=
  [("%a", b32), ("%b", b32), ("%c", u32), ("%x", b32), ("%y", b32), ("%z", b32), ("%w", b32),
   ("%f", f32), ("%s", s32), ("%u", u32), ("%p", pred)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0x01234567],
   ins "mov" ["b32"] [r "%b", n 0x89abcdef],
   ins "mov" ["u32"] [r "%c", n 33],
   ins "shf" ["l", "clamp", "b32"] [r "%x", r "%a", r "%b", r "%c"],
   ins "shf" ["l", "wrap", "b32"] [r "%y", r "%a", r "%b", r "%c"],
   ins "shf" ["r", "clamp", "b32"] [r "%z", r "%a", r "%b", r "%c"],
   ins "shf" ["r", "wrap", "b32"] [r "%w", r "%a", r "%b", r "%c"],
   ins "shf" ["l", "clamp", "b32"] [r "%f", r "%a", r "%a", n 8],
   ins "shf" ["r", "wrap", "b32"] [r "%s", r "%a", r "%b", n 0],
   ins "shf" ["l", "wrap", "b32"] [r "%u", .const (.f32Bits 0x3F800000), n 0, n 0x100000004],
   ins "setp" ["eq", "u32"] [r "%p", r "%c", n 0],
   ins "shf" ["l", "clamp", "b32"] [r "%x", r "%a", r "%b", n 0] (gd "%p"),
   ins "shf" ["r", "clamp", "b32"] [r "%y", r "%a", r "%b", neg 1] (gd "%p" true)]

def kernelModule : Module :=
  modOf [kernel (regs.map (fun (name, t) => reg t name) ++ body ++ [ret])]

/-- The registers after the body, run by one thread; nothing if the module is not valid or
a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range regs.length).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨(regs.map (·.2))[k]?.getD b32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0x01234567, some 0x89abcdef, some 33, some 0x01234567,
    some 0x89abcdef, some 0x89abcdef, some 0x8091a2b3, some 0x23456701, some 0x01234567,
    some 0x3, some 0] := by
  decide +kernel

end PTX.Tests.Instructions.Shf
