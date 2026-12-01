module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `mul`, and for fusion in a packed type

What the decoder of `PTXLean/Instructions/MulHalf.lean` says, with one example for each
probe on half-precision `mul` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the instruction computes,
with the results an RTX 5090 gave for the same operands; and kernels in which a
half-precision `mul` and `add` without `.rn` are run under each choice of the assembler,
with the results that device gave for the same instructions with the optimizer of `ptxas`
off and on (`scripts/probes/fusion-packed.py`). More results of `mul` from the device are
in `Tests/Instructions/MulHalfGpu.lean`.
-/

namespace PTX.Tests.Instructions.MulHalf

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- mulh-bits-register
example : verdict (ins "mul" ["f16"] [r "%bh", r "%bh", r "%bh"]) = .accepted := by decide +kernel
-- mulh-rn
example : verdict (ins "mul" ["rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- mulh-modifiers
example : verdict (ins "mul" ["rn", "ftz", "sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- mulh-rz: `.rn` is the only rounding mode
example : verdict (ins "mul" ["rz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- mulh-single-register
example : verdict (ins "mul" ["f16"] [r "%fh", r "%fh", r "%f"]) = .invalid := by decide +kernel
-- mulh-single-destination
example : verdict (ins "mul" ["f16"] [r "%f", r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- mulh-u16-register
example : verdict (ins "mul" ["f16"] [r "%fh", r "%h", r "%fh"]) = .invalid := by decide +kernel
-- mulh-constant
example : verdict (ins "mul" ["f16"] [r "%fh", r "%fh", dec 1.0]) = .invalid := by decide +kernel
-- mulh-component-source
example : verdict (ins "mul" ["f16"] [r "%fh", sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- mulh-component-destination: PART: a write to a component was not compared with the device for this instruction
example : verdict (ins "mul" ["f16"] [sel "%vh" 0, r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- mulh-special-register
example : verdict (ins "mul" ["f16"] [r "%fh", r "%fh", r "%laneid"])
    = .invalid := by decide +kernel
-- mulh-bucket
example : verdict (ins "mul" ["f16"] [.atom .bucket, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- mulh-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "mul" ["sat", "sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- mulh-hi, mulh-lo-packed, mulh-wide, mulh-cc, mulh-satfinite, mulh-approx: modifiers a
--   half-precision `mul` does not have
example : verdict (ins "mul" ["hi", "f16"] [r "%fh", r "%fh", r "%fh"]) = .invalid := by decide +kernel
example : verdict (ins "mul" ["lo", "f16x2"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel
example : verdict (ins "mul" ["wide", "bf16"] [r "%bh", r "%bh", r "%bh"]) = .invalid := by
  decide +kernel
example : verdict (ins "mul" ["cc", "f16x2"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel
example : verdict (ins "mul" ["satfinite", "bf16x2"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel
example : verdict (ins "mul" ["approx", "f16"] [r "%fh", r "%fh", r "%fh"]) = .invalid := by
  decide +kernel
-- The integer `mul` and a `mul` with more than one type are still instructions no file
--   defines.
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", r "%r2"]) = .undefined := by decide +kernel
-- mulh-ftz-twice
example : verdict (ins "mul" ["ftz", "ftz", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulh-rn-twice
example : verdict (ins "mul" ["rn", "rn", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulh-modifier-order: modifiers come in any order
example : verdict (ins "mul" ["sat", "ftz", "f16x2", "rn"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- mulh-guard
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- mulh-f16x2
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- mulh-f16x2-modifiers
example : verdict (ins "mul" ["rn", "ftz", "sat", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- mulh-f16x2-register
example : verdict (ins "mul" ["f16x2"] [r "%hx", r "%hx", r "%hx"]) = .accepted := by decide +kernel
-- mulh-f16x2-register-mixed
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%hx", r "%br"]) = .accepted := by decide +kernel
-- mulh-f16x2-single-register
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%f", r "%br"]) = .invalid := by decide +kernel
-- mulh-f16x2-u32-register
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%r", r "%br"]) = .invalid := by decide +kernel
-- mulh-f16x2-wide
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%bd", r "%br"]) = .invalid := by decide +kernel
-- mulh-f16x2-narrow
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%bh", r "%br"]) = .invalid := by decide +kernel
-- mulh-f16x2-constant
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%br", n 1]) = .invalid := by decide +kernel
-- mulh-f16x2-rz
example : verdict (ins "mul" ["rz", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulh-f16x2-bucket
example : verdict (ins "mul" ["f16x2"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulh-f16x2-special-register
example : verdict (ins "mul" ["f16x2"] [r "%br", r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- mulh-f16x2-component
example : verdict (ins "mul" ["f16x2"] [r "%br", sel "%vb" 0, r "%br"])
    = .accepted := by decide +kernel
-- mulh-f16x2-component-destination: PART
example : verdict (ins "mul" ["f16x2"] [sel "%vb" 0, r "%br", r "%br"])
    = .undefined := by decide +kernel
-- mulh-f16-packed-register
example : verdict (ins "mul" ["f16"] [r "%fh", r "%hx", r "%fh"]) = .invalid := by decide +kernel
-- mulh-bf16
example : verdict (ins "mul" ["bf16"] [r "%bh", r "%bh", r "%bh"]) = .accepted := by decide +kernel
-- mulh-bf16-f16-register
example : verdict (ins "mul" ["bf16"] [r "%bh", r "%fh", r "%bh"]) = .invalid := by decide +kernel
-- mulh-bf16-f16-destination
example : verdict (ins "mul" ["bf16"] [r "%fh", r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- mulh-bf16-sat
example : verdict (ins "mul" ["rn", "sat", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- mulh-bf16-ftz
example : verdict (ins "mul" ["rn", "ftz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- mulh-bf16-rz
example : verdict (ins "mul" ["rz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- mulh-bf16x2
example : verdict (ins "mul" ["rn", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- mulh-bf16x2-wide
example : verdict (ins "mul" ["bf16x2"] [r "%br", r "%bd", r "%br"]) = .invalid := by decide +kernel
-- mulh-bf16x2-sat
example : verdict (ins "mul" ["sat", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulh-bf16x2-packed-register
example : verdict (ins "mul" ["bf16x2"] [r "%br", r "%hx", r "%br"]) = .invalid := by decide +kernel

/-! ### The instruction is a feature

As for half-precision `add`: the `.f16` forms need half-precision arithmetic (`sm_53`),
and "`mul{.rnd}.bf16` and `mul{.rnd}.bf16x2` introduced in PTX ISA version 7.8" require
"`sm_90` or higher" and name features of their own. -/

def tableHalf : FeatureTable := fun f =>
  if f == PTX.Instructions.MulHalf.bf16Feature || f == PTX.Instructions.MulHalf.bf16x2Feature then
    some [{ since := ⟨7, 8⟩, rule := .atLeast 90 }]
  else if f == PTX.Instructions.halfFeature then some [{ since := ⟨7, 0⟩, rule := .atLeast 53 }]
  else table f

def halfOn (version : Version) (sm : Nat) (type : String) : Bool :=
  (check tableHalf PTX.Instructions.decoder
    (modOf [kernel [reg b16 "%h", reg b32 "%x",
      if type == "f16" || type == "bf16" then ins "mul" [type] [r "%h", r "%h", r "%h"]
      else ins "mul" [type] [r "%x", r "%x", r "%x"], ret]] version sm)).toOption.isSome

-- mulh-f16-target, mulh-f16x2-target: TARGET: `sm_53` or higher
example : (halfOn ⟨7, 0⟩ 52 "f16", halfOn ⟨9, 2⟩ 52 "f16x2") = (false, false) := by
  decide +kernel
-- mulh-f16-target-53
example : (halfOn ⟨7, 0⟩ 53 "f16", halfOn ⟨7, 0⟩ 53 "f16x2") = (true, true) := by decide +kernel
-- mulh-bf16-target, mulh-bf16x2-target: TARGET: `sm_90` or higher
example : (halfOn ⟨9, 2⟩ 80 "bf16", halfOn ⟨9, 2⟩ 86 "bf16x2") = (false, false) := by
  decide +kernel
example : (halfOn ⟨7, 8⟩ 90 "bf16", halfOn ⟨7, 8⟩ 90 "bf16x2") = (true, true) := by
  decide +kernel
-- Before PTX 7.8.
example : (halfOn ⟨7, 7⟩ 90 "bf16", halfOn ⟨7, 0⟩ 90 "bf16x2") = (false, false) := by
  decide +kernel

/-! ### What `mul` computes

The operands and the result as bits, with `0x7fff` in an element that is a NaN, the NaN
of the device. The expected values are what an RTX 5090 computed for the same operands,
loaded from memory, with the module assembled by `ptxas -O0` (2026-12-01). -/

open PTX.Instructions in
/-- What a form with `.rn` writes for two operands, with `0x7fff` for a NaN. -/
def word (t : DataType) (ftz sat : Bool) (ab : Nat × Nat) : Option Nat :=
  let f : MulHalf.Form := ⟨true, ftz, sat, t, .bucket, .bucket, .bucket⟩
  (formatOf t).bind fun fmt =>
    ((MulHalf.values f (BitVec.ofNat _ ab.1) (BitVec.ofNat _ ab.2)).mapM fun (v : FVal) =>
      if v.isNaN then some 0x7fff else fmt.encode? v).map fun ns => (packed t ns).toNat

/-- Operands, element 1 in the high half. As `.f16`: a NaN beside `1 * 2`; infinity times
zero beside `0 * 1`; `(1 + 2^-10)^2` and `(1 + 2^-10)(1 + 3 * 2^-10)`, halfway or just
above; products at and below the smallest normal number; a product beyond the largest
number beside `2 * 2`; `-1 * 1` beside `1/2 * 1/2`; `1.5 * 0.75`; the smallest subnormal
number times the largest number; three more, chosen for `.bf16`. -/
def pairs : List (Nat × Nat) :=
  [(0x7e013c00, 0x3c004000), (0x7c000000, 0x00003c00), (0x3c013c01, 0x3c013c03),
   (0x04000200, 0x38003c00), (0x04010401, 0x3bff3800), (0x7bff4000, 0x40004000),
   (0xbc003800, 0x3c003800), (0x3e003c00, 0x3a003c00), (0x00018001, 0x7bff7bff),
   (0x7f803f81, 0x00003f81), (0x00800040, 0x3f003f80), (0x80008000, 0x3c00bc00)]

-- `mul.rn.f16x2`: each element on its own, the exact product rounded once.
example : pairs.mapM (word f16x2 false false)
    = some [0x7fff4000, 0x7fff0000, 0x3c023c04, 0x02000200, 0x04000200, 0x7c004400, 0xbc003400,
            0x3c803c00, 0x1bff9bff, 0x7fff430a, 0x00e00078, 0x80000000] := by decide +kernel
-- `.ftz`: a subnormal operand is a zero, and a product below the smallest normal number
--   is a zero.
example : pairs.mapM (word f16x2 true false)
    = some [0x7fff4000, 0x7fff0000, 0x3c023c04, 0x00000000, 0x04000000, 0x7c004400, 0xbc003400,
            0x3c803c00, 0x00008000, 0x7fff430a, 0x00000000, 0x80000000] := by decide +kernel
-- `.sat`: each element in the range from 0 to 1, and `+0` for a NaN.
example : pairs.mapM (word f16x2 false true)
    = some [0x00003c00, 0x00000000, 0x3c003c00, 0x02000200, 0x04000200, 0x3c003c00, 0x00003400,
            0x3c003c00, 0x1bff0000, 0x00003c00, 0x00e00078, 0x00000000] := by decide +kernel
example : pairs.mapM (word f16x2 true true)
    = some [0x00003c00, 0x00000000, 0x3c003c00, 0x00000000, 0x04000000, 0x3c003c00, 0x00003400,
            0x3c003c00, 0x00000000, 0x00003c00, 0x00000000, 0x00000000] := by decide +kernel
-- `mul.bf16x2`: the same bits are other numbers.
example : pairs.mapM (word bf16x2 false false)
    = some [0x7a813c80, 0x00000000, 0x38823884, 0x00000008, 0x00800001, 0x7c7f4080, 0xb8803080,
            0x38803880, 0x397fb97f, 0x7fff3f82, 0x00400040, 0x80000000] := by decide +kernel
-- The scalar types: an element of the packed instruction, alone.
example : (pairs.map fun (a, b) => (a % 65536, b % 65536)).mapM (word f16 false false)
    = some [0x4000, 0x0000, 0x3c04, 0x0200, 0x0200, 0x4400, 0x3400, 0x3c00, 0x9bff, 0x430a,
            0x0078, 0x0000] := by decide +kernel
example : (pairs.map fun (a, b) => (a % 65536, b % 65536)).mapM (word bf16 false false)
    = some [0x3c80, 0x0000, 0x3884, 0x0008, 0x0001, 0x4080, 0x3080, 0x3880, 0xb97f, 0x3f82,
            0x0040, 0x0000] := by decide +kernel

/-! ### What the destination holds besides its bits -/

open PTX.Instructions in
/-- `mul.f16x2` of `{1 + 3 * 2^-10, 1 + 2^-10}` and `{1 + 2^-10, 1 + 5 * 2^-10}`, the
operands of the kernels below. -/
def form (rounded ftz sat : Bool) : MulHalf.Form := ⟨rounded, ftz, sat, f16x2, .bucket, .bucket, .bucket⟩

open PTX.Instructions in
-- Without `.rn` and `.sat`: the exact product of each element, under the mark of the type.
--   `(1 + 2^-10)(1 + 5 * 2^-10)` is `1 + 6 * 2^-10 + 5 * 2^-20`.
example : MulHalf.kept (form false false false) (0x3c033c01 : BitVec 32) (0x3c013c05 : BitVec 32)
    = some ⟨[.finite (1 + 6 / 1024 + 5 / 1048576), .finite (1 + 4 / 1024 + 3 / 1048576)],
            fusionTag f16x2 false⟩ := by decide +kernel
open PTX.Instructions in
-- With `.rn`, or with `.sat`: nothing.
example : (MulHalf.kept (form true false false) (0x3c033c01 : BitVec 32) (0x3c013c05 : BitVec 32),
    MulHalf.kept (form false false true) (0x3c033c01 : BitVec 32) (0x3c013c05 : BitVec 32))
    = (none, none) := by decide +kernel

/-! ### A `mul` and an `add`, under each choice of the assembler

The registers are `%a`, `%b`, `%c`, `%d`, `%m`, `%m2` and `%q` (`.b32`), and `%ha`, `%hb`,
`%hc`, `%hd` and `%hm` (`.b16`). A kernel first moves constants into its operands, then
runs a `mul` and an `add`; `under` gives `%d` (or `%hd`, for the scalar types) when the
assembler's choice at the `add` is 0 for no fusion, 1 to fuse with the product in the
first source, 2 with the one in the second.

The operands are those of `scripts/probes/fusion-packed.py`, different in the two
elements. Element 0 is `(1 + 2^-10)(1 + 5 * 2^-10) - (1 + 6 * 2^-10)`: 0 if the product
is rounded first, `5 * 2^-20` (`0x0050`) if fused. Element 1 is
`(1 + 3 * 2^-10)(1 + 2^-10) - (1 + 4 * 2^-10)`: 0 or `3 * 2^-20` (`0x0030`). On the device
the result under choice 0 is what comes out with `ptxas -O0`, and the fused one what comes
out with the optimizer on: with the product as first source the assembler fuses on the
left, as second source on the right. -/

def launchWith (choices : List ((Nat × Nat) × List Nat)) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] }, choices }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- The registers of the kernels. -/
def regs : List Stmt :=
  [reg b32 "%a", reg b32 "%b", reg b32 "%c", reg b32 "%d", reg b32 "%m",
   reg b32 "%m2", reg b32 "%q", reg b16 "%ha", reg b16 "%hb", reg b16 "%hc", reg b16 "%hd",
   reg b16 "%hm", reg u32 "%cnt", reg pred "%lp"]

/-- The state after `k` steps of the kernel with this body, with the choices the launch
lists and the answers of the oracle; or why a step stopped. -/
def stateAfter (body : List Stmt) (k : Nat) (choices : List ((Nat × Nat) × List Nat))
    (answers : List Nat := []) : Option (Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m (launchWith choices) { shared := [[]], frames := [[[]]] }).map (m, ·)).map
    fun (m, M) => steps m k ⟨M, answers⟩

/-- `%d` (or `%hd` if `half`) after the whole body, with the assembler's choice `choice`
at the last instruction of the body, the only one listed there; or why a step stopped. -/
def run (half : Bool) (body : List Stmt) (choice : Nat) : Option (Stop ⊕ Option Nat) :=
  (stateAfter body body.length [((0, body.length - 1), [choice])]).map fun
    | .error e => .inl e
    | .ok s    =>
      .inr ((s.machine.thread? ⟨0, 0⟩).bind fun t =>
        if half then (t.readReg ⟨10, ⟨b16, 1⟩⟩).map BitVec.toNat
        else (t.readReg ⟨3, ⟨b32, 1⟩⟩).map BitVec.toNat)

/-- The result under each of the three choices. -/
def under (body : List Stmt) (half : Bool := false) : List (Option (Stop ⊕ Option Nat)) :=
  [0, 1, 2].map (run half body)

def bits (v : Nat) : Option (Stop ⊕ Option Nat) := some (.inr (some v))

def setb (name : String) (v : Nat) : Stmt := ins "mov" ["b32"] [r name, n v]
def seth (name : String) (v : Nat) : Stmt := ins "mov" ["b16"] [r name, n v]
def i3 (o : String) (ms : List String) (x y z : String) : Stmt := ins o ms [r x, r y, r z]

/-- The `.f16x2` operands. -/
def abc : List Stmt := [setb "%a" 0x3c033c01, setb "%b" 0x3c013c05, setb "%c" 0xbc04bc06]

/-- The `.bf16x2` operands: the same with `2^-7` for `2^-10`. Fused, the elements are
`5 * 2^-14` (`0x39a0`) and `3 * 2^-14` (`0x3940`). -/
def abcBrain : List Stmt := [setb "%a" 0x3f833f81, setb "%b" 0x3f813f85, setb "%c" 0xbf84bf86]

-- f16x2: `mul.f16x2 %m, %a, %b; add.f16x2 %d, %m, %c`. Fused where the assembler chose
--   the first source, in both elements, each with its own product. Device: `-O0` 0,
--   `-O3` `0x00300050`.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "add" ["f16x2"] "%d" "%m" "%c"])
    = [bits 0, bits 0x00300050, bits 0] := by decide +kernel
-- f16x2-second: the product as the second source: the other choice fuses.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "add" ["f16x2"] "%d" "%c" "%m"])
    = [bits 0, bits 0, bits 0x00300050] := by decide +kernel
-- f16x2-mul-rn, f16x2-add-rn: `.rn` on either instruction: nothing is fused, whatever the
--   choice. A `mul.rn` leaves no product, and an `add.rn` does not ask.
example : under (abc ++ [i3 "mul" ["rn", "f16x2"] "%m" "%a" "%b", i3 "add" ["f16x2"] "%d" "%m" "%c"])
    = [bits 0, bits 0, bits 0] := by decide +kernel
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "add" ["rn", "f16x2"] "%d" "%m" "%c"])
    = [bits 0, bits 0, bits 0] := by decide +kernel
-- f16x2-mov: the products go with the value through a `mov.b32`.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", ins "mov" ["b32"] [r "%q", r "%m"],
    i3 "add" ["f16x2"] "%d" "%q" "%c"]) = [bits 0, bits 0x00300050, bits 0] := by decide +kernel
-- A write of the register drops them.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", ins "mov" ["b32"] [r "%m", r "%m"],
    setb "%m" 0x3c043c06, i3 "add" ["f16x2"] "%d" "%m" "%c"]) = [bits 0, bits 0, bits 0] := by
  decide +kernel
-- f16x2-two-products: `m = a * b` and `m2 = a * c`. One multiply-add uses one of them:
--   on the left `a * b + round(a * c)`, on the right `round(a * b) + a * c`. Device:
--   `-O0` `0x9a009400`, `-O3` `0x99fe93f6`, the left one.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "mul" ["f16x2"] "%m2" "%a" "%c",
    i3 "add" ["f16x2"] "%d" "%m" "%m2"])
    = [bits 0x9a009400, bits 0x99fe93f6, bits 0x9a069406] := by decide +kernel
-- f16x2-as-bf16x2: the products of a `mul.f16x2` are not what an `add.bf16x2` adds. It
--   reads the bits of `%m` and of `%c` as `.bf16` numbers, `x + (-x)`, under every choice.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "add" ["bf16x2"] "%d" "%m" "%c"])
    = [bits 0, bits 0, bits 0] := by decide +kernel
-- Nor what a single-precision `add` adds: `%m` is `0x3c043c06`, a number near `0.008`,
--   and `%c` is 0 here.
example : under [setb "%a" 0x3c033c01, setb "%b" 0x3c013c05, setb "%c" 0,
    i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "add" ["f32"] "%d" "%m" "%c"]
    = [bits 0x3c043c06, bits 0x3c043c06, bits 0x3c043c06] := by decide +kernel
-- f16x2-mul-sat: `mul.sat` leaves no product. The products are clamped to 1, and
--   `1 - (1 + 6 * 2^-10)` and `1 - (1 + 4 * 2^-10)` are the result under every choice.
example : under (abc ++ [i3 "mul" ["sat", "f16x2"] "%m" "%a" "%b", i3 "add" ["f16x2"] "%d" "%m" "%c"])
    = [bits 0x9c009e00, bits 0x9c009e00, bits 0x9c009e00] := by decide +kernel

/-- Operands for `.ftz`: element 0 is `2^-14 * 1/2`, element 1 `2^-13 * 1/4`, products
below the smallest normal number; they are added to `%a`. -/
def tiny : List Stmt := [setb "%a" 0x08000400, setb "%b" 0x34003800]

-- f16x2-ftz: `.ftz` on both. Not fused, the product is flushed to zero and the sum is
--   `%a`. Fused, the exact product is used as it is: `1.5 * 2^-14` and `1.25 * 2^-13`.
--   Device: `-O0` `0x08000400`, `-O3` `0x09000600`.
example : under (tiny ++ [i3 "mul" ["ftz", "f16x2"] "%m" "%a" "%b",
    i3 "add" ["ftz", "f16x2"] "%d" "%m" "%a"])
    = [bits 0x08000400, bits 0x09000600, bits 0x08000400] := by decide +kernel
-- f16x2-ftz-mul-only, f16x2-ftz-add-only: `.ftz` on one of the two only: not fused.
example : under (tiny ++ [i3 "mul" ["ftz", "f16x2"] "%m" "%a" "%b", i3 "add" ["f16x2"] "%d" "%m" "%a"])
    = [bits 0x08000400, bits 0x08000400, bits 0x08000400] := by decide +kernel
example : under (tiny ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "add" ["ftz", "f16x2"] "%d" "%m" "%a"])
    = [bits 0x08000400, bits 0x08000400, bits 0x08000400] := by decide +kernel
-- f16x2-tiny: without `.ftz` the products are subnormal numbers, exact, and the sum is
--   the same fused or not.
example : under (tiny ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "add" ["f16x2"] "%d" "%m" "%a"])
    = [bits 0x09000600, bits 0x09000600, bits 0x09000600] := by decide +kernel

-- bf16x2, bf16x2-second, bf16x2-mul-rn, bf16x2-add-rn: the other format, in the same way.
--   Device: `-O0` 0, `-O3` `0x394039a0`.
example : under (abcBrain ++ [i3 "mul" ["bf16x2"] "%m" "%a" "%b", i3 "add" ["bf16x2"] "%d" "%m" "%c"])
    = [bits 0, bits 0x394039a0, bits 0] := by decide +kernel
example : under (abcBrain ++ [i3 "mul" ["bf16x2"] "%m" "%a" "%b", i3 "add" ["bf16x2"] "%d" "%c" "%m"])
    = [bits 0, bits 0, bits 0x394039a0] := by decide +kernel
example : under (abcBrain ++ [i3 "mul" ["rn", "bf16x2"] "%m" "%a" "%b",
    i3 "add" ["bf16x2"] "%d" "%m" "%c"]) = [bits 0, bits 0, bits 0] := by decide +kernel
example : under (abcBrain ++ [i3 "mul" ["bf16x2"] "%m" "%a" "%b",
    i3 "add" ["rn", "bf16x2"] "%d" "%m" "%c"]) = [bits 0, bits 0, bits 0] := by decide +kernel
-- The products of a `mul.bf16x2` are not what an `add.f16x2` adds.
example : under (abcBrain ++ [i3 "mul" ["bf16x2"] "%m" "%a" "%b", i3 "add" ["f16x2"] "%d" "%m" "%c"])
    = [bits 0, bits 0, bits 0] := by decide +kernel

-- f16-scalar, bf16-scalar: the scalar types, on the low halves of the same operands.
--   Device: `-O0` 0, `-O3` `0x0050` and `0x39a0`.
example : under [seth "%ha" 0x3c01, seth "%hb" 0x3c05, seth "%hc" 0xbc06,
    i3 "mul" ["f16"] "%hm" "%ha" "%hb", i3 "add" ["f16"] "%hd" "%hm" "%hc"] (half := true)
    = [bits 0, bits 0x0050, bits 0] := by decide +kernel
example : under [seth "%ha" 0x3f81, seth "%hb" 0x3f85, seth "%hc" 0xbf86,
    i3 "mul" ["bf16"] "%hm" "%ha" "%hb", i3 "add" ["bf16"] "%hd" "%hm" "%hc"] (half := true)
    = [bits 0, bits 0x39a0, bits 0] := by decide +kernel
-- A scalar product is not what a packed `add` adds, nor the other way round: `%hm` moved
--   into a `.b16` register and added as `.bf16`.
example : under [seth "%ha" 0x3c01, seth "%hb" 0x3c05, seth "%hc" 0xbc06,
    i3 "mul" ["f16"] "%hm" "%ha" "%hb", i3 "add" ["bf16"] "%hd" "%hm" "%hc"] (half := true)
    = [bits 0, bits 0, bits 0] := by decide +kernel

/-! ### Several choices: the oracle says which, each time the instruction runs

A launch can list several choices for an `add`. The oracle then says which of them the
assembler made, by its place in the list, each time the instruction runs.

```
 0  mov.b16 %hb, 0x3c01            // 1 + 2^-10
 1  mov.b16 %hd, 0
 2  mov.u32 %cnt, 3
loop:
 3  mov.b16 %hc, %hd               // the sum of the round before
 4  mov.b16 %ha, 0xbc00            // -1
 5  mul.rn.f16 %ha, %hb, %ha
 6  mul.rn.f16 %ha, %hb, %ha       // -(b * b), rounded
 7  mul.f16 %hb, %hb, %hb          // b * b, which is also the b of the next round
 8  add.f16 %hd, %hb, %ha
 9  add.u32 %cnt, %cnt, -1
10  setp.ne.u32 %lp, %cnt, 0
11  @%lp bra loop
```

Not fused, the sum is 0 in every round; fused it is what rounding lost, `2^-20`, `2^-18`
and `2^-16`. An RTX 5090 gives 0 in every round with `ptxas -O0`, and with the optimizer
on 0, 0 and `2^-16` (`0x0100`): the assembler unrolls the loop, and fuses the last round
only, where the product has no other use (`scripts/probes/fusion-packed.py`, `f16-loop`).
No one choice for the instruction gives that. -/

def loop : List Stmt :=
  [seth "%hb" 0x3c01, seth "%hd" 0, ins "mov" ["u32"] [r "%cnt", n 3], L "loop",
   ins "mov" ["b16"] [r "%hc", r "%hd"], seth "%ha" 0xbc00,
   i3 "mul" ["rn", "f16"] "%ha" "%hb" "%ha", i3 "mul" ["rn", "f16"] "%ha" "%hb" "%ha",
   i3 "mul" ["f16"] "%hb" "%hb" "%hb", i3 "add" ["f16"] "%hd" "%hb" "%ha",
   ins "add" ["u32"] [r "%cnt", r "%cnt", neg 1], ins "setp" ["ne", "u32"] [r "%lp", r "%cnt", n 0],
   ins "bra" [] [r "loop"] (gd "%lp")]

/-- The sums of the second and of the third round, and the answers of the oracle that are
left, after the 30 steps of the loop: with these choices listed for the `add` at position
8, and these answers. -/
def rounds (allowed : List Nat) (answers : List Nat) : Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  (stateAfter loop 30 [((0, 8), allowed)] answers).map fun
    | .error e => .inl e
    | .ok s    =>
      match s.machine.thread? ⟨0, 0⟩ with
      | some t => .inr ((t.readReg ⟨9, ⟨b16, 1⟩⟩).map BitVec.toNat,
                        (t.readReg ⟨10, ⟨b16, 1⟩⟩).map BitVec.toNat, s.oracle)
      | none   => .inr (none, none, s.oracle)

-- One choice listed is the choice in every round, and the oracle is not asked: its
-- answers stay. Nothing listed is the choice 0, which is the launch of a module assembled
-- without the optimizer.
example : rounds [] [7] = some (.inr (some 0, some 0, [7])) := by decide +kernel
example : rounds [0] [7] = some (.inr (some 0, some 0, [7])) := by decide +kernel
example : rounds [1] [7] = some (.inr (some 0x0040, some 0x0100, [7])) := by decide +kernel
-- Three choices listed: the oracle says which in each round, and an answer is used up
-- each time. Not fused, not fused, fused on the left is what the device does with the
-- optimizer on.
example : rounds [0, 1, 2] [0, 0, 1, 7] = some (.inr (some 0, some 0x0100, [7])) := by
  decide +kernel
example : rounds [0, 1, 2] [1, 1, 0, 7] = some (.inr (some 0x0040, some 0, [7])) := by
  decide +kernel
example : rounds [0, 1, 2] [1, 1, 1] = some (.inr (some 0x0040, some 0x0100, [])) := by
  decide +kernel
-- The answer is a place in the list: with 0 and 1 listed the other way round, the same
-- answers choose the other way.
example : rounds [1, 0] [1, 1, 0, 7] = some (.inr (some 0, some 0x0100, [7])) := by
  decide +kernel
-- An answer that is no place in the list is no answer, and so is none at all.
example : rounds [0, 1, 2] [0, 3] = some (.inl .noAnswer) := by decide +kernel
example : rounds [0, 1] [0, 2] = some (.inl .noAnswer) := by decide +kernel
example : rounds [0, 1, 2] [0, 0] = some (.inl .noAnswer) := by decide +kernel

/-! ### The module names its rounding everywhere, or not -/

-- A module with a half-precision `mul` or `add` without `.rn` has something to fuse; with
-- `.rn` on both it has not.
def explicit (body : List Stmt) : Option Bool :=
  (link PTX.Instructions.decoder (modOf [kernel ([reg b32 "%a"] ++ body ++ [ret])])).toOption.map
    PTX.Instructions.explicitRounding

example : [explicit [i3 "mul" ["rn", "f16x2"] "%a" "%a" "%a", i3 "add" ["rn", "bf16x2"] "%a" "%a" "%a"],
    explicit [i3 "mul" ["f16x2"] "%a" "%a" "%a"], explicit [i3 "add" ["bf16x2"] "%a" "%a" "%a"],
    explicit [i3 "mul" ["sat", "f16x2"] "%a" "%a" "%a"]]
    = [some true, some false, some false, some true] := by decide +kernel

end PTX.Tests.Instructions.MulHalf
