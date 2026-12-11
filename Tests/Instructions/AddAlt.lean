module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `add` on the alternate formats

What the decoder of `PTXLean/Instructions/AddAlt.lean` says, with one example for each
probe `addalt-*` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them; the probes `adda-*` have their
examples in `Tests/Instructions/AddMixed.lean`); when the instruction is available; what it
computes, for each type of the sources, at the edges of the two destination formats; and a
kernel in which the oracle chooses a NaN. The section is of PTX 9.4, which the `ptxas` of
CUDA 13.2 does not know: it rejects every form, and what is said here follows the spec
alone (`NEWER`).
-/

namespace PTX.Tests.Instructions.AddAlt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- addalt-satfinite-first: NEWER: in the spec from PTX 9.4 (9.7.6.1); the ptxas of CUDA 13.2 does not know it
example : verdict (ins "add" ["rn", "satfinite", "e4m3x4", "e2m3x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addalt-e5m2-e3m2: NEWER
example : verdict (ins "add" ["e5m2x4", "e3m2x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addalt-ue8m0-satfinite-last: NEWER
example : verdict (ins "add" ["e4m3x4", "ue8m0x4", "satfinite"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addalt-e5m2-e5m2: NEWER
example : verdict (ins "add" ["rn", "e5m2x4", "e5m2x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addalt-guard: NEWER
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- addalt-component-c: NEWER
example : verdict (ins "add" ["rn", "e5m2x4", "e5m2x4"] [r "%br", r "%br", sel "%vb" 0])
    = .accepted := by decide +kernel
-- addalt-guarded-component: NEWER: a guarded write to a component (D1)
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
-- addalt-guarded-first-component: NEWER: a guarded write to a component (D1)
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [sel "%vb" 0, r "%br", r "%br"]
    (gd "%p" true)) = .undefined := by decide +kernel
-- addalt-satfinite-before-rn
example : verdict (ins "add" ["satfinite", "rn", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-rn-after-type
example : verdict (ins "add" ["e4m3x4", "rn", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-rn-last
example : verdict (ins "add" ["e4m3x4", "e4m3x4", "rn"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-satfinite-between
example : verdict (ins "add" ["rn", "e4m3x4", "satfinite", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-satfinite-twice
example : verdict (ins "add" ["rn", "satfinite", "e4m3x4", "e4m3x4", "satfinite"]
    [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- addalt-rn-twice
example : verdict (ins "add" ["rn", "rn", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-rna
example : verdict (ins "add" ["rna", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-ftz
example : verdict (ins "add" ["rn", "ftz", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-relu
example : verdict (ins "add" ["rn", "relu", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-one-type
example : verdict (ins "add" ["rn", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-three-types
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-f32-source
example : verdict (ins "add" ["rn", "e4m3x4", "f32"] [r "%br", r "%f", r "%br"])
    = .invalid := by decide +kernel
-- addalt-scalar-source
example : verdict (ins "add" ["rn", "e4m3x4", "e2m1"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- addalt-types-exchanged: `.e2m1x4` is not a type of `d`
example : verdict (ins "add" ["rn", "e2m1x4", "e4m3x4"] [r "%bh", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- addalt-c-b16
example : verdict (ins "add" ["rn", "e4m3x4", "e2m1x4"] [r "%br", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addalt-e2m1p4x4-b16: `.e2m1p4x4` is held in 32 bits
example : verdict (ins "add" ["rn", "e4m3x4", "e2m1p4x4"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- addalt-f32-register
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [r "%f", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-b64-register
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- addalt-bucket
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-constant-a
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [r "%br", n 0x38383838, r "%br"])
    = .invalid := by decide +kernel
-- addalt-two-operands
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addalt-special-register
example : verdict (ins "add" ["rn", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%laneid"])
    = .invalid := by decide +kernel

/-! ### The instruction is a feature

From PTX 9.4 on `sm_100a` and `sm_103a`, and nowhere else: not on `sm_100` or `sm_100f`,
not on `sm_110a` or `sm_120a`. -/

def altOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    { modOf [kernel [reg b32 "%br", reg b16 "%bh", ins "add" mods [r "%br", r "%bh", r "%br"],
        ret]] version with target := { arch } }).toOption.isSome

example : (altOn ⟨9, 4⟩ ⟨100, .a⟩ ["rn", "e4m3x4", "e2m1x4"],
    altOn ⟨9, 5⟩ ⟨103, .a⟩ ["satfinite", "e5m2x4", "e2m1x4"])
    = (true, true) := by decide +kernel
example : (altOn ⟨9, 3⟩ ⟨100, .a⟩ ["rn", "e4m3x4", "e2m1x4"],
    altOn ⟨9, 4⟩ ⟨100, .base⟩ ["rn", "e4m3x4", "e2m1x4"],
    altOn ⟨9, 4⟩ ⟨100, .f⟩ ["rn", "e4m3x4", "e2m1x4"],
    altOn ⟨9, 4⟩ ⟨110, .a⟩ ["rn", "e4m3x4", "e2m1x4"],
    altOn ⟨9, 4⟩ ⟨120, .a⟩ ["rn", "e4m3x4", "e2m1x4"])
    = (false, false, false, false, false) := by decide +kernel

/-! ### What the instruction computes

The operands as their bits, element 0 in the low byte (or nibble, for `.e2m1x4`); the
result as the list of the encodings of its four elements, element 0 first, with `999` for
a NaN, which the oracle chooses, `997` for a sum the section gives no value for
(`Alt.unsaid`: with one of them the instruction stops), and `1000` for a value the format
cannot hold (there is none). In `.e4m3` 1 is `0x38`, 448 (MAX_NORM) `0x7e`, a NaN `0x7f` or `0xff`; in `.e5m2` 1
is `0x3c`, 57344 (MAX_NORM) `0x7b`, the infinity `0x7c`. -/

open PTX.Instructions in
def form (cd ta : DataType) (rounded sat : Bool) : AddAlt.Form :=
  ⟨cd, ta, rounded, sat, .bucket, .bucket, .bucket⟩

open PTX.Instructions in
def code (t : DataType) (v : FVal) : Nat :=
  match formatOf t with
  | some fmt => if v.isNaN then 999 else (fmt.encode? v).getD 1000
  | none     => 1001

open PTX.Instructions in
/-- The encodings of the elements of `add.rn{.satfinite}.cd.ta`. -/
def out (cd ta : DataType) (sat : Bool) (a c : Nat) : List Nat :=
  (AddAlt.sums (form cd ta true sat) (BitVec.ofNat _ a) (BitVec.ofNat _ c)).map fun e =>
    if Alt.unsaid cd sat e then 997 else code cd (Alt.round cd sat e)

-- `1 + 1`, `1 + 2`, `-1 + 1` (`+0`), `448 - 448` (`+0`).
example : out e4m3x4 e4m3x4 false 0x7eb83838 0xfe384038 = [0x40, 0x44, 0x00, 0x00] := by
  decide +kernel
-- Ties to even: `1 + 1/16` between 1 and 1.125 goes to 1, `1.125 + 1/16` to 1.25; `-0 + -0`
--   is `-0`, `+0 + -0` is `+0`.
example : out e4m3x4 e4m3x4 false 0x00803938 0x80801818 = [0x38, 0x3a, 0x80, 0x00] := by
  decide +kernel
-- Beyond `.e4m3`: `448 + 448` is a NaN without `.satfinite`; `448 + 16 = 464` rounds to 448
--   and is above it, which the section leaves open; `448 + 32 = 480` is beyond; so is
--   `-448 - 448`. With `.satfinite` each is 448 with its sign.
example : (out e4m3x4 e4m3x4 false 0xfe7e7e7e 0xfe60587e,
    out e4m3x4 e4m3x4 true 0xfe7e7e7e 0xfe60587e)
    = ([999, 997, 999, 999], [0x7e, 0x7e, 0x7e, 0xfe]) := by decide +kernel
-- The bounds of what is open, `448 + x` with `x` the smallest number `2^-9` (just above 448),
--   16 (464, the tie), 18 (466, just above 464: the smallest sum of two numbers of `.e4m3`
--   above it), and `+0` (448 itself): open, open, a NaN, 448; with `.satfinite` 448 in each.
example : (out e4m3x4 e4m3x4 false 0x7e7e7e7e 0x00595801,
    out e4m3x4 e4m3x4 true 0x7e7e7e7e 0x00595801)
    = ([997, 997, 999, 0x7e], [0x7e, 0x7e, 0x7e, 0x7e]) := by decide +kernel
-- The same with the sign minus (`-0` in element 3).
example : (out e4m3x4 e4m3x4 false 0xfefefefe 0x80d9d881,
    out e4m3x4 e4m3x4 true 0xfefefefe 0x80d9d881)
    = ([997, 997, 999, 0xfe], [0xfe, 0xfe, 0xfe, 0xfe]) := by decide +kernel
-- `.e5m2` has no such sentence: `57344 + 2048` rounds to 57344 and is that.
example : out e5m2x4 e5m2x4 false 0x00000068 0x0000007b = [0x7b, 0x00, 0x00, 0x00] := by
  decide +kernel
-- `.e5m2`: `57344 + 57344` is the infinity, and with `.satfinite` 57344; the infinity plus 1
--   likewise; minus infinity plus infinity, and a NaN plus 1, are NaNs with `.satfinite` too.
example : (out e5m2x4 e5m2x4 false 0x7ffc7c7b 0x3c7c3c7b,
    out e5m2x4 e5m2x4 true 0x7ffc7c7b 0x3c7c3c7b)
    = ([0x7c, 0x7c, 999, 999], [0x7b, 0x7b, 999, 999]) := by decide +kernel
-- From `.e5m2` to `.e4m3`: an infinity is beyond `.e4m3`, a NaN without `.satfinite` and 448
--   of its sign with it; `1 + 1` is 2; `2^-16 + 1` is 1.
example : (out e4m3x4 e5m2x4 false 0x013cfc7c 0x38383838,
    out e4m3x4 e5m2x4 true 0x013cfc7c 0x38383838)
    = ([999, 999, 0x40, 0x38], [0x7e, 0xfe, 0x40, 0x38]) := by decide +kernel
-- `.e3m2x4`: six bits of each byte, the two above them not read (here they are set): 1, -28
--   (the largest), 2^-4 (the smallest), 28; plus `+0`.
example : out e4m3x4 e3m2x4 false 0x9f413fcc 0 = [0x38, 0xde, 0x18, 0x5e] := by
  decide +kernel
-- `.e2m3x4`: 1, -7.5 (the largest), 2^-3 (the smallest), 3, with bits set above the six.
example : out e4m3x4 e2m3x4 false 0x54813fc8 0 = [0x38, 0xcf, 0x20, 0x44] := by
  decide +kernel
-- `.e2m1x4`: four nibbles of 16 bits, 1, -6 (the largest), 0.5 (the smallest), 1.5.
example : out e4m3x4 e2m1x4 false 0x31f2 0 = [0x38, 0xcc, 0x30, 0x3c] := by
  decide +kernel
-- `.e2m1p4x4`: the low nibble of each byte, the high one not read (here it is set).
example : out e4m3x4 e2m1p4x4 false 0x03f15fa2 0 = [0x38, 0xcc, 0x30, 0x3c] := by
  decide +kernel
-- `.ue8m0x4`: 1, 2^-127 (rounded to `+0`), the NaN `0xff`, 2^127 (beyond the format: a NaN,
--   with `.satfinite` 448).
example : (out e4m3x4 ue8m0x4 false 0xfeff007f 0, out e4m3x4 ue8m0x4 true 0xfeff007f 0)
    = ([0x38, 0x00, 999, 999], [0x38, 0x00, 999, 0x7e]) := by decide +kernel
-- To `.e5m2`: 2^-16 is its smallest number; 2^-17, half of it, a tie, goes to `+0`; 1; 2^127
--   is the infinity, with `.satfinite` 57344.
example : (out e5m2x4 ue8m0x4 false 0xfe7f6e6f 0, out e5m2x4 ue8m0x4 true 0xfe7f6e6f 0)
    = ([0x01, 0x00, 0x3c, 0x7c], [0x01, 0x00, 0x3c, 0x7b]) := by decide +kernel
-- `c` is read in the format of `d`: `0x3c` is 1 in `.e5m2`, 1.5 in `.e4m3`.
example : (out e5m2x4 e5m2x4 false 0 0x3c3c3c3c, out e4m3x4 e4m3x4 false 0 0x3c3c3c3c)
    = ([0x3c, 0x3c, 0x3c, 0x3c], [0x3c, 0x3c, 0x3c, 0x3c]) := by decide +kernel
example : (out e5m2x4 e4m3x4 false 0x3c3c3c3c 0) = [0x3e, 0x3e, 0x3e, 0x3e] := by
  decide +kernel

/-! ### Without a rounding modifier

Where the assembler fuses, an element is the exact product a multiplication of the group
left plus the other operand, rounded once. Here the product is `1 + 2^-6` in each element
and the other operand `1/16`: their sum is above the tie `1 + 1/16`, so it rounds to 1.125
(`0x39`), where `1 + 1/16` rounds to 1. The product is used only with the mark of the type
of `d`, and in `a` only where `a` has that type. -/

open PTX.Instructions in
def product (tag : Nat) : Option Exact :=
  some ⟨List.replicate 4 (.finite (1 + 1 / 64)), tag⟩

open PTX.Instructions in
def unrounded (ta : DataType) (k : Nat) (ea ec : Option Exact) (a c : Nat) : List Nat :=
  (AddAlt.fused (form e4m3x4 ta false false) k ea ec (BitVec.ofNat _ a)
    (BitVec.ofNat _ c)).map (code e4m3x4)

open PTX.Instructions in
example : [unrounded e4m3x4 0 none (product (Alt.mark e4m3x4)) 0x18181818 0x38383838,
    unrounded e4m3x4 fuseRight none (product (Alt.mark e4m3x4)) 0x18181818 0x38383838,
    unrounded e4m3x4 fuseRight none (product (Alt.mark e5m2x4)) 0x18181818 0x38383838,
    unrounded e4m3x4 fuseLeft (product (Alt.mark e4m3x4)) none 0x38383838 0x18181818,
    unrounded e5m2x4 fuseLeft (product (Alt.mark e4m3x4)) none 0x3c3c3c3c 0x18181818,
    unrounded e4m3x4 fuseLeft none (product (Alt.mark e4m3x4)) 0x38383838 0x18181818]
  = [[0x38, 0x38, 0x38, 0x38], [0x39, 0x39, 0x39, 0x39], [0x38, 0x38, 0x38, 0x38],
     [0x39, 0x39, 0x39, 0x39], [0x38, 0x38, 0x38, 0x38], [0x38, 0x38, 0x38, 0x38]] := by
  decide +kernel

/-! ### A NaN result: the oracle chooses

```
0  mov.b32 %a, 0x3838387e
1  add.rn.e4m3x4.e4m3x4 %d, %a, %a      // 448 + 448 is a NaN; 1 + 1 is 2 (0x40)
2  add.rn.satfinite.e4m3x4.e4m3x4 %e, %a, %a   // 448, 2, 2, 2: nothing is asked
3  mov.b32 %c, 0x38383858
4  add.rn.e4m3x4.e4m3x4 %f, %a, %c      // 448 + 16 = 464: no value, the program stops
```

One answer for the instruction: element 0 a NaN of `.e4m3` (`0x7f` or `0xff`), the others
`0x40`. -/

def kernelNaN : List Stmt :=
  [reg b32 "%a", reg b32 "%d", reg b32 "%e", reg b32 "%c", reg b32 "%f",
   ins "mov" ["b32"] [r "%a", n 0x3838387e],
   ins "add" ["rn", "e4m3x4", "e4m3x4"] [r "%d", r "%a", r "%a"],
   ins "add" ["rn", "satfinite", "e4m3x4", "e4m3x4"] [r "%e", r "%a", r "%a"],
   ins "mov" ["b32"] [r "%c", n 0x38383858],
   ins "add" ["rn", "e4m3x4", "e4m3x4"] [r "%f", r "%a", r "%c"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the `mov` and then `k` more steps with these answers of the oracle: the registers
`%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelNaN])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 1 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨1, ⟨b32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨2, ⟨b32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- The oracle's NaN is element 0, either NaN of `.e4m3`.
example : withOracle [0x4040407f] 1 = some (.inr (some 0x4040407f, none, [])) := by
  decide +kernel
example : withOracle [0x404040ff] 1 = some (.inr (some 0x404040ff, none, [])) := by
  decide +kernel
-- What is asked of the oracle (`fitsValues`; an answer that does not fit is no behaviour
--   of the program, `admitted_writeFloats_nan`): element 0 a NaN of `.e4m3`, either of the
--   two, and the others `0x40`. A number in element 0, or another number in element 1, does
--   not fit.
open PTX.Instructions in
def asked (bits : Nat) : Bool :=
  match formatOf e4m3x4 with
  | some fmt =>
    fitsValues e4m3x4 fmt (AddAlt.values (form e4m3x4 e4m3x4 true false)
      (BitVec.ofNat _ 0x3838387e) (BitVec.ofNat _ 0x3838387e)) (BitVec.ofNat _ bits)
  | none => false

example : [asked 0x4040407f, asked 0x404040ff, asked 0x4040407e, asked 0x4040417f,
    asked 0x40404000] = [true, true, false, false, false] := by decide +kernel
-- With `.satfinite` nothing is asked: the answer that is left stays.
example : withOracle [0x4040407f, 5] 2 = some (.inr (some 0x4040407f, some 0x4040407e, [5])) := by
  decide +kernel
-- A sum the section gives no value for: the `add` after the second `mov` stops as
--   `unsupported`, with the reason that names the sentence.
example : withOracle [0x4040407f] 4
    = some (.inl (.failed (.unsupported PTX.Instructions.Alt.unsaidWhy))) := by decide +kernel

end PTX.Tests.Instructions.AddAlt
