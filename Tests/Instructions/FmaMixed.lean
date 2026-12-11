module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for mixed-precision `fma`

What the decoder of `PTXLean/Instructions/FmaMixed.lean` says, with one example for each
probe on mixed-precision `fma` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them; the probes `fma-mixed` and the
like have their examples in `Tests/Instructions/Fma.lean`); when the instruction is
available; what it computes; and a kernel in which the oracle chooses a NaN. The results
are compared with an RTX 5090 in `Tests/Instructions/FmaMixedResults.lean` (by the
kernel). The expected values of the examples here were computed by the reference of
`scripts/probes/fma-mixed.py`, in exact fractions, not by the model.
-/

namespace PTX.Tests.Instructions.FmaMixed

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### Forms

The forms on packed types are from PTX 9.4, which the `ptxas` of CUDA 13.2 does not know:
it rejects every one of them, and what is said of them here follows the spec alone. They
are refused by name: the section does not say what the elements of `b` are. -/

-- fmam-rz
example : verdict (ins "fma" ["rz", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-rm
example : verdict (ins "fma" ["rm", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-rp
example : verdict (ins "fma" ["rp", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-example: the example of the spec
example : verdict (ins "fma" ["rz", "sat", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-bf16
example : verdict (ins "fma" ["rn", "f32", "bf16"] [r "%f", r "%bh", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-bf16-sat
example : verdict (ins "fma" ["rp", "sat", "f32", "bf16"] [r "%f", r "%bh", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-unrounded: a rounding modifier is required, "no default" (`SPEC` for the sweep)
example : verdict (ins "fma" ["f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-unrounded-sat
example : verdict (ins "fma" ["sat", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-bf16-unrounded
example : verdict (ins "fma" ["f32", "bf16"] [r "%f", r "%bh", r "%bh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-bf16-f16-register
example : verdict (ins "fma" ["rn", "f32", "bf16"] [r "%f", r "%fh", r "%bh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-bf16-f16-register-b
example : verdict (ins "fma" ["rn", "f32", "bf16"] [r "%f", r "%bh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-f16-bits-registers
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%bh", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-f16-mixed-registers
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-ftz
example : verdict (ins "fma" ["rn", "ftz", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-relu
example : verdict (ins "fma" ["rn", "relu", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-oob
example : verdict (ins "fma" ["rn", "oob", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-satfinite
example : verdict (ins "fma" ["rn", "satfinite", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-cc
example : verdict (ins "fma" ["rn", "cc", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-types-swapped
example : verdict (ins "fma" ["rn", "f16", "f32"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-two-singles
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fmam-single-factor
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fmam-half-addend
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmam-half-destination
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%fh", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-u16-register
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%h", r "%f"])
    = .invalid := by decide +kernel
-- fmam-u32-register
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%r"])
    = .invalid := by decide +kernel
-- fmam-u32-destination
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%r", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-double-register
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%fd"])
    = .invalid := by decide +kernel
-- fmam-bits-registers
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%br", r "%fh", r "%fh", r "%br"])
    = .accepted := by decide +kernel
-- fmam-constant
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", dec 1.0])
    = .accepted := by decide +kernel
-- fmam-hex-constant
example : verdict (ins "fma" ["rn", "f32", "f16"]
    [r "%f", r "%fh", r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- fmam-double-constant
example : verdict (ins "fma" ["rn", "f32", "f16"]
    [r "%f", r "%fh", r "%fh", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .accepted := by decide +kernel
-- fmam-negative-constant
example : verdict (ins "fma" ["rm", "f32", "bf16"] [r "%f", r "%bh", r "%bh", .const (.un .neg (.float 1.5))])
    = .accepted := by decide +kernel
-- fmam-integer-constant
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", n 1])
    = .invalid := by decide +kernel
-- fmam-half-constant: the 16-bit factors are not constants
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", dec 1.0, r "%f"])
    = .invalid := by decide +kernel
-- fmam-half-hex-constant
example : verdict (ins "fma" ["rn", "f32", "f16"]
    [r "%f", .atom (.imm (.f32Bits 0x3f800000)), r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-half-bits-constant
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", n 0x3c00, r "%f"])
    = .invalid := by decide +kernel
-- fmam-component-source
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", sel "%vh" 0, sel "%vh" 1, sel "%vb" 1])
    = .accepted := by decide +kernel
-- fmam-bf16-component-source
example : verdict (ins "fma" ["rn", "f32", "bf16"] [r "%f", sel "%vh" 0, r "%bh", sel "%vf" 2])
    = .accepted := by decide +kernel
-- fmam-component-destination
example : verdict (ins "fma" ["rn", "f32", "f16"] [sel "%vb" 0, r "%fh", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- fmam-v4-component-destination
example : verdict (ins "fma" ["rm", "f32", "bf16"] [sel "%vf" 3, r "%bh", r "%bh", sel "%vf" 2])
    = .accepted := by decide +kernel
-- fmam-guarded-component: DEVICE: a guarded write to a component (D1)
example : verdict (ins "fma" ["rn", "f32", "f16"] [sel "%vb" 0, r "%fh", r "%fh", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- fmam-sat-component: DEVICE: `.sat` with a component as destination does not clamp (D2)
example : verdict (ins "fma" ["rz", "sat", "f32", "f16"] [sel "%vb" 1, r "%fh", r "%fh", r "%f"])
    = .undefined := by decide +kernel
-- fmam-half-component-source
example : verdictH (ins "fma" ["rn", "f32", "f16"] [r "%f", sel "%vfh" 1, sel "%vfh" 0, sel "%vf" 3])
    = .accepted := by decide +kernel
-- fmam-packed-half-register
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%hx", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-component-wide
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", sel "%vb" 0, r "%f"])
    = .invalid := by decide +kernel
-- fmam-vector
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%vh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-bucket
example : verdict (ins "fma" ["rn", "f32", "f16"] [.atom .bucket, r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-special-register
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%laneid"])
    = .invalid := by decide +kernel
-- fmam-guard
example : verdict (ins "fma" ["rp", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel
-- fmam-integer-type
example : verdict (ins "fma" ["rn", "u32", "f16"] [r "%r", r "%fh", r "%fh", r "%r"])
    = .invalid := by decide +kernel
-- fmam-rounding-twice
example : verdict (ins "fma" ["rn", "rz", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-three-operands
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmam-five-operands
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fmam-three-types
example : verdict (ins "fma" ["rn", "f32", "f16", "f32"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-packed-narrow
example : verdict (ins "fma" ["rn", "f32", "f16x2"] [r "%f", r "%br", r "%br", r "%f"])
    = .invalid := by decide +kernel
-- fmam-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "fma" ["rn", "sat", "sat", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-sat-last: STRICTER: the order of the syntax, `{.rnd}{.sat}` and then the types; the
--   example of the section has it too
example : verdict (ins "fma" ["rz", "f32", "f16", "sat"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-rounding-after-types: STRICTER
example : verdict (ins "fma" ["f32", "f16", "rn"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-sat-before-rounding: STRICTER
example : verdict (ins "fma" ["sat", "rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-sat-between-types: STRICTER
example : verdict (ins "fma" ["rn", "f32", "sat", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-modifier-order: STRICTER
example : verdict (ins "fma" ["f32", "sat", "bf16", "rm"] [r "%f", r "%bh", r "%bh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-pred-modifier: STRICTER: `.pred` as a modifier
example : verdict (ins "fma" ["rn", "pred", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-function: STRICTER: a function as a source
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "inc"])
    = .invalid := by decide +kernel
-- fmam-kernel: STRICTER
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "k"])
    = .invalid := by decide +kernel
-- fmam-function-factor: STRICTER: a function as a factor
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "inc", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmam-packed: PART: refused by name (the section does not say what the elements of `b` are);
--   in the spec from PTX 9.4, the ptxas of CUDA 13.2 does not know it
example : verdict (ins "fma" ["rp", "f32x2", "bf16x2", "f32x2", "f32x2"]
    [r "%bd", r "%br", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- fmam-packed-component: PART
example : verdict (ins "fma" ["rz", "f32x2", "f16x2", "f32x2", "f32x2"]
    [sel "%vd" 1, sel "%vb" 0, r "%bd", sel "%vd" 0])
    = .undefined := by decide +kernel
-- fmam-packed-guarded-component: PART
example : verdict (ins "fma" ["rm", "f32x2", "f16x2", "f32x2", "f32x2"]
    [sel "%vd" 1, r "%br", r "%bd", r "%bd"] (gd "%p"))
    = .undefined := by decide +kernel
-- fmam-packed-unrounded: a rounding modifier is required (`SPEC` for the sweep)
example : verdict (ins "fma" ["f32x2", "f16x2", "f32x2", "f32x2"] [r "%bd", r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fmam-packed-sat
example : verdict (ins "fma" ["rn", "sat", "f32x2", "f16x2", "f32x2", "f32x2"]
    [r "%bd", r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fmam-packed-ftz
example : verdict (ins "fma" ["rn", "ftz", "f32x2", "f16x2", "f32x2", "f32x2"]
    [r "%bd", r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fmam-packed-half-b: `b` of a packed 16-bit type is not the syntax of the section
example : verdict (ins "fma" ["rn", "f32x2", "f16x2", "f16x2", "f32x2"]
    [r "%bd", r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- fmam-packed-half-b-register
example : verdict (ins "fma" ["rn", "f32x2", "f16x2", "f32x2", "f32x2"]
    [r "%bd", r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- fmam-packed-constant
example : verdict (ins "fma" ["rn", "f32x2", "f16x2", "f32x2", "f32x2"]
    [r "%bd", r "%br", r "%bd", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .invalid := by decide +kernel
-- fmam-packed-order
example : verdict (ins "fma" ["f32x2", "f16x2", "f32x2", "f32x2", "rn"]
    [r "%bd", r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel

/-! ### The reasons of the refusals

Each names what is wrong with the form. -/

open PTX.Instructions in
def why (mods : List String) (ops : List LAtom) (guarded : Bool := false) : String :=
  match FmaMixed.parse { opcode := "fma", mods, operands := ops.map .atom, guarded } with
  | .error (.invalid w) => w
  | .error (.unsupported w) => w
  | .error _ => "another error"
  | .ok _ => ""

def hr : LAtom := .reg ⟨0, ⟨f16, 1⟩⟩
def fr : LAtom := .reg ⟨1, ⟨f32, 1⟩⟩
def wr : LAtom := .reg ⟨2, ⟨b32, 1⟩⟩
def dr : LAtom := .reg ⟨3, ⟨b64, 1⟩⟩

example : (why ["f32", "f16"] [fr, hr, hr, fr], why ["rn", "ftz", "f32", "f16"] [fr, hr, hr, fr],
    why ["rn", "pred", "f32", "f16"] [fr, hr, hr, fr],
    why ["rn", "sat", "f32x2", "f16x2", "f32x2", "f32x2"] [dr, wr, dr, dr],
    why ["rn", "f32x2", "bf16x2", "f32x2", "f32x2"] [dr, wr, dr, dr])
    = ("fma: a rounding modifier is required (\"no default\")",
       "fma: mixed precision has no .ftz",
       "fma: a modifier that the syntax of mixed-precision fma does not have",
       "fma: .sat does not go with the packed types",
       "fma.f32x2.bf16x2.f32x2.f32x2: the syntax gives b the type .f32x2 and the semantics \
         reads b[0:15] and b[16:31], so the section does not say what the elements of b are") := by
  decide +kernel

/-! ### The instruction is a feature

`fma.f32.f16` and `fma.f32.bf16` are from PTX 8.6 and require `sm_100`. Each form names a
feature of its own, by the name `ptxas` gives it; the feature table of the instruction set
has the rule of the spec (`Instructions/Features.lean`, `Mixed.scalarSince`). -/

def mixedOn (version : Version) (sm : Nat) (narrow : String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", reg b16 "%h",
      ins "fma" ["rn", "f32", narrow] [r "%f", r "%h", r "%h", r "%f"], ret]] version sm)).toOption.isSome

-- fmam-target, and the target of the other probes
example : (mixedOn ⟨9, 2⟩ 100 "f16", mixedOn ⟨8, 6⟩ 100 "bf16", mixedOn ⟨9, 2⟩ 120 "f16")
    = (true, true, true) := by decide +kernel
-- fmam-target-lower, fmam-target-lower-bf16: TARGET: `sm_100` or higher
example : (mixedOn ⟨9, 2⟩ 90 "f16", mixedOn ⟨9, 2⟩ 90 "bf16") = (false, false) := by
  decide +kernel
-- Before PTX 8.6 (`ptxas`: "requires PTX ISA .version 8.6 or later").
example : (mixedOn ⟨8, 5⟩ 100 "f16", mixedOn ⟨8, 5⟩ 100 "bf16") = (false, false) := by
  decide +kernel

/-! ### What the instruction computes

The operands and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of `fma.rnd{.sat}.f32.f16` of two half-precision encodings and a
single-precision one; `none` for a NaN. -/
def half (rnd : RoundingMode) (sat : Bool) (a b c : Nat) : Option Nat :=
  match FmaMixed.valueOf rnd sat (FloatFormat.binary16.decodeNat a)
      (FloatFormat.binary16.decodeNat b) (FloatFormat.binary32.decodeNat c) with
  | .nan => none
  | v    => FloatFormat.binary32.encode? v

open PTX.Instructions in
/-- The same for `fma.rnd{.sat}.f32.bf16`. -/
def brain (rnd : RoundingMode) (sat : Bool) (a b c : Nat) : Option Nat :=
  (formatOf bf16).bind fun fmt =>
    match FmaMixed.valueOf rnd sat (fmt.decodeNat a) (fmt.decodeNat b)
        (FloatFormat.binary32.decodeNat c) with
    | .nan => none
    | v    => FloatFormat.binary32.encode? v

-- The conversion changes no value: `1 * 1`, `2^-24 * 1` (the smallest half-precision
--   number), `65504 * 1` (the largest); the product of the two smallest, `2^-48`, and of
--   the two largest, `65504^2`, are singles.
example : [half .rn false 0x3c00 0x3c00 0, half .rn false 0x0001 0x3c00 0,
    half .rn false 0x7bff 0x3c00 0, half .rn false 0x0001 0x0001 0,
    half .rn false 0x7bff 0x7bff 0]
  = [some 0x3f800000, some 0x33800000, some 0x477fe000, some 0x27800000, some 0x4f7fc004] := by
  decide +kernel

-- One rounding of the exact result: `1 * 1 + 2^-24` is halfway between 1 and the next
--   single; to nearest it is 1, toward plus infinity the next. `2^-12 * 2^-12 + 1` is the
--   same tie, made by the product; with `c` the next number the even neighbour is above.
--   `(1 + 2^-10)^2 + 4096`: the product's last bits, `2^-20`, decide toward plus infinity;
--   `(1 + 2^-10)^2 - 1` is exact, `2^-9 + 2^-20`.
example : [half .rn false 0x3c00 0x3c00 0x33800000, half .rz false 0x3c00 0x3c00 0x33800000,
    half .rm false 0x3c00 0x3c00 0x33800000, half .rp false 0x3c00 0x3c00 0x33800000,
    half .rn false 0x0c00 0x0c00 0x3f800000, half .rn false 0x0c00 0x0c00 0x3f800001,
    half .rn false 0x3c01 0x3c01 0x45800000, half .rp false 0x3c01 0x3c01 0x45800000,
    half .rn false 0x3c01 0x3c01 0xbf800000]
  = [some 0x3f800000, some 0x3f800000, some 0x3f800000, some 0x3f800001, some 0x3f800000,
     some 0x3f800002, some 0x45800804, some 0x45800805, some 0x3b001000] := by
  decide +kernel

-- Zeros: `+0 * 1 + (-0)` is `+0`, and `-0` toward minus infinity; `-0 * 1 + (-0)` is `-0`;
--   `3 * 2 - 6` is `+0`, and `-0` toward minus infinity. Overflow by `c`: `65504^2` and
--   the largest single stay the largest single to nearest, and are infinity toward plus
--   infinity.
example : [half .rn false 0x0000 0x3c00 0x80000000, half .rm false 0x0000 0x3c00 0x80000000,
    half .rn false 0x8000 0x3c00 0x80000000, half .rn false 0x4200 0x4000 0xc0c00000,
    half .rm false 0x4200 0x4000 0xc0c00000, half .rn false 0x7bff 0x7bff 0x7f7fffff,
    half .rp false 0x7bff 0x7bff 0x7f7fffff]
  = [some 0x00000000, some 0x80000000, some 0x80000000, some 0x00000000, some 0x80000000,
     some 0x7f7fffff, some 0x7f800000] := by decide +kernel

-- NaNs: infinity times zero (whatever `c` is), infinity minus infinity, a NaN as a factor
--   and as `c`. Infinities: times 1 plus 1, and `c` minus infinity; `-inf * -1 + 1`.
example : [half .rn false 0x7c00 0x0000 0x3f800000, half .rn false 0x7c00 0x3c00 0xff800000,
    half .rn false 0x7e00 0x3c00 0x3f800000, half .rn false 0x3c00 0x3c00 0x7fc00000,
    half .rn false 0x7c00 0x3c00 0x3f800000, half .rn false 0x3c00 0x3c00 0xff800000,
    half .rn false 0xfc00 0xbc00 0x3f800000]
  = [none, none, none, none, some 0x7f800000, some 0xff800000, some 0x7f800000] := by
  decide +kernel

-- `.sat`: `0.75 + 0.75` is 1; a negative result, a NaN (infinity times zero) and `-0` are
--   `+0`; `0.5 + 0.25` stays; infinity is 1.
example : [half .rn true 0x3a00 0x3c00 0x3f400000, half .rn true 0xb800 0x3c00 0x3e800000,
    half .rn true 0x7c00 0x0000 0x3f800000, half .rn true 0x8000 0x3c00 0x80000000,
    half .rn true 0x3800 0x3c00 0x3e800000, half .rz true 0x7c00 0x3c00 0x3f800000]
  = [some 0x3f800000, some 0x00000000, some 0x00000000, some 0x00000000, some 0x3f400000,
     some 0x3f800000] := by decide +kernel

-- `.bf16`: the 16 bits are the upper half of a single; `0x3c00` is `2^-7`. A product above
--   the largest single, `2^127 * 2`, brought back by minus the largest single is
--   `2^128 - (2^128 - 2^104) = 2^104`, where a rounded product would be infinity and the
--   result a NaN; alone it is infinity, toward zero the largest single; plus minus infinity
--   it is minus infinity.
example : [brain .rn false 0x3f80 0x3f80 0, brain .rn false 0x3c00 0x3c00 0,
    brain .rn false 0x7f00 0x4000 0xff7fffff, brain .rn false 0x7f00 0x4000 0,
    brain .rz false 0x7f00 0x4000 0, brain .rn false 0x7f7f 0x4000 0xff800000]
  = [some 0x3f800000, some 0x38800000, some 0x73800000, some 0x7f800000, some 0x7f7fffff,
     some 0xff800000] := by decide +kernel

-- A product below the smallest subnormal single, `2^-133 * 2^-133`: beside 1 it is lost to
--   nearest and decides toward plus infinity; beside -1 toward zero it takes 1 down; alone
--   it is `+0` to nearest, the smallest subnormal single toward plus infinity, and with a
--   negative factor toward minus infinity the negative one. `2^-63 * 2^-64` is the subnormal
--   single `2^-127`.
example : [brain .rn false 0x0001 0x0001 0x3f800000, brain .rp false 0x0001 0x0001 0x3f800000,
    brain .rz false 0x0001 0x0001 0xbf800000, brain .rn false 0x0001 0x0001 0,
    brain .rp false 0x0001 0x0001 0, brain .rm false 0x8001 0x0001 0,
    brain .rn false 0x2000 0x1f80 0]
  = [some 0x3f800000, some 0x3f800001, some 0xbf7fffff, some 0x00000000, some 0x00000001,
     some 0x80000001, some 0x00400000] := by decide +kernel

/-! ### A NaN result: the oracle chooses

```
0  mov.b16 %a, 0x7c00               // infinity, in half precision
1  mov.b16 %z, 0x0000               // zero
2  mov.b16 %one, 0x3c00             // 1, in half precision
3  mov.f32 %c, 0f3f800000
4  fma.rn.f32.f16 %d, %a, %z, %c    // infinity times zero: a NaN
5  fma.rn.f32.f16 %e, %one, %one, %c   // 1 * 1 + 1
6  fma.rn.sat.f32.f16 %d, %a, %z, %c   // with `.sat` the NaN is +0, and nothing is asked
``` -/

def kernelNaN : List Stmt :=
  [reg b16 "%a", reg b16 "%z", reg b16 "%one", reg f32 "%c", reg f32 "%d", reg f32 "%e",
   ins "mov" ["b16"] [r "%a", n 0x7c00],
   ins "mov" ["b16"] [r "%z", n 0],
   ins "mov" ["b16"] [r "%one", n 0x3c00],
   ins "mov" ["f32"] [r "%c", .const (.f32Bits 0x3f800000)],
   ins "fma" ["rn", "f32", "f16"] [r "%d", r "%a", r "%z", r "%c"],
   ins "fma" ["rn", "f32", "f16"] [r "%e", r "%one", r "%one", r "%c"],
   ins "fma" ["rn", "sat", "f32", "f16"] [r "%d", r "%a", r "%z", r "%c"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the four `mov`s and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelNaN])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 4 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨4, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨5, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- The oracle's NaN is the result.
example : withOracle [0x7fffffff] 1 = some (.inr (some 0x7fffffff, none, [])) := by decide +kernel
example : withOracle [0xffc00123] 1 = some (.inr (some 0xffc00123, none, [])) := by decide +kernel
-- The second `fma` has a number as result and asks nothing: the answer stays. So does the
-- third, which clamps the NaN to `+0`.
example : withOracle [0x7fffffff, 5] 2 = some (.inr (some 0x7fffffff, some 0x40000000, [5])) := by
  decide +kernel
example : withOracle [0x7fffffff, 5] 3 = some (.inr (some 0x00000000, some 0x40000000, [5])) := by
  decide +kernel

end PTX.Tests.Instructions.FmaMixed
