module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `mad`

What the decoder of `PTXLean/Instructions/MadFloat.lean` says, with one example for each
probe on floating-point `mad` of `scripts/probes/instructions.sh` (the `madf-` cases), under
the same name (`Tests/Instructions/Common.lean` says how to read them). The cases of other
targets and versions are checked with the feature table (`seenAt`): a module of that
version and target, as `ptxas` was given it. Then that `mad` and `fma` are one program for
each form the decoders accept, what `mad` computes on a few operands an RTX 5090 ran
(`scripts/probes/mad-float.py`; all of them in `Tests/Instructions/MadFloatVectors.lean`),
and a kernel in which `mad` and `fma` write the same.
-/

namespace PTX.Tests.Instructions.MadFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- What the check of a module says, with the feature table of the instruction set. -/
inductive Seen where
  | accepted
  /-- The instruction decodes, and a feature it uses is not there under the version and
  the target. -/
  | unavailable
  | invalid
  /-- Valid PTX that is not defined. -/
  | undefined
  | other
deriving DecidableEq, Repr

/-- A module of the version and the target `sm_N`, without `.address_size` before PTX 2.3,
whose kernel has the registers `%f` (`.f32`), `%p` (`.pred`), and `%fd` (`.f64`) if `fd`,
and the instruction. -/
def moduleAt (version : Version) (sm : Nat) (fd : Bool) (i : Stmt) : Module :=
  { version, target := { arch := ⟨sm, .base⟩ },
    addressSize := if decide (⟨2, 3⟩ ≤ version) then some .a64 else none,
    items := [kernel ([reg f32 "%f", reg pred "%p"] ++ (if fd then [reg f64 "%fd"] else []) ++
      [i, ret])] }

/-- What the check says of an instruction under a version and a target; `%fd` is declared
where the instruction names `.f64`. -/
def seenAt (version : Version) (sm : Nat) (i : Stmt) : Seen :=
  let fd := match i with
    | .instr ins => ins.mods.contains "f64"
    | _ => false
  match PTX.Instructions.checkModule (moduleAt version sm fd i) with
  | .ok _ => .accepted
  | .error (.core (.unavailable _ _ _)) => .unavailable
  | .error (.core (.unavailableType _ _ _)) => .unavailable
  | .error (.core (.link (.decode _ _ (.invalid _)))) => .invalid
  | .error (.core (.link (.decode _ _ (.unsupported _)))) => .undefined
  | .error _ => .other

/-! ### mad, floating point (9.7.3.7): rounding, modifiers and types -/

-- madf-rn-f32
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-rn-f64
example : verdict (ins "mad" ["rn", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- madf-rz-f32
example : verdict (ins "mad" ["rz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-rz-f64
example : verdict (ins "mad" ["rz", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- madf-rm-f32
example : verdict (ins "mad" ["rm", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-rm-f64
example : verdict (ins "mad" ["rm", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- madf-rp-f32
example : verdict (ins "mad" ["rp", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-rp-f64
example : verdict (ins "mad" ["rp", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- madf-ftz
example : verdict (ins "mad" ["rn", "ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-sat
example : verdict (ins "mad" ["rz", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-ftz-sat
example : verdict (ins "mad" ["rm", "ftz", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-no-rounding: the form of `.target sm_1x`: for sm_20 and higher a rounding modifier is required from PTX 2.0 (`units/9.7.3.7.marks`, SPEC)
example : verdict (ins "mad" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-ftz-no-rounding
example : verdict (ins "mad" ["ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-sat-no-rounding
example : verdict (ins "mad" ["sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-ftz-sat-no-rounding
example : verdict (ins "mad" ["ftz", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-f64-no-rounding: a rounding modifier is required for `mad.f64` from PTX 1.4
example : verdict (ins "mad" ["f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- madf-two-roundings
example : verdict (ins "mad" ["rn", "rz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-rn-twice
example : verdict (ins "mad" ["rn", "rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-rna
example : verdict (ins "mad" ["rna", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-approx
example : verdict (ins "mad" ["approx", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-ftz-twice
example : verdict (ins "mad" ["rn", "ftz", "ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-sat-twice: STRICTER: the syntax has `.sat` once
example : verdict (ins "mad" ["rn", "sat", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-sat-twice-after-type: STRICTER
example : verdict (ins "mad" ["rn", "sat", "f32", "sat"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-f64-sat: the syntax has `.sat` with `.f32` only
example : verdict (ins "mad" ["rn", "sat", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- madf-f64-ftz
example : verdict (ins "mad" ["rn", "ftz", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- madf-f64-ftz-after-type
example : verdict (ins "mad" ["rn", "f64", "ftz"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- madf-f16: no half-precision `mad` (9.7.4)
example : verdict (ins "mad" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- madf-f16x2
example : verdict (ins "mad" ["rn", "f16x2"] [r "%hx", r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- madf-bf16
example : verdict (ins "mad" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- madf-f32x2: `fma` has `.f32x2`, `mad` does not
example : verdict (ins "mad" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- madf-two-types
example : verdict (ins "mad" ["rn", "f32", "f64"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-mixed
example : verdict (ins "mad" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- madf-relu
example : verdict (ins "mad" ["rn", "relu", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-satfinite
example : verdict (ins "mad" ["rn", "satfinite", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-oob
example : verdict (ins "mad" ["rn", "oob", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-cc: `.cc` goes with the integer types of `mad.cc` (9.7.2.5)
example : verdict (ins "mad" ["rn", "cc", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-pred-modifier
example : verdict (ins "mad" ["rn", "pred", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel

/-! ### mad, floating point (9.7.3.7): operands -/

-- madf-bits-registers: a `.b32` register goes with `.f32`
example : verdict (ins "mad" ["rn", "f32"] [r "%br", r "%br", r "%f", r "%br"])
    = .accepted := by decide +kernel
-- madf-b64-registers
example : verdict (ins "mad" ["rz", "f64"] [r "%bd", r "%bd", r "%fd", r "%bd"])
    = .accepted := by decide +kernel
-- madf-u32-source
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%r", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-u32-destination
example : verdict (ins "mad" ["rn", "f32"] [r "%r", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-f64-source-in-f32
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- madf-constants
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", dec 2.5, .const (.f32Bits 0x3f800000)])
    = .accepted := by decide +kernel
-- madf-all-constants
example : verdict (ins "mad" ["rp", "f32"] [r "%f", dec 1.5, dec 2.5, dec 3.5])
    = .accepted := by decide +kernel
-- madf-integer-constant
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", .const (.int 2), r "%f"])
    = .invalid := by decide +kernel
-- madf-double-constant
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", .const (.f64Bits 0x4004000000000000), r "%f"])
    = .accepted := by decide +kernel
-- madf-f64-decimal-constant
example : verdict (ins "mad" ["rm", "f64"] [r "%fd", dec 1.5, r "%fd", .const (.f64Bits 0x3ff0000000000000)])
    = .accepted := by decide +kernel
-- madf-single-constant-f64: STRICTER: ptxas zero-extends the 32 bits
example : verdict (ins "mad" ["rn", "f64"] [r "%fd", r "%fd", .const (.f32Bits 0x40200000), r "%fd"])
    = .invalid := by decide +kernel
-- madf-special-register
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%clock", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-bucket: ptxas is narrower than the text: no bit bucket as destination
example : verdict (ins "mad" ["rn", "f32"] [.atom .bucket, r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-variable
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "g", r "%f"])
    = .invalid := by decide +kernel
-- madf-predicate
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel
-- madf-three-operands
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-five-operands
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-guarded
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- madf-f64-guarded
example : verdict (ins "mad" ["rp", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"] (gd "%p" true))
    = .accepted := by decide +kernel
-- madf-component-source
example : verdict (ins "mad" ["rn", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1, r "%f"])
    = .accepted := by decide +kernel
-- madf-component-destination
example : verdict (ins "mad" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-component-destination-second
example : verdict (ins "mad" ["rz", "ftz", "f32"] [sel "%vb" 1, r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-v4-component-destination
example : verdict (ins "mad" ["rp", "f32"] [sel "%vf" 3, sel "%vf" 2, r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- madf-f64-component-destination
example : verdict (ins "mad" ["rm", "f64"] [sel "%vd" 1, r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- madf-rz-component-source: a component with a directed rounding mode, which `ptxas` takes for `mad` (it does not for `div` and `sqrt.f64`)
example : verdict (ins "mad" ["rz", "f32"] [r "%f", sel "%vf" 0, sel "%vf" 1, sel "%vf" 2])
    = .accepted := by decide +kernel
-- madf-rm-f64-component-source
example : verdict (ins "mad" ["rm", "f64"] [r "%fd", sel "%vd" 0, r "%fd", sel "%vd" 1])
    = .accepted := by decide +kernel
-- madf-rp-f64-component-destination
example : verdict (ins "mad" ["rp", "f64"] [sel "%vd" 0, sel "%vd" 1, r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- madf-component-destination-guard: DEVICE: under a guard that does not hold the device writes the first component into the second (D1)
example : verdict (ins "mad" ["rn", "f32"] [sel "%vb" 1, r "%f", r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- madf-component-destination-guard-first: DEVICE: refused with the others (D1)
example : verdict (ins "mad" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f", r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- madf-f64-component-guard: DEVICE: (D1)
example : verdict (ins "mad" ["rz", "f64"] [sel "%vd" 1, r "%fd", r "%fd", r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- madf-sat-component: DEVICE: `.sat` does not clamp a result written to a component (D2)
example : verdict (ins "mad" ["rn", "sat", "f32"] [sel "%vb" 1, r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- madf-sat-component-ftz: DEVICE: (D2)
example : verdict (ins "mad" ["rm", "ftz", "sat", "f32"] [sel "%vb" 0, r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- madf-sat-component-source
example : verdict (ins "mad" ["rn", "sat", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1, r "%f"])
    = .accepted := by decide +kernel
-- madf-example: the example of the section, `@p mad.f32 d,a,b,c;`, which is of `.target sm_1x`: on sm_120 a rounding modifier is required
example : verdict (ins "mad" ["f32"] [r "%f", r "%f", r "%f", r "%f"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### mad, floating point (9.7.3.7): the order of the modifiers, and operands ptxas takes beyond the spec -/

-- madf-sat-after-type: STRICTER: .sat after the type
example : verdict (ins "mad" ["rn", "f32", "sat"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-rounding-after-type: STRICTER: the rounding modifier after the type
example : verdict (ins "mad" ["f32", "rn"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-f64-rounding-after-type: STRICTER
example : verdict (ins "mad" ["f64", "rz"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- madf-ftz-before-rounding: STRICTER: the rounding modifier after .ftz
example : verdict (ins "mad" ["ftz", "rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-sat-before-rounding: STRICTER: the rounding modifier after .sat
example : verdict (ins "mad" ["sat", "rz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-sat-before-ftz: STRICTER: .ftz after .sat
example : verdict (ins "mad" ["rn", "sat", "ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-reversed: STRICTER: the order of the syntax reversed
example : verdict (ins "mad" ["f32", "sat", "ftz", "rm"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-function: STRICTER: the name of a device function or of the kernel as a source (6.4.4: a function name is an operand of call and mov)
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "inc", r "%f"])
    = .invalid := by decide +kernel
-- madf-kernel: STRICTER
example : verdict (ins "mad" ["rz", "f32"] [r "%f", r "k", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-f64-function: STRICTER
example : verdict (ins "mad" ["rm", "f64"] [r "%fd", r "%fd", r "%fd", r "inc"])
    = .invalid := by decide +kernel

/-! ### mad, floating point (9.7.3.7): other targets and versions. ptxas assembles a module of .target sm_10 to sm_13 for sm_120 -/

-- madf-sm10-no-rounding: PART: the form of `sm_1x`, whose result the text does not fix (MadFloat.lean)
example : seenAt ⟨7, 0⟩ 10 (ins "mad" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- madf-sm13-ftz-sat-no-rounding: PART
example : seenAt ⟨9, 2⟩ 13 (ins "mad" ["ftz", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- madf-sm10-example: PART: the example of the section
example : seenAt ⟨9, 2⟩ 10 (ins "mad" ["f32"] [r "%f", r "%f", r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- madf-sm13-rounded: TARGET: the rounding modifiers of `mad.f32` require sm_20 (a feature)
example : seenAt ⟨9, 2⟩ 13 (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .unavailable := by decide +kernel
-- madf-sm20-no-rounding
example : seenAt ⟨7, 0⟩ 20 (ins "mad" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-sm20-rounded
example : seenAt ⟨7, 0⟩ 20 (ins "mad" ["rz", "ftz", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- madf-sm13-f64
example : seenAt ⟨9, 2⟩ 13 (ins "mad" ["rn", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- madf-sm10-f64: STRICTER: ptxas takes `.f64` on sm_10 in a module without the option `map_f64_to_f32`, and assembles a double-precision DFMA; the section says "mad.f64 requires sm_13 or higher" (the feature of the type)
example : seenAt ⟨9, 2⟩ 10 (ins "mad" ["rn", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .unavailable := by decide +kernel
-- madf-sm13-f64-no-rounding
example : seenAt ⟨9, 2⟩ 13 (ins "mad" ["f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- madf-v13-f64-no-rounding: outside the range of the project (PTX 7.0 to 9.5), from the text; before PTX 1.4 `mad.f64` without a rounding modifier "will map to mad.rn.f64"
example : seenAt ⟨1, 3⟩ 13 (ins "mad" ["f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- madf-v14-f64-no-rounding: outside the range of the project (PTX 7.0 to 9.5), from the text
example : seenAt ⟨1, 4⟩ 13 (ins "mad" ["f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- madf-v13-sat-no-rounding: PART: outside the range of the project (PTX 7.0 to 9.5), from the text
example : seenAt ⟨1, 3⟩ 13 (ins "mad" ["sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- madf-v13-ftz-no-rounding: outside the range of the project (PTX 7.0 to 9.5), from the text; ptxas asks PTX 1.4 for `.ftz` ("Feature '.ftz' requires PTX ISA .version 1.4 or later"), which the section does not say; the model follows ptxas
example : seenAt ⟨1, 3⟩ 13 (ins "mad" ["ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-v30-sm20-no-rounding: STRICTER: outside the range of the project (PTX 7.0 to 9.5), from the text; the Errata: "for PTX ISA version 3.0 and earlier, ptxas does not enforce this requirement"
example : seenAt ⟨3, 0⟩ 20 (ins "mad" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madf-v32-sm20-no-rounding: outside the range of the project (PTX 7.0 to 9.5), from the text
example : seenAt ⟨3, 2⟩ 20 (ins "mad" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel

/-! ### `mad` is `fma`

"`mad.{f32,f64}` is the same as `fma.{f32,f64}`." For each of the twenty forms, and for
operands of each kind, the decoder of the instruction set takes `mad` and `fma` with the
same modifiers and operands, and the `mad` it gives is the `fma` it gives (`toFma`), whose
program it has (`MadFloat.exec_eq_fma`). -/

open PTX.Instructions in
/-- The decoder takes `mad` and `fma` with these modifiers and operands, and the forms it
gives are the same but that the one is `mad` and the other its `fma`. -/
def sameAsFma (mods : List String) (ops : List Operand) (guard : Option Guard := none) : Bool :=
  match link decoder (moduleOf (ins "mad" mods ops guard)),
      link decoder (moduleOf (ins "fma" mods ops guard)) with
  | .ok m, .ok n =>
    let fs := m.funcs.flatMap fun f => (f.body.getD []).map (·.form)
    let gs := n.funcs.flatMap fun f => (f.body.getD []).map (·.form)
    fs.any (fun x => match x with | .madFloat _ => true | _ => false) &&
      fs.length == gs.length && (fs.zip gs).all fun (p : Form × Form) =>
        match p with
        | (.madFloat f, .fma g) => f.toFma == g
        | (x, y) => x == y
  | _, _ => false

/-- The twenty forms of the section that have a rounding modifier. -/
def roundedSingle : List (List String) :=
  ["rn", "rz", "rm", "rp"].flatMap fun r =>
    [[r, "f32"], [r, "ftz", "f32"], [r, "sat", "f32"], [r, "ftz", "sat", "f32"]]

example : (roundedSingle.all fun m => sameAsFma m [r "%f", r "%f", r "%f", r "%f"]) = true := by
  decide +kernel
example : (["rn", "rz", "rm", "rp"].all fun x => sameAsFma [x, "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = true := by decide +kernel
-- Bit-size registers, constants, components as sources and as destination, a guard.
example : [sameAsFma ["rz", "ftz", "f32"] [r "%br", .const (.f32Bits 0x3f800001), dec 2.5, sel "%vf" 3],
    sameAsFma ["rm", "f64"] [sel "%vd" 1, r "%bd", .const (.f64Bits 0x3ff0000000000001), dec 0.1],
    sameAsFma ["rp", "ftz", "sat", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1, r "%br"] (gd "%p" true),
    sameAsFma ["rn", "f32"] [sel "%vf" 2, r "%f", r "%f", r "%f"]]
    = [true, true, true, true] := by decide +kernel

/-! ### What `mad` computes

The value of `mad` on three encodings, as `MadFloat.value` has it (the value of `fma`);
`none` is a NaN, which the oracle chooses. The values are those the section gives, as
`scripts/probes/mad-float.py` reads it; what the device gave for every case of the probe is
in `Tests/Instructions/MadFloatVectors.lean`. -/

open PTX.Instructions in
/-- The encoding of a single-precision `mad` of three encodings; `none` for a NaN. -/
def single (rnd : RoundingMode) (ftz sat : Bool) (a b c : Nat) : Option Nat :=
  let f : MadFloat.Form := ⟨rnd, ftz, sat, f32, .bucket, .bucket, .bucket, .bucket⟩
  match MadFloat.value f (BitVec.ofNat _ a) (BitVec.ofNat _ b) (BitVec.ofNat _ c) with
  | .nan => none
  | v    => FloatFormat.binary32.encode? v

open PTX.Instructions in
/-- The same for double precision. -/
def double (rnd : RoundingMode) (a b c : Nat) : Option Nat :=
  let f : MadFloat.Form := ⟨rnd, false, false, f64, .bucket, .bucket, .bucket, .bucket⟩
  match MadFloat.value f (BitVec.ofNat _ a) (BitVec.ofNat _ b) (BitVec.ofNat _ c) with
  | .nan => none
  | v    => FloatFormat.binary64.encode? v

-- One rounding of the exact result: `(1 + 2^-23)^2 - (1 + 2^-22)` is `2^-46`, which a
-- product rounded first loses; an exact zero is `-0` only when rounding down; overflow by
-- mode; `.ftz` at the boundary `(1 - 2^-24) * 2^-126`; `.sat` above 1, on `-0`, on a NaN and
-- on a subnormal result with `.ftz`; zero times infinity and an infinity minus an infinity.
example : [single .rn false false 0x3f800001 0x3f800001 0xbf800002,
    single .rz false false 0x3f800001 0x3f800001 0xbf800002,
    single .rm false false 0x3f800000 0x3f800000 0xbf800000,
    single .rn false false 0x3f800000 0x3f800000 0xbf800000,
    single .rp false false 0x7f7fffff 0x40000000 0x00000000,
    single .rz false false 0x7f7fffff 0x40000000 0x00000000,
    single .rn true false 0x1fffffff 0x20000000 0x00000000,
    single .rn false false 0x1fffffff 0x20000000 0x00000000,
    single .rn false true 0x3fc00000 0x40200000 0xbe800000,
    single .rm false true 0x80000000 0x3f800000 0x80000000,
    single .rn false true 0x7fc00001 0x3f800000 0x00000000,
    single .rz true true 0x00000001 0x3f800000 0x00000000,
    single .rn false false 0x7f800000 0x00000000 0x3f800000,
    single .rp false false 0x7f800000 0x3f800000 0xff800000]
  = [some 0x28800000, some 0x28800000, some 0x80000000, some 0x00000000, some 0x7f800000,
     some 0x7f7fffff, some 0x00000000, some 0x00800000, some 0x3f800000, some 0x00000000,
     some 0x00000000, some 0x00000000, none, none] := by
  decide +kernel

example : [double .rn 0x3ff0000000000001 0x3ff0000000000001 0xbff0000000000002,
    double .rm 0x3ff0000000000000 0x3ff0000000000000 0xbff0000000000000,
    double .rz 0x7fefffffffffffff 0x4000000000000000 0x0000000000000000]
  = [some 0x3970000000000000, some 0x8000000000000000, some 0x7fefffffffffffff] := by
  decide +kernel


end PTX.Tests.Instructions.MadFloat
