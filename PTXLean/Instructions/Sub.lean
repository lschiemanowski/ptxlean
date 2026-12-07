module

public import PTXLean.Instructions.Common

/-!
# `sub`, integer (9.7.1.2)

```
sub.type1        d, a, b;      .type1 = { .u16, .u32, .u64, .s16, .s64 }
sub{.sat}.type2  d, a, b;      .type2 = { .s32, .u8x4, .s8x4 }
```

"Performs subtraction and writes the resulting value into a destination register":
`d = a - b`, and for `.u8x4` and `.s8x4` the four quarter words of `a` and `b` are
subtracted "in parallel", `d[i] = iA[i] - iB[i]`. `.sat` "limits result to MININT..MAXINT
(no overflow) for the size and signedness of the operation. Applies only to `.s32`,
`.u8x4`, `.s8x4` types."

| Form | | Checked |
|---|---|---|
| `sub.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64` | defined: the difference, cut to the type | the device: random programs, and the edges of each type in the probe |
| `sub.sat.s32` | defined: the difference of the two signed numbers, limited to the signed range | the device: random programs; the probe at the ends of the range, with registers, with a constant as either source, and with two constants (11 by 11 of them) |
| `sub.u8x4`, `sub.s8x4` | defined: each quarter word the difference of the two, cut to 8 bits, with no borrow from one into the next | the device, with the target `sm_120f`: the probe |
| `sub.sat.u8x4`, `sub.sat.s8x4` | defined: each quarter word the difference, limited to 0..255, or to -128..127 for the signed type | the device, with the target `sm_120f`: the probe |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov` and `add`: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `sub`: where the guard is false, the second component of a `.v2` register gets the value of the first. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component, for all eight types |
| `sub.sat` with a component of a vector register as destination | **refused** (`unsupported`): the device does not limit the difference (`docs/deviations.md`, D2). Seen for the first and the second component of a `.v2` register, with `.s32`, `.u8x4` and `.s8x4`; the other components of a `.v4` register were not written, and are refused with them | the probe records what the device does |

The probe is `scripts/probes/sub.py`, run on an RTX 5090 with the module assembled by
`ptxas -O0`. It compares the device with the section as read in Python, not with the
model. What the device gives for the cases whose form the model defines (207 pairs of
operands; not the cases under a guard that is false, and not the refused destinations) is
written by `scripts/probes/sub-vectors.py` into `Tests/Instructions/SubVectors.lean`,
where `value` is checked against every row; `Tests/Instructions/Sub.lean` has examples
chosen by hand. Random programs are those of `lake exe instrfuzz`, which has the six
scalar types and `sub.sat.s32`; the packed types need a target the fuzzer's module does
not have.

**The packed types.** "For instruction types `.u8x4`, `.s8x4` operands d, a and b have type
`.b32`." They are from PTX 9.2 and "supported on following family-specific architectures:
`sm_107f` or higher in the same family, `sm_120f` or higher in the same family"; a form
with one names the feature `sub.u8x4` or `sub.s8x4` for the feature table
(`Instructions/Features.lean`). The rest of the instruction is as old as PTX and "supported
on all target architectures". What `ptxas` says of the feature under the versions and
targets it knows is in the probe; `sm_107f` it does not know, so that clause is from the
spec only.

**`sub.sat.s32` of two constants is defined.** The same form of `add` is not, because the
device does not give the limited sum where the first constant is `-2^31`
(`docs/deviations.md`, D14). For `sub` the device gave the limited difference for every
pair of the 11 constants tried, `-2^31` and `2^31 - 1` among them, in either place.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination, and an operand of a packed type is a register and not a
constant. A special register is not a source either, which the spec says itself: special
registers are "accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `sub.u16x2` and `sub.s16x2`,
which the syntax of the section does not have (`add` has them; `ptxas` takes them under
the ten pairs of version and target that `scripts/probes/sub.py` asks, from PTX 6.3 with
`sm_75` to PTX 9.2 with `sm_121a`); `.sat` twice; and `.pred` as a modifier, which `ptxas`
accepts. Each is a probe of `scripts/probes/instructions.sh` marked `STRICTER`, and the
last two are marks of the sweep (`units/9.7.1.2.marks`), which does not try the first.
What `ptxas` makes of these forms was not looked at.

**The other instructions with this opcode.** `sub.cc` (9.7.2.3) is decoded by
`Instructions/Subc.lean`. A `sub` with a floating-point type among its modifiers is the
floating-point, half-precision, mixed-precision or alternate-format `sub` (9.7.3.4,
9.7.4.2, 9.7.5.2, 9.7.6.2): this file does not claim it (`claims`), and until those are
defined the instruction set says of it what it says of an opcode no file defines, "not
defined yet". It says so also of a form that is not PTX, such as `sub.f32.s32`, which is
the other mark of the sweep: which of those forms are PTX is for the units of those
sections to say.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Sub

/-- `sub.t dst, a, b`, with `.sat` if `sat` -/
structure Form where
  t   : DataType
  sat : Bool
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The scalar types of `sub`: `.type1`, and `.s32` of `.type2`. -/
def types : List DataType := [.u16, .u32, .u64, .s16, .s32, .s64]

/-- The packed types of `sub`. -/
def packed : List DataType := [.u8x4, .s8x4]

/-- The types `.sat` applies to: `.type2`. -/
def satTypes : List DataType := [.s32, .u8x4, .s8x4]

/-- The types of the other instructions with the opcode `sub`: floating-point (9.7.3.4),
half-precision (9.7.4.2), mixed-precision (9.7.5.2) and alternate floating-point formats
(9.7.6.2). -/
def floats : List String :=
  ["f32", "f32x2", "f64", "f16", "f16x2", "bf16", "bf16x2", "e5m2x4", "e4m3x4", "e3m2x4",
   "e2m3x4", "e2m1x4", "e2m1p4x4", "ue8m0x4"]

/-- The instruction is integer `sub`: a `sub` without `.cc`, which is `sub.cc` (9.7.2.3),
and with no floating-point type among its modifiers. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "sub" && !i.mods.contains "cc" && !i.mods.any (floats.contains ·)

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let sats := (i.mods.filter (· == "sat")).length
  if sats > 1 then invalid "sub: .sat twice"
  else
    match i.mods.filter (· != "sat"), i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "sub: not a type"
      | some t =>
        if !(types.contains t || packed.contains t) then
          invalid "sub: a type the instruction does not have"
        else if sats == 1 && !satTypes.contains t then
          invalid "sub: .sat does not apply to this type"
        else if packed.contains t && !(isRegister a && isRegister b) then
          -- "Operands d, a and b have type `.b32`": registers, as `ptxas` has it.
          invalid "sub: an operand of a packed type is a .b32 register"
        else if !(isRegister dst && isValue a && isValue b &&
            Sem.canWrite t dst && Sem.canRead t a && Sem.canRead t b) then
          invalid "sub: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "sub: a guarded write to a component of a vector register"
        else if sats == 1 && !Sem.guardSafe dst then
          unsupported "sub.sat: a component of a vector register as destination"
        else .ok ⟨t, sats == 1, dst, a, b⟩
    | _, _ =>
      invalid "sub: one type and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `sub.u8x4` or `sub.s8x4`, with `.sat` or without: "introduced in PTX ISA
version 9.2", and "supported on following family-specific architectures: `sm_107f` or
higher in the same family, `sm_120f` or higher in the same family". -/
def packedFeature (t : DataType) : Feature := ⟨"sub." ++ (t.name?.getD "")⟩

/-- What the form needs to be available: its type, and for a packed type that form. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ (if packed.contains f.t then [packedFeature f.t] else [])

/-- The difference of two signed numbers of `w` bits, limited to the range of the type
(`.sat`). -/
def satSub {w : Nat} (x y : BitVec w) : BitVec w :=
  let lo : Int := -(2 ^ (w - 1))
  let hi : Int := 2 ^ (w - 1) - 1
  BitVec.ofInt w (max lo (min hi (x.toInt - y.toInt)))

/-- The difference of two unsigned numbers of `w` bits, limited to the range of the type
(`.sat`): zero where the second is the larger. The difference is never above the range. -/
def satSubU {w : Nat} (x y : BitVec w) : BitVec w :=
  if y.toNat ≤ x.toNat then x - y else 0

/-- The difference of two numbers of `w` bits: cut to `w` bits, or with `.sat` limited to
the range of the type, signed or unsigned. -/
def diff (signed sat : Bool) {w : Nat} (x y : BitVec w) : BitVec w :=
  if sat then (if signed then satSub x y else satSubU x y) else x - y

/-- The result of the form for two operands: the difference, and for a packed type the
difference of each pair of elements, with no borrow from one element into the next. -/
def value (f : Form) (x y : BitVec f.t.width) : BitVec f.t.width :=
  if f.t.isScalar then diff f.t.elem.isSignedInt f.sat x y
  else f.t.pack fun k => diff f.t.elem.isSignedInt f.sat (f.t.lane x k) (f.t.lane y k)

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  Sem.write f.t f.dst (value f x y)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `sub` does.** If the sources read as `x` and `y` and the destination can be
written, the program has one behaviour: the destination is set to `value f x y`, nothing
else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f x y) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.write f.t f.dst (value f x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Sub

end Instructions

end PTX
