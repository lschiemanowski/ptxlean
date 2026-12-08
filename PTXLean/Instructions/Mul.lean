module

public import PTXLean.Instructions.Floats

/-!
# `mul`, floating point (9.7.3.5)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `mul{.rnd}{.ftz}{.sat}.f32` and `mul{.rnd}.f64`, with a rounding modifier or without; sources are registers, components of a vector register or constants | `.f32x2` (PTX 8.6, `sm_100`); a component of a vector register as destination |

The product of the two values the encodings stand for, exact (`FVal.mul`), rounded once:
in the mode the instruction names, or to nearest if it names none ("the default value of
rounding modifier is `.rn`"). `.ftz` and `.sat` are as `Instructions/Floats.lean` says. If
the value is a NaN, the oracle chooses which.

**Without a rounding modifier** the instruction "may be optimized aggressively by the code
optimizer. In particular, `mul`/`add` and `mul`/`sub` sequences with no rounding
modifiers may be optimized to use fused-multiply-add instructions". The multiplication
itself gives the same bits either way. What changes is a later addition, which may use the
exact product in place of the rounded one. So a `mul` without a rounding modifier, and
without `.sat`, leaves its exact product with the destination register (`kept`,
`Sem.keep`), for an addition that the assembler chose to fuse
(`Instructions/Floats.lean`, `Instructions/AddFloat.lean`). The product stays with the
register until the register is written. `ptxas` does not fuse a `mul.sat`.

This file has the forms with one floating-point type, `.f32`, `.f64` and `.f32x2`
(`claims`). Half-precision `mul` (9.7.4.3) is an instruction of its own, in
`Instructions/MulHalf.lean`, and so is integer `mul` (9.7.1.3), in
`Instructions/MulInt.lean`. Mixed-precision `mul` (9.7.5.4) is an instruction of its own
that no file defines yet.

Follows `ptxas` where it is narrower than the text of the spec: a special register is not
a source, and the bit bucket is not a destination. Stricter than `ptxas`, which accepts
`.sat` twice, and a single-precision constant for `mul.f64`.

A component of a vector register as destination is not defined, because writes to a
component by other instructions do not always do on the device what the spec says
(`docs/deviations.md`, D1 and D2), and this one was not compared with it.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). With the
optimizer on, `ptxas` does more to a `mul` without a rounding modifier than fuse it: it
evaluates `mul.ftz` of a subnormal number and an infinity it knows as an infinity, and
multiplies two constants first if one is a power of two (`docs/deviations.md`, D9 and
D12).

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Mul.lean`); which products the assembler fuses with
its optimizer on, on an RTX 5090 (`scripts/probes/fusion.py`); the program on random
programs assembled with `ptxas -O0` (`lake exe instrfuzz`), where nothing is fused. The arithmetic itself is the core's, compared with the device on
about 130,000 results (`Tests/Core/FloatGpu.lean`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Mul

/-- `mul.rnd.t dst, a, b`, with `.ftz` and `.sat` if set. `rounded` says that the
instruction names its rounding mode; without one the mode is to nearest. -/
structure Form where
  rnd     : RoundingMode
  rounded : Bool
  ftz     : Bool
  sat     : Bool
  t       : DataType
  dst     : LAtom
  a       : LAtom
  b       : LAtom
deriving DecidableEq, Repr

def roundings : List (String × RoundingMode) :=
  [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

/-- The types of floating-point `mul` that are defined here. -/
def types : List DataType := [.f32, .f64]

/-- The types of the forms this file has. -/
def typeNames : List String := ["f32", "f64", "f32x2"]

/-- The modifiers of `mul` that are not a rounding mode or a type. -/
def flags : List String := ["ftz", "sat"]

/-- The modifiers of an instruction that name a type. -/
def typeMods (i : LInstr) : List String :=
  i.mods.filter fun m => (DataType.ofName? m).isSome

/-- The modifiers of an instruction that are no rounding mode, no flag and no type. A
floating-point `mul` has none: `.hi`, `.lo` and `.wide` belong to the integer one, and
`ptxas` rejects every other one (`.cc`, `.satfinite`, `.approx`). -/
def strayMods (i : LInstr) : List String :=
  i.mods.filter fun m =>
    (roundings.lookup m).isNone && !flags.contains m && (DataType.ofName? m).isNone

/-- A `mul` is one of this file's: it names one type, and that is `.f32`, `.f64` or
`.f32x2`, whatever its other modifiers are. So a modifier that does not belong to it is
found here and called invalid, and not left to "not defined". -/
def claims (i : LInstr) : Bool :=
  match typeMods i with
  | [name] => typeNames.contains name
  | _      => false

/-- The operands of the form can be read and written with its type, which is one that is
defined; without a named rounding mode the mode is to nearest. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (f.rounded || f.rnd == .rn) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "mul: a modifier twice"
  else if rnds.length > 1 then invalid "mul: more than one rounding modifier"
  else if !(strayMods i).isEmpty then
    invalid "mul: a modifier that does not go with a floating-point type"
  else
    match typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "mul: not a type"
      | some t =>
        if name == "f32x2" then
          -- Packed single precision: the operands are `.b64` registers, or components
          -- of a vector register of that type.
          if has "sat" then invalid "mul: .sat does not go with .f32x2"
          else if !([dst, a, b].all isRegister && Sem.canWrite t dst && Sem.canRead t a &&
              Sem.canRead t b) then
            invalid "mul: an operand does not fit the type"
          else unsupported "mul: the packed type .f32x2"
        else if !types.contains t then invalid "mul: a type the instruction does not have"
        else if t == .f64 && (has "ftz" || has "sat") then
          invalid "mul: .ftz and .sat apply only to single precision"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && isValue b &&
            Sem.canRead t a && Sem.canRead t b) then
          invalid "mul: an operand does not fit the type"
        else if !Sem.guardSafe dst then
          unsupported "mul: a component of a vector register as destination"
        else
          match rnds with
          | [rnd] => .ok ⟨rnd, true, has "ftz", has "sat", t, dst, a, b⟩
          | _     => .ok ⟨.rn, false, has "ftz", has "sat", t, dst, a, b⟩
    | _, _ => invalid "mul: one type and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of rounding a single-precision `mul` toward an infinity: "`.rm`, `.rp`:
for `mul.f64`, requires `sm_13` or higher; for `mul.f32`, requires `sm_20` or higher"
(9.7.3.5). `mul.f64` needs `sm_13` already for its type. -/
def directedFeature : Feature := ⟨"mul.f32 with .rm or .rp"⟩

/-- What the form needs to be available: its type, and for `mul.f32` with `.rm` or `.rp`
that rounding. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .f32 && (f.rnd == .rm || f.rnd == .rp) then [directedFeature] else [])

/-- The exact product of two values; with `ftz` the inputs flushed. -/
def exactOf (fmt : FloatFormat) (ftz : Bool) (a b : FVal) : FVal :=
  (if ftz then flush fmt a else a).mul (if ftz then flush fmt b else b)

/-- What `mul` gives for two values: the exact product, rounded once; with `ftz` the
inputs and the result flushed, with `sat` the result clamped. -/
def valueOf (fmt : FloatFormat) (rnd : RoundingMode) (ftz sat : Bool) (a b : FVal) : FVal :=
  let r := roundFtz fmt rnd ftz (exactOf fmt ftz a b)
  if sat then saturate r else r

/-- The value of a form for the bits of its two operands; a NaN stands for whichever NaN
the oracle chooses. -/
def value (f : Form) (a b : BitVec f.t.width) : FVal :=
  match formatOf f.t with
  | some fmt => valueOf fmt f.rnd f.ftz f.sat (fmt.decode a) (fmt.decode b)
  | none     => .nan

/-- What the destination holds besides its bits after the instruction: the exact product,
if the instruction names no rounding mode and has no `.sat`; nothing otherwise. -/
def kept (f : Form) (a b : BitVec f.t.width) : Option Exact :=
  match formatOf f.t with
  | some fmt =>
    if !f.rounded && !f.sat then
      some ⟨[exactOf fmt f.ftz (fmt.decode a) (fmt.decode b)], fusionTag f.t f.ftz⟩
    else none
  | none => none

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (writeFloat f.t f.dst (value f a b)).bind fun _ =>
      (Sem.keep f.dst (kept f a b)).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- A form with a named rounding mode leaves nothing with its destination. -/
theorem kept_of_rounded (f : Form) (a b : BitVec f.t.width) (h : f.rounded = true) :
    kept f a b = none := by
  unfold kept
  split <;> simp [h]

/-! ## What executing it does

The value is `value f x y` for the bits of the two operands. A value that is not a NaN is
written as its encoding; that it has one is a hypothesis here. For a NaN the bits are the
answer of the oracle. After the write the destination holds `kept f x y`: the exact
product, for a form without a rounding modifier. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `mul` does, for a result that is not a NaN.** If the sources read as `x` and
`y`, the destination can be written, and the value has the encoding `n`, the program has
one behaviour: the destination is set to `n` and holds `kept f x y`, nothing else
changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {n : Nat} (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hw : Interp.Writes d id f.t f.dst s)
    (hv : value f x y ≠ .nan) (hn : fmt.encode? (value f x y) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.keepIn id f.dst (kept f x y)
        (Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s))) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, behaves_writeFloat_bind hf hv hn hw,
    (hw.keeps _).behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `mul` does, for a NaN.** The oracle is asked for the bits; if its answer is a
NaN of the type, the destination is set to the answer and holds `kept f x y`, the answer
is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f x y = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.keepIn id f.dst (kept f x y)
        (Interp.setDest id f.t f.dst bits s'))) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, hv,
    behaves_writeFloat_nan_bind hf hask hnan hw, ((hw.of_ask hask).keeps _).behaves_bind]
  exact Interp.behaves_pure _ _

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hv : value f x y = .nan) (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, hv]
  exact not_behaves_writeFloat_nan_bind hf hask hnan _ out

end Laws

end Mul

end Instructions

end PTX
