module

public import PTXLean.Instructions.Floats

/-!
# `fma` (9.7.3.6)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `fma.rnd{.ftz}{.sat}.f32` and `fma.rnd.f64` with the four rounding modes; sources are registers, components of a vector register or constants | `.f32x2` (PTX 8.6, `sm_100`); the half-precision, mixed-precision and alternate-format `fma` (9.7.4.4, 9.7.5.3, 9.7.6.4), which are instructions of their own and are checked for validity all the same; a component of a vector register as destination |

"Computes the product of `a` and `b` to infinite precision and then adds `c` to this
product, again in infinite precision. The resulting value is then rounded" in the mode the
instruction names. That is `value`: the exact result on the values the encodings stand for
(`FVal.fma`, with the rules of IEEE 754 for zeros, infinities and invalid operations), and
one rounding step (`FloatFormat.round`). There is no default rounding mode.

`value` is a function of the three operands and has no part in the machine: a statement
about the error of an `fma` is a statement about it. The program reads the operands,
takes the value, and writes it; if the value is a NaN, the oracle chooses which
(`Instructions/Floats.lean`). With `.sat` there is no NaN result, and nothing is asked.

`.ftz` and `.sat` are as `Instructions/Floats.lean` says, in this order: inputs flushed,
the exact result, the result flushed or rounded, then clamped.

Follows `ptxas` where it is narrower than the text of the spec: a special register is not
a source, and the bit bucket is not a destination; a rounding modifier is required also
for half and mixed precision, where the text of the spec names a default. Stricter than
`ptxas`, which accepts `.sat` twice, and a rounding mode other than `.rn` with `.bf16`.

A component of a vector register as destination is not defined, because writes to a
component by other instructions do not always do on the device what the spec says
(`docs/deviations.md`, D1 and D2), and this one was not compared with it.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Fma.lean`); `.ftz`, `.sat` and the NaN results
against an RTX 5090 (`scripts/probes/fma.ptx`, `fma-nan.ptx`, and 25,032 results with
`.ftz` and `.sat` in `Tests/Instructions/FmaGpu.lean`); the program on random programs
(`lake exe instrfuzz`), where the oracle is answered as the device answers. The
arithmetic itself is the core's, compared with the device on about 130,000 results
(`Tests/Core/FloatGpu.lean`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Fma

/-- `fma.rnd.t dst, a, b, c`, with `.ftz` and `.sat` if set. -/
structure Form where
  rnd : RoundingMode
  ftz : Bool
  sat : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

def roundings : List (String × RoundingMode) :=
  [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

/-- The types of `fma` that are defined here. -/
def types : List DataType := [.f32, .f64]

/-- The types of half-precision `fma` (9.7.4.4). -/
def halfTypes : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- The modifiers of `fma` that are not a rounding mode or a type. -/
def flags : List String := ["ftz", "sat", "relu", "oob", "satfinite"]

/-- The operands of the form can be read and written with its type, which is one that is
defined. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b &&
    Sem.canRead f.t f.c

/-- Which form an instruction is, if it is one that is defined. A form of one of the other
families of `fma` is checked for what makes it invalid before it is called not defined:
its rounding modes, its modifiers and the types of its operands, as the spec and `ptxas`
have them. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  let rest := i.mods.filter fun m => (roundings.lookup m).isNone && !flags.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "fma: a modifier twice"
  else
    match rest, rnds, i.operands.mapM atom? with
    | [x, y, z], _, some [dst, a, b, c] =>
      -- Alternate formats (9.7.6.4): four numbers in each operand, `c` and `d` of the
      -- first type, `a` of the second and `b` of the third. `.rn` is the only rounding
      -- mode and may be left out.
      match DataType.ofName? x, DataType.ofName? y, DataType.ofName? z with
      | some tx, some ty, some tz =>
        if !(altResults.contains x && altTypes.contains y && altTypes.contains z) then
          invalid "fma: three types that do not go together"
        else if has "ftz" || has "sat" || has "relu" || has "oob" ||
            !(rnds == [] || rnds == [.rn]) then
          invalid "fma: a modifier that does not go with the alternate formats"
        else if !([dst, a, b, c].all isRegister && Sem.canWrite tx dst && Sem.canRead ty a &&
            Sem.canRead tz b && Sem.canRead tx c) then
          invalid "fma: an operand does not fit the types"
        else unsupported "fma: the alternate formats"
      | _, _, _ => invalid "fma: three types that do not go together"
    | _, [], _ => invalid "fma: a rounding modifier is required"
    | _, _ :: _ :: _, _ => invalid "fma: more than one rounding modifier"
    | _, [rnd], some [dst, a, b, c] =>
      match rest with
      | [name] =>
        match DataType.ofName? name with
        | none   => invalid "fma: not a type"
        | some t =>
          if halfTypes.contains name || name == "f32x2" then
            -- Half precision (9.7.4.4) and packed single precision (9.7.3.6).
            let half := name != "f32x2"
            let brain := name == "bf16" || name == "bf16x2"
            if has "satfinite" || (!half && (has "sat" || has "relu" || has "oob")) ||
                (half && rnd != .rn) || (brain && (has "ftz" || has "sat")) ||
                (has "sat" && has "relu") then
              invalid "fma: a modifier that does not go with this type"
            else if !([dst, a, b, c].all isRegister && Sem.canWrite t dst && Sem.canRead t a &&
                Sem.canRead t b && Sem.canRead t c) then
              invalid "fma: an operand does not fit the type"
            else unsupported "fma: the packed and half-precision types"
          else if !types.contains t then invalid "fma: a type the instruction does not have"
          else if has "satfinite" || has "relu" || has "oob" then
            invalid "fma: a modifier that does not go with this type"
          else if t == .f64 && (has "ftz" || has "sat") then
            invalid "fma: .ftz and .sat apply only to single precision"
          else if !(isRegister dst && Sem.canWrite t dst && isValue a && isValue b && isValue c &&
              Sem.canRead t a && Sem.canRead t b && Sem.canRead t c) then
            invalid "fma: an operand does not fit the type"
          else if !Sem.guardSafe dst then
            unsupported "fma: a component of a vector register as destination"
          else .ok ⟨rnd, has "ftz", has "sat", t, dst, a, b, c⟩
      | [wide, narrow] =>
        -- Mixed precision (9.7.5.3): the product of two half-precision values and a
        -- single-precision addend.
        match DataType.ofName? narrow with
        | some n =>
          if !(wide == "f32" && (narrow == "f16" || narrow == "bf16")) then
            invalid "fma: two types that do not go together"
          else if has "ftz" || has "relu" || has "oob" || has "satfinite" then
            invalid "fma: a modifier that does not go with mixed precision"
          else if !(isRegister dst && Sem.canWrite .f32 dst && isRegister a && isRegister b &&
              Sem.canRead n a && Sem.canRead n b && isValue c && Sem.canRead .f32 c) then
            invalid "fma: an operand does not fit the types"
          else unsupported "fma: mixed precision"
        | none => invalid "fma: two types that do not go together"
      | [d, x, y, z] =>
        -- Mixed precision on packed types, with the types the syntax of the spec gives
        -- the operands: two 16-bit numbers in `a`, two singles in `b`, `c` and `d`.
        match DataType.ofName? d, DataType.ofName? x, DataType.ofName? y, DataType.ofName? z with
        | some td, some tx, some ty, some tz =>
          if !(d == "f32x2" && (x == "f16x2" || x == "bf16x2") && y == "f32x2" &&
              z == "f32x2" && !flags.any has) then
            invalid "fma: four types that do not go together"
          else if !([dst, a, b, c].all isRegister && Sem.canWrite td dst && Sem.canRead tx a &&
              Sem.canRead ty b && Sem.canRead tz c) then
            invalid "fma: an operand does not fit the types"
          else unsupported "fma: mixed precision"
        | _, _, _, _ => invalid "fma: four types that do not go together"
      | _ => invalid "fma: one type is expected"
    | _, [_], _ => invalid "fma: a destination and three sources are expected, each a register \
                  or a value"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type, and the instruction with that type.
`fma.f32` "requires `sm_20` or higher" and was introduced in PTX 2.0; `fma.f64` requires
`sm_13` and was introduced in PTX 1.4 (9.7.3.6). The type alone does not say that: a
module for `sm_10` can declare `.f32` registers. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ [⟨if f.t == .f64 then "fma.f64" else "fma.f32"⟩]

/-- What `fma` gives for three values: the exact `a * b + c`, rounded once; with `ftz` the
inputs and the result flushed, with `sat` the result clamped. -/
def valueOf (fmt : FloatFormat) (rnd : RoundingMode) (ftz sat : Bool) (a b c : FVal) : FVal :=
  let input (v : FVal) : FVal := if ftz then flush fmt v else v
  let r := roundFtz fmt rnd ftz ((input a).fma (input b) (input c) rnd.negZero)
  if sat then saturate r else r

/-- The value of a form for the bits of its three operands; a NaN stands for whichever NaN
the oracle chooses. -/
def value (f : Form) (a b c : BitVec f.t.width) : FVal :=
  match formatOf f.t with
  | some fmt => valueOf fmt f.rnd f.ftz f.sat (fmt.decode a) (fmt.decode b) (fmt.decode c)
  | none     => .nan

def exec (f : Form) : Prog Eff Control := do
  let a ← Sem.read f.t f.a
  let b ← Sem.read f.t f.b
  let c ← Sem.read f.t f.c
  writeFloat f.t f.dst (value f a b c)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

The value is `value f x y z` for the bits of the three operands. A value that is not a NaN
is written as its encoding. That it has one, for every operand, is proved in
`PTXLean/Reals/Fma.lean` (`valueOf_nan_or_representable`, with Mathlib); here it is a
hypothesis. For a NaN the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `fma` does, for a result that is not a NaN.** If the sources read as `x`, `y`,
`z`, the destination can be written, and the value has the encoding `n`, the program has
one behaviour: the destination is set to `n`, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x y z : BitVec f.t.width}
    {n : Nat} (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hc : Interp.Reads d id f.t f.c s z)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f x y z ≠ .nan)
    (hn : fmt.encode? (value f x y z) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (Sem.read f.t f.c).bind fun c =>
      (writeFloat f.t f.dst (value f a b c)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, behaves_writeFloat_bind hf hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `fma` does, for a NaN.** The oracle is asked for the bits; if its answer is a
NaN of the type, the program has one behaviour: the destination is set to the answer, the
answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y z bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hw : Interp.Writes d id f.t f.dst s)
    (hv : value f x y z = .nan) (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (Sem.read f.t f.c).bind fun c =>
      (writeFloat f.t f.dst (value f a b c)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hv,
    behaves_writeFloat_nan_bind hf hask hnan hw]
  exact Interp.behaves_pure _ _

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y z bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hv : value f x y z = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  show ¬ Interp.Behaves d id ((Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (Sem.read f.t f.c).bind fun c =>
      (writeFloat f.t f.dst (value f a b c)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hv]
  exact not_behaves_writeFloat_nan_bind hf hask hnan _ out

end Laws

end Fma

end Instructions

end PTX
