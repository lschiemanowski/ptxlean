module

public import PTXLean.Instructions.Floats

/-!
# `fma` (9.7.3.6)

```
fma.rnd{.ftz}{.sat}.f32  d, a, b, c;
fma.rnd{.ftz}.f32x2      d, a, b, c;
fma.rnd.f64              d, a, b, c;

.rnd = { .rn, .rz, .rm, .rp };
```

| Form | | How it was checked |
|---|---|---|
| `fma.rnd{.ftz}{.sat}.f32`: the sixteen forms (`Form`) | defined | against an RTX 5090: each form on the same 297 triples of operands (`scripts/probes/fma.py`, 8,872 cases in all and 37 `STRICTER` ones), the results recorded in `Tests/Instructions/FmaResults.lean` (8,592 rows) and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `fma.rnd.f64`: four forms (`Form`) | defined | the same, on 297 triples of double-precision operands |
| `fma.rnd{.ftz}.f32x2`: eight forms (`Pair`; PTX 8.6, `sm_100`) | defined | the same, on the 297 single-precision triples in each element, the two elements with different triples; the RTX 5090 is `sm_120` |
| sources: registers of the type or of the bit-size type of its size, components of a vector register; for `.f32` and `.f64` constants, `0f`, `0d` and decimal, in each position | defined | the probe, for three or four forms of each type; random programs |
| a component of a vector register as destination, without a guard, and for `.f32` without `.sat` | defined | the probe: `.x` and `.y` of a `.v2` register, `.z` and `.w` of a `.v4 .f32` register; random programs (`.f32`) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for the three types |
| `fma.sat.f32` with a component of a vector register as destination, without a guard | **refused** (`unsupported`): the device does not clamp there, not even a NaN (D2) | the probe records it |
| no rounding modifier ("no default"), two, `.sat` with `.f64` or `.f32x2`, `.ftz` with `.f64`, a modifier twice but `.sat`, `.cc`, `.relu`, `.oob`, `.satfinite`, a constant for `.f32x2` | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.rnd`, `.ftz`, `.sat`, the type (a modifier after the type, the rounding modifier after `.ftz` or `.sat`, `.ftz` after `.sat`) | invalid (`STRICTER`) | `ptxas` accepts every order that was tried: by the sweep, and in the assembler cases a modifier after the type, the rounding modifier after `.ftz` or `.sat`, `.ftz` after `.sat`, and the whole order reversed (`fma.f32.sat.ftz.rm`, `fma.f32x2.ftz.rp`). The model follows the syntax of the section, as floating-point `add` does |
| `.sat` twice; `.pred` as a modifier; the name of a device function or of the kernel as a source; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 4.5.2 and 6.4.4 do not (`units/9.7.3.6.marks`). The device reads such a constant in `fma.f64` as its 32 bits extended with zeros (the probe) |
| a special register as a source | invalid | the spec says it: special registers are read by `mov` or `cvt` (chapter 10); `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here, and the model follows it |

**The value.** "Computes the product of `a` and `b` to infinite precision and then adds
`c` to this product, again in infinite precision. The resulting value is then rounded" in
the mode the instruction names, of which there is no default. That is `value`: the exact
result on the values the encodings stand for (`FVal.fma`, with the rules of IEEE 754 for
zeros, infinities and invalid operations: zero times infinity is a NaN whatever `c` is), and
one rounding step (`FloatFormat.round`): `.rn` to nearest, a tie to even; `.rz`, `.rm`,
`.rp` toward zero, minus infinity, plus infinity. `value` is a function of the three
operands and has no part in the machine: a statement about the error of an `fma` is a
statement about it. The program reads the operands, takes the value, and writes it; if the
value is a NaN, the oracle chooses which (`Instructions/Floats.lean`). With `.sat` there is
no NaN result, and nothing is asked. The probe has 558 cases in which the product rounded
first and then added gives another result than the device and the model: the rounding
error of a product recovered by `c`, a product that overflows brought back by `c`, a low
part that a rounded product loses.

`.ftz` and `.sat` are as `Instructions/Floats.lean` says, in this order: inputs flushed,
the exact result, the result flushed or rounded, then clamped to `[0, 1]`, a NaN and `-0`
to `+0`. A result is flushed where it is below the smallest normal number after rounding
without a lower bound on the exponent; the probe has the boundary,
`(1 - 2^-24) * 2^-126` and its neighbours, in every mode, and `FmaGpu.lean` 25,032
results near it.

**A NaN.** "Single-precision instructions return an unspecified NaN" and "NaN payloads are
supported for double-precision instructions" (9.7.3), which does not say which payload of
three: the model leaves the NaN to the oracle. On the RTX 5090 a single-precision NaN
result is always `0x7fffffff`, also in each element of `.f32x2` (the probe: 716 results of
`.f32` and 1,411 elements of `.f32x2`). A double-precision one at run time is the NaN of `b`
if it is one, else of `c`, else of `a`, made quiet, and `0xfff8000000000000` for an invalid
operation of numbers; where the assembler evaluates the instruction itself it can be
another operand's (`scripts/probes/fma-nan.ptx`). The fuzzer answers the oracle as the
device does at run time (`Harness/InstrFuzz.lean`, `deviceNaN`, `pairWord`), and replaces
a double-precision NaN at once, so that the second answer does not show.

**`.f32x2`** has two single-precision elements in a `.b64` register, element 0 in the low
32 bits. Each is computed as `fma.f32` is, with the rounding mode and `.ftz` of the
instruction, and the two results are written as one value (`writeFloats`). A NaN in an
element is asked of the oracle once for the instruction: its answer is the whole value, in
which that element is some NaN and the other is the encoding of its result
(`fitsValues`).

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). The probe
was also run with `-O3`, and every case agreed with the reference there too; and
`fma.py --levels` compared the bits of the two levels with each other, the destination and
the other components: all 8,909 cases (the 37 `STRICTER` ones among them) gave the same
bits, NaN results included, with operands loaded from memory and with constants (among them a fused result that a product rounded first would make
infinite, `0f7f7fffff * 0f40000000 + 0fff7fffff`).

**Versions and targets.** "`fma.f64` introduced in PTX ISA version 1.4", "`fma.f32`
introduced in PTX ISA version 2.0", "`fma.f32x2` introduced in PTX ISA version 8.6";
"`fma.f32` requires `sm_20` or higher", "`fma.f64` requires `sm_13` or higher",
"`fma.f32x2` requires `sm_100` or higher" (`features`, `pairFeature`; the feature table has
`fma.f32` from 2.0 on `sm_20`, `fma.f64` from 1.4 on `sm_13`, `fma.f32x2` from 8.6 on
`sm_100`). So over the range of the project, PTX 7.0 to 9.5, `.f32` and `.f64` are there
on every target the model runs (`sm_70` and above, `Config.hasSemantics`), and `.f32x2`
from 8.6 on `sm_100` and above. `ptxas` agrees for `.f32x2` on 18 versions and 9 targets
(`scripts/probes/gating.py`, the case `fma-f32x2`: PTX 6.3 to 9.2, and `sm_75`, `sm_80`,
`sm_90`, `sm_90a`, `sm_100`, `sm_100f`, `sm_120`, `sm_120f`, `sm_120a`; it rejects
`fma.f32x2` before 8.6, and on `sm_90a` and below, as the table does). `fma.f32` "is
unimplemented for `sm_1x` targets", which are below `sm_20` and so refused by the table;
they are below the floor of the model's semantics too, and `ptxas` takes none of them.

This file has the forms of 9.7.3.6, with one floating-point type, `.f32`, `.f64` and
`.f32x2`; the instruction set sends every `fma` here (`decode`, and `decodePair` for
`claimsPair`). The `fma` of the other sections is decoded here too, and checked for what
makes it invalid, and is refused as not defined: half precision (9.7.4.4, `.f16`, `.f16x2`,
`.bf16`, `.bf16x2`), mixed precision (9.7.5.3, `fma.rnd{.sat}.f32.abtype` and the packed
form of PTX 9.4) and the alternate formats (9.7.6.4). The sweep of 9.7.3.6 does not try
them: its forms are the syntax of this section, and where a form near them has a second
type (`fma.f16.rn.f32`, `fma.rn.f32.f16`) its operands and other modifiers are those of
this section, which do not fit it, and the decoder and `ptxas` both say invalid (104
candidates). They stay as the pilot
decoded them, for their own units. That a rounding modifier is required "for half and mixed precision,
where the text of the spec names a default", follows `ptxas`, which is narrower there.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, 140
cases on `fma`, with an example for each in `Tests/Instructions/Fma.lean`) and by the sweep
(`scripts/sweep.py`); `.ftz` and `.sat` against an RTX 5090 on 25,032 results near the
smallest normal number and near 0 and 1 (`Tests/Instructions/FmaGpu.lean`, from before
the protocol; `scripts/probes/fma-vectors.py` writes its table, and a rerun reproduces
it). The arithmetic itself is the core's, compared with the device on about 130,000
results (`Tests/Core/FloatGpu.lean`). The kernels of `Kernels/Dot` are built on
`fma.rn.f32`, whose meaning this unit does not change.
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

/-- The modifiers of an instruction that are neither a rounding mode nor a flag: its
types. -/
def typeMods (i : LInstr) : List String :=
  i.mods.filter fun m => (roundings.lookup m).isNone && !flags.contains m

/-- An `fma` is one of `Pair`: it names one type, and that is `.f32x2`. Every other `fma`
is decoded by `decode`. -/
def claimsPair (i : LInstr) : Bool := typeMods i == ["f32x2"]

/-- The place of a modifier in the syntax of the section, `fma.rnd{.ftz}{.sat}.type`: the
rounding modifier, `.ftz`, `.sat`, then the type. -/
def rank (m : String) : Nat :=
  if (roundings.lookup m).isSome then 0 else if m == "ftz" then 1 else if m == "sat" then 2
  else 3

/-- The modifiers are in the order of the syntax of the section. Asked of the forms of
9.7.3.6 only, `.f32`, `.f64` and `.f32x2`; the half-precision, mixed-precision and
alternate-format forms are left to their sections. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- The operands of the form can be read and written with its type, which is one that is
defined. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b &&
    Sem.canRead f.t f.c

/-- Which form an instruction is, if it is one that is defined. A form of one of the other
families of `fma` is checked for what makes it invalid before it is called not defined:
its rounding modes, its modifiers and the types of its operands, as the spec and `ptxas`
have them. `.f32x2` is `Pair`, decoded by `decodePair` (`claimsPair`).

The modifiers of `.f32` and `.f64` are in the order of the syntax (`inOrder`; `ptxas` takes
other orders too: `units/9.7.3.6.marks`). A component of a vector register as destination
is defined without a guard and without `.sat`. Under a guard that does not hold the device
writes the first component into the second, third or fourth (`docs/deviations.md`, D1),
and `fma.sat.f32` to a component without a guard does not clamp (D2): those forms are not
defined. -/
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
          if name == "f32x2" then
            -- The decoder sends every such `fma` to `decodePair` (`claimsPair`).
            unsupported "fma.f32x2: the form `Pair`, decoded by `decodePair`"
          else if halfTypes.contains name then
            -- Half precision (9.7.4.4).
            let brain := name == "bf16" || name == "bf16x2"
            if has "satfinite" || rnd != .rn || (brain && (has "ftz" || has "sat")) ||
                (has "sat" && has "relu") then
              invalid "fma: a modifier that does not go with this type"
            else if !([dst, a, b, c].all isRegister && Sem.canWrite t dst && Sem.canRead t a &&
                Sem.canRead t b && Sem.canRead t c) then
              invalid "fma: an operand does not fit the type"
            else unsupported "fma: the half-precision types"
          else if !types.contains t then invalid "fma: a type the instruction does not have"
          else if has "satfinite" || has "relu" || has "oob" then
            invalid "fma: a modifier that does not go with this type"
          else if t == .f64 && (has "ftz" || has "sat") then
            invalid "fma: .ftz and .sat apply only to single precision"
          else if !inOrder i.mods then
            invalid "fma: the modifiers are not in the order of the syntax: .rnd, .ftz, .sat, the type"
          else if !(isRegister dst && Sem.canWrite t dst && isValue a && isValue b && isValue c &&
              Sem.canRead t a && Sem.canRead t b && Sem.canRead t c) then
            invalid "fma: an operand does not fit the type"
          else if i.guarded && !Sem.guardSafe dst then
            unsupported "fma: a guarded write to a component of a vector register"
          else if has "sat" && !Sem.guardSafe dst then
            unsupported "fma.sat: a component of a vector register as destination"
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

/-! ## The packed type `.f32x2`

"For `.f32x2` instruction type, forms input vectors of single precision (`.f32`) values
from source operands. Single precision (`.f32`) operands are then operated in parallel to
produce `.f32x2` result in destination. For `.f32x2` instruction type, operands `d`, `a`,
`b` and `c` have `.b64` type." Element `i` of an operand is its bits `32 i` to `32 i + 31`
(`fA[0] = a[0:31]`, `fA[1] = a[32:63]`), which is `DataType.lane`, and
`d[i] = fA[i] * fB[i] + fC[i]`. Each element is the single-precision `fma` of `valueOf`,
with the rounding mode and `.ftz` of the instruction ("`fma.ftz.f32x2` flushes subnormal
inputs and results to sign-preserving zero"); the two results are written as one value
(`writeFloats`). A NaN in an element is asked of the oracle, once for the instruction
(`fitsValues`). There is no `.sat`. -/

/-- `fma.rnd{.ftz}.f32x2 dst, a, b, c`. -/
structure Pair where
  rnd : RoundingMode
  ftz : Bool
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The operands of the form are `.b64` registers or components of a `.v2 .b64` vector
register. -/
def Pair.typed (f : Pair) : Bool :=
  Sem.canWrite .f32x2 f.dst && Sem.canRead .f32x2 f.a && Sem.canRead .f32x2 f.b &&
    Sem.canRead .f32x2 f.c

/-- Which `fma.f32x2` an instruction is, if it is one that is defined: one rounding
modifier, `.ftz` or not, no other flag, the modifiers in the order of the syntax, and four
registers of 64 bits. A constant is not an operand: "operands `d`, `a`, `b` and `c` have
`.b64` type", and `ptxas` rejects one. As for the scalar types, a component of a vector
register as destination is defined without a guard only (`docs/deviations.md`, D1). -/
def parsePair (i : LInstr) : Except DecodeError Pair :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "fma: a modifier twice"
  else
    match rnds, i.operands.mapM atom? with
    | [], _ => invalid "fma: a rounding modifier is required"
    | _ :: _ :: _, _ => invalid "fma: more than one rounding modifier"
    | [rnd], some [dst, a, b, c] =>
      if has "sat" || has "relu" || has "oob" || has "satfinite" then
        invalid "fma: a modifier that does not go with .f32x2"
      else if !inOrder i.mods then
        invalid "fma: the modifiers are not in the order of the syntax: .rnd, .ftz, the type"
      else if !([dst, a, b, c].all isRegister && Sem.canWrite .f32x2 dst &&
          Sem.canRead .f32x2 a && Sem.canRead .f32x2 b && Sem.canRead .f32x2 c) then
        invalid "fma: an operand does not fit the type"
      else if i.guarded && !Sem.guardSafe dst then
        unsupported "fma: a guarded write to a component of a vector register"
      else .ok ⟨rnd, has "ftz", dst, a, b, c⟩
    | [_], _ => invalid "fma: a destination and three sources are expected, each a register"

def decodePair (i : LInstr) : Except DecodeError Pair := (parsePair i).bind (checked Pair.typed)

/-- The feature of `fma.f32x2`: "introduced in PTX ISA version 8.6", "requires `sm_100` or
higher". `ptxas` calls it so. -/
def pairFeature : Feature := ⟨"fma.f32x2"⟩

/-- What `fma.f32x2` needs to be available. -/
def pairFeatures (_ : Pair) : List Feature := [pairFeature]

/-- The format of an element. -/
theorem formatOf_f32x2 : formatOf .f32x2 = some .binary32 := rfl

/-- The values of a form for the bits of its three operands, element 0 first: in each
element the exact `a * b + c` of the elements, rounded once in the mode of the instruction,
with `ftz` the inputs and the result flushed. A NaN stands for whichever NaN the oracle
chooses. -/
def pairValues (f : Pair) (a b c : BitVec DataType.f32x2.width) : List FVal :=
  (List.range DataType.f32x2.count).map fun i =>
    valueOf .binary32 f.rnd f.ftz false (FloatFormat.binary32.decode (DataType.f32x2.lane a i))
      (FloatFormat.binary32.decode (DataType.f32x2.lane b i))
      (FloatFormat.binary32.decode (DataType.f32x2.lane c i))

def execPair (f : Pair) : Prog Eff Control :=
  (Sem.read .f32x2 f.a).bind fun a => (Sem.read .f32x2 f.b).bind fun b =>
    (Sem.read .f32x2 f.c).bind fun c =>
      (writeFloats .f32x2 f.dst (pairValues f a b c)).bind fun _ => Prog.pure Control.next

/-- A form has a value for each element. -/
theorem length_pairValues (f : Pair) (a b c : BitVec DataType.f32x2.width) :
    (pairValues f a b c).length = DataType.f32x2.count := by
  simp [pairValues]

/-- The value of element `i` is the single-precision `fma` of the three elements. -/
theorem getElem?_pairValues (f : Pair) (a b c : BitVec DataType.f32x2.width) {i : Nat}
    (hi : i < DataType.f32x2.count) :
    (pairValues f a b c)[i]? =
      some (valueOf .binary32 f.rnd f.ftz false
        (FloatFormat.binary32.decode (DataType.f32x2.lane a i))
        (FloatFormat.binary32.decode (DataType.f32x2.lane b i))
        (FloatFormat.binary32.decode (DataType.f32x2.lane c i))) := by
  simp [pairValues, hi]

/-- What the decoder accepts is well typed. -/
theorem typed_of_decodePair {i : LInstr} {f : Pair} (h : decodePair i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ### What executing `fma.f32x2` does

As for `add.f32x2` (`Instructions/AddFloat.lean`): with no NaN among the values they are
written as their encodings side by side; with one, the bits are the answer of the oracle,
in which each element is a result for its value. -/

section PairLaws

variable {d : Decls} {id : ThreadId}

/-- **What `fma.f32x2` does, for results none of which is a NaN.** If the sources read as
`x`, `y`, `z`, the destination can be written, and the values have the encodings `ns`, the
destination is set to the encodings side by side, nothing else changes, and control goes
on. -/
theorem behaves_execPair {s : Exec} (f : Pair) {x y z : BitVec DataType.f32x2.width}
    {ns : List Nat}
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hc : Interp.Reads d id .f32x2 f.c s z) (hw : Interp.Writes d id .f32x2 f.dst s)
    (hv : (pairValues f x y z).any (·.isNaN) = false)
    (hn : (pairValues f x y z).mapM FloatFormat.binary32.encode? = some ns) :
    Interp.Behaves d id (execPair f) s
      (.ok (.next, Interp.setDest id .f32x2 f.dst (packed .f32x2 ns) s)) := by
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind,
    behaves_writeFloats_bind formatOf_f32x2 (length_pairValues f x y z) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `fma.f32x2` does, with a NaN among the results.** The oracle is asked for the
bits; if in its answer every element is a result for its value, the destination is set to
the answer, the answer is used up, and control goes on. -/
theorem behaves_execPair_nan {s s' : Exec} (f : Pair) {x y z bits : BitVec DataType.f32x2.width}
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hc : Interp.Reads d id .f32x2 f.c s z) (hw : Interp.Writes d id .f32x2 f.dst s)
    (hv : (pairValues f x y z).any (·.isNaN) = true)
    (hask : Interp.ask (.bits DataType.f32x2.width) s = .ok (bits, s'))
    (hfit : fitsValues .f32x2 .binary32 (pairValues f x y z) bits = true) :
    Interp.Behaves d id (execPair f) s (.ok (.next, Interp.setDest id .f32x2 f.dst bits s')) := by
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind,
    behaves_writeFloats_nan_bind formatOf_f32x2 (length_pairValues f x y z) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-- With a NaN among the results, an answer of the oracle in which an element is not a
result for its value is no behaviour. -/
theorem not_behaves_execPair_nan {s s' : Exec} (f : Pair)
    {x y z bits : BitVec DataType.f32x2.width}
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hc : Interp.Reads d id .f32x2 f.c s z)
    (hv : (pairValues f x y z).any (·.isNaN) = true)
    (hask : Interp.ask (.bits DataType.f32x2.width) s = .ok (bits, s'))
    (hfit : fitsValues .f32x2 .binary32 (pairValues f x y z) bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (execPair f) s out := by
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  exact not_behaves_writeFloats_nan_bind formatOf_f32x2 (length_pairValues f x y z) hv hask hfit _
    out

end PairLaws

end Fma

end Instructions

end PTX
