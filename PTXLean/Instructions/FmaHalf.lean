module

public import PTXLean.Instructions.Fma
public import PTXLean.Instructions.Half

/-!
# `fma`, half precision (9.7.4.4)

```
fma.rnd{.ftz}{.sat}.f16     d, a, b, c;
fma.rnd{.ftz}{.sat}.f16x2   d, a, b, c;
fma.rnd{.ftz}.relu.f16      d, a, b, c;
fma.rnd{.ftz}.relu.f16x2    d, a, b, c;
fma.rnd{.relu}.bf16         d, a, b, c;
fma.rnd{.relu}.bf16x2       d, a, b, c;
fma.rnd.oob.{relu}.type     d, a, b, c;

.rnd = { .rn };
```

| Form | | How it was checked |
|---|---|---|
| `fma.rn{.ftz}{.sat}.f16`: four forms | defined | against an RTX 5090, with the module assembled by `ptxas -O0`: each form on the triples of `scripts/probes/fma-half.py` (its header gives the grid and the count), the results recorded in `Tests/Instructions/FmaHalfVectors.lean` and checked there by the kernel; random programs (`lake exe instrfuzz`) |
| `fma.rn{.ftz}{.sat}.f16x2`: four forms | defined | the same, the triples in each element, and a grid of kinds of result in element 0 against each kind in element 1 |
| `fma.rn{.ftz}.relu.f16`, `fma.rn{.ftz}.relu.f16x2`: four forms (PTX 7.0, `sm_80`) | defined | the same |
| `fma.rn{.relu}.bf16`, `fma.rn{.relu}.bf16x2`: four forms (PTX 7.0, `sm_80`) | defined | the same, on the triples in the format with 8 exponent bits |
| `fma.rn.oob{.relu}` of each of the four types: eight forms (PTX 8.1, `sm_90`) | **refused** (`unsupported`; a malformed one is `invalid`) | the result is `+0` "if either of the operands is OOB NaN (defined under Tensors)", and 5.5.3.3 defines that only as "a special NaN called OOB-NaN": the spec gives no encoding, so the model cannot say of the bits of an operand whether they are the OOB-NaN. `docs/instructions.md` has a row for what is left. The feature row is there (`oobFeature`, PTX 8.1, `sm_90`). Observations for the later unit, below (**`.oob` on the device**) |
| sources and destination: registers of the types the section gives (`.f16` and `.b16` for `.f16`; `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for one form of each type with and without its modifiers: each register type as each operand; components of `.v2` and `.v4` registers as sources; random programs |
| a component of a vector register as destination, without a guard, and for `.f16` and `.f16x2` without `.sat` | defined | the probe: `.x` and `.y` of a `.v2` register, `.w` of a `.v4` register, for each of the twelve forms without `.sat`; with `.relu` the device clamps there as in a register (every form with `.relu`: no fault as D2's) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): `docs/deviations.md`, D1 | the probe records it, for the four types |
| `fma.rn{.ftz}.sat.f16` and `.f16x2` with a component of a vector register as destination, without a guard | **refused** (`unsupported`): the device does not clamp there, not even a NaN (D2, as for `fma.sat.f32` and `add.sat.f16`) | the probe records it, for the four forms with `.sat` |
| no rounding modifier; `.rz`, `.rm`, `.rp` with `.f16` or `.f16x2`; `.rn` or `.ftz` twice; `.oob` twice; `.ftz` with `.oob`; `.ftz` or `.sat` with a `.bf16` type; `.sat` with `.relu`; `.cc`; `.satfinite`; a constant as a source; a register or a component of another type; a special register; the bit bucket | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`, the cases `fmah-`; `fmah-m-*` are the matrix of declared type against instruction type) |
| `.rz`, `.rm` or `.rp` with `.bf16` or `.bf16x2` | invalid (`STRICTER`) | `ptxas` takes them; the section has `.rnd = { .rn }` |
| an `.f16x2` register, or a component of a `.v2 .f16x2` register, as an operand of `.f16x2` | invalid (`STRICTER`) | `ptxas` takes it; the section says the operands of `.f16x2` "have `.b32` type" (as in 9.7.4.1) |
| the modifiers in another order than the syntax's (`.rnd`, `.ftz`, then `.sat` or `.relu`, the type; `.rnd`, `.oob`, `.relu`, the type); `.sat` or `.relu` twice; `.sat` with `.oob`; `.pred` as a modifier; the name of a device function or of the kernel as a source | invalid (`STRICTER`) | `ptxas` accepts them (`units/9.7.4.4.marks`); the syntax of the section does not |

"Performs a fused multiply-add with no loss of precision in the intermediate product and
addition." For `.f16x2` and `.bf16x2`, "`fA[0] = a[0:15]; fA[1] = a[16:31]`", the same for
`b` and `c`, and `d[i] = fA[i] * fB[i] + fC[i]`.

**One element** is the `fma` of `Instructions/Fma.lean` in the format of the element,
binary16 for `.f16` and `.f16x2` and the 16-bit format with 8 exponent bits for `.bf16` and
`.bf16x2`: the exact `a * b + c`, rounded once to nearest, a tie to even (`Fma.valueOf`
with `.rn`); with `.ftz` the inputs flushed, and a result flushed that is below the smallest
normal number after rounding with an unbounded exponent (`roundFtz`, the reading of the whole
floating-point group, which the unit of half-precision `mul` found on the device); with `.sat` the result clamped to `[0, 1]`, a
NaN to `+0` (`saturate`). A rounding modifier is required: "`.rnd = { .rn }`" with no
braces, and `ptxas` rejects an `fma` of a half type without one.

The section does not say whether "subnormal results" are those below the smallest normal
number before rounding or after it; the two readings part where the exact result rounds up
to the smallest normal number (review of 9.7.4.4, finding 1, not accepted). The case that
tells them apart: `fma.rn.ftz.f16` with `a = 0x0400`, `b = 0x3bff`, `c = 0`, whose exact
result `2^-14 - 2^-25` is halfway between the largest subnormal number and the smallest
normal one. Rounded straight to the format it is `0x0400`; rounded with an unbounded
exponent it is `(1 - 2^-11) * 2^-14`, below the smallest normal number, so it is flushed. The
model gives `0x0000`, and so does the device (`scripts/probes/fma-half.py`, the case
`fma.rn.ftz.f16 0x0400 * 0x3bff + 0x0000`; without `.ftz` both give `0x0400`).

**`.relu`** "clamps the result to 0 if negative. NaN result is converted to canonical NaN"
(`relu`): a negative number and `-Inf` give `+0`. For `-0` the text allows two readings:
"negative" by the sign bit, so that `-0` is clamped to `+0`, or by the value, so that `-0`,
which is not below 0, stays `-0` (review of 9.7.4.4, finding 2, not accepted). The model
takes the sign bit, because the device does: `fma.rn.relu.f16` with `a = 0x8000`,
`b = 0x3c00`, `c = 0x8000`, whose fused result is `-0`, gives `+0` (`0x0000`) on the device
and in the model, in both formats (the probe), and `+0` also for a negative number and for
`-Inf`. A NaN stays a NaN. With `.ftz` the result
is flushed first, then clamped; the order does not matter, since a flushed negative result
is `-0`, which `.relu` makes `+0` as it does the negative subnormal number.

**Which NaN.** "Half-precision instructions return an unspecified NaN" (9.7.4), and with
`.relu` "NaN result is converted to canonical NaN". The text says "canonical NaN" and gives
its bits nowhere for `.f16` or `.bf16`. Where the manual has the words: 9.7.3 ("maps input
NaNs to a canonical NaN", of `rcp.approx.ftz.f64` and `rsqrt.approx.ftz.f64`), those two
sections ("a canonical NaN with encoding `0x7fffffff00000000`", double precision only),
floating-point `min` and `max` with `.NaN` (9.7.3.11, 9.7.3.12), half-precision `min` and
`max` with `.NaN` (9.7.4.7, 9.7.4.8), `cvt` with `.relu` (9.7.10.24, "NaN results are
converted to canonical NaN"), `redux.sync` (9.7.15.13) and `tcgen05.ld` with `.NaN` (9.7.18.8.3); none
gives an encoding of a 16-bit one. So a NaN result is a NaN the oracle chooses, with
`.relu` or without, as floating-point `min` and `max` read their canonical NaN with `.NaN`
(`MinFloat.lean`, `MaxFloat.lean`, `MinMaxFloat.lean`). On the RTX 5090 the NaN is `0x7fff`
in both formats, in each element, with `.relu` and without (the probe counts them).

**`.oob` on the device**, observations for the unit that defines it, not the model:
`scripts/probes/fma-half-oob.py`, run by hand, has every one of the 2^16 values as `a`, as
`b` and as `c` with 1 in the other two, for `fma.rn.oob{.relu}.f16` and `.bf16`, and
compares each result with the form without `.oob`; `scripts/probes/fma-half.py`
(`OOB_CASES`, 104 cases, run by the gate) has a few values in each position and each
element of the packed types. The result differs from the form without `.oob` exactly where
`a` or `b` is `0x7ff7` or `0xfff7`, in both formats, in each element, and is `+0` there;
with `c` `0x7ff7` or `0xfff7` the result is the NaN `0x7fff`, although the text says
"either of the operands": an observation, which is to be a deviation when the forms are
defined. Every other NaN input gives `0x7fff`, as without `.oob`.

**A packed type** has two elements, element 0 in the low 16 bits. The instruction takes its
operands apart, computes element by element (`Half.lanes3`), and writes the results as one
value (`values`, `writeFloats`). An element does not depend on the other one.

**Not fused, and no product.** `fma` has its rounding modifier and rounds once: it is fused
with nothing, and leaves no exact product for a later addition (`Form.unrounded` in
`Set.lean` does not name it).

**Versions and targets.** "Introduced in PTX ISA version 4.2" and "Requires `sm_53` or
higher": the `.f16` and `.f16x2` forms name half-precision arithmetic (`halfFeature`, PTX
4.2, `sm_53`). "`fma.relu.{f16, f16x2}` and `fma{.relu}.{bf16, bf16x2}` introduced in PTX
ISA version 7.0" and "require `sm_80` or higher": those forms name `reluFeature` or
`bf16Feature` (PTX 7.0, `sm_80`). `ptxas` agrees on 18 versions and 9 targets
(`scripts/probes/gating.py`, the cases `fma-f16`, `fma-f16x2`, `fma-relu-f16`,
`fma-relu-f16x2`, `fma-bf16`, `fma-relu-bf16x2`): the `.relu` and `.bf16` forms are
rejected with PTX 6.3 and 6.4 and on `sm_75`. "Support for modifier `.oob` introduced in PTX
ISA version 8.1" and it "requires `sm_90` or higher": `oobFeature`, a row of the feature
table that no decoded form names yet, since the forms are refused; `gating.py` records
where `ptxas` takes it (`fma-oob-relu`: from 8.1, on `sm_90` and higher), the model's
refusal there listed in its `KNOWN`.

The forms of 9.7.4.4 name one half-precision type; the instruction set sends an `fma` here
when it names one of the four (`claims`). The other `fma` stay with `Instructions/Fma.lean`.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace FmaHalf

/-- `fma.rn.t dst, a, b, c`, with `.ftz`, `.sat` and `.relu` if set. -/
structure Form where
  ftz  : Bool
  sat  : Bool
  relu : Bool
  t    : DataType
  dst  : LAtom
  a    : LAtom
  b    : LAtom
  c    : LAtom
deriving DecidableEq, Repr

/-- An `fma` is one of this file's: it names one type, and that is a half-precision one. -/
def claims (i : LInstr) : Bool :=
  match Fma.typeMods i with
  | [name] => Half.typeNames.contains name
  | _      => false

/-- The groups of modifiers of the syntax lines, in their order: `.rnd`, then `.ftz` or
`.oob` (which do not go together), then `.sat` or `.relu`, then the type. -/
def syntaxOrder : List (List String) := [["rn"], ["ftz", "oob"], ["sat", "relu"]]

/-- The operands of the form can be read and written with its type, which is one of the
four, and the modifiers go with it. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && !(Half.brain f.t && (f.ftz || f.sat)) && !(f.sat && f.relu) &&
    Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b && Sem.canRead f.t f.c

/-- Which form an instruction is, if it is one that is defined.

The modifiers are those of the syntax lines in their order (`syntaxOrder`), each once;
`.rn` is required. `.oob` is refused: the spec gives no encoding of the OOB-NaN. A component
of a vector register as destination is defined without a guard, and for the `.f16` types
without `.sat`: under a guard that does not hold the device writes the first component into
the others (`docs/deviations.md`, D1), and `fma.sat.f16` and `fma.sat.f16x2` to a component
without a guard do not clamp (D2). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  if ["rn", "ftz", "sat", "relu", "oob"].any fun m => (i.mods.filter (· == m)).length > 1 then
    invalid "fma: a modifier twice"
  else if has "cc" then invalid "fma: .cc does not go with a floating-point type"
  else if has "satfinite" then invalid "fma: .satfinite does not go with a half-precision fma"
  else if i.mods.any Half.otherRoundings.contains then
    invalid "fma: .rn is the only rounding mode in half precision"
  else if !has "rn" then invalid "fma: a rounding modifier is required"
  else if has "sat" && has "relu" then invalid "fma: .sat and .relu do not go together"
  else if has "oob" && (has "ftz" || has "sat") then
    invalid "fma: .oob goes with .relu only"
  else if !Half.inOrder syntaxOrder i.mods then
    invalid "fma: the modifiers are not in the order of the syntax: .rnd, .ftz or .oob, .sat or .relu, the type"
  else
    match Fma.typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b, c] =>
      match DataType.ofName? name with
      | none   => invalid "fma: not a type"
      | some t =>
        if !Half.types.contains t then invalid "fma: a type the instruction does not have"
        else if Half.brain t && (has "ftz" || has "sat") then
          invalid "fma: .ftz and .sat do not go with .bf16 and .bf16x2"
        else if !Half.registersFit t dst [a, b, c] then
          invalid "fma: an operand does not fit the type"
        else if has "oob" then
          unsupported "fma.oob: the spec gives no encoding of the OOB-NaN"
        else
          match Half.componentRefusal "fma" i.guarded (has "sat") dst with
          | some why => unsupported why
          | none     => .ok ⟨has "ftz", has "sat", has "relu", t, dst, a, b, c⟩
    | _, _ => invalid "fma: one type and four operands, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `fma.relu.{f16, f16x2}` (PTX 7.0, `sm_80`). -/
def reluFeature : Feature := ⟨"fma.relu.f16"⟩

/-- The feature of `fma{.relu}.{bf16, bf16x2}` (PTX 7.0, `sm_80`). -/
def bf16Feature : Feature := ⟨"fma.bf16"⟩

/-- The feature of `fma.oob` (PTX 8.1, `sm_90`). The forms are refused (the spec gives no
encoding of the OOB-NaN), so no decoded form names it yet; the row is for the unit that
defines them. -/
def oobFeature : Feature := ⟨"fma.oob"⟩

/-- What the form needs to be available: its type, and the instruction with that type and
its modifiers. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if Half.brain f.t then [bf16Feature] else [halfFeature] ++ (if f.relu then [reluFeature] else []))

/-- `.relu`: a negative result, `-Inf` and `-0` are `+0`; a NaN stays a NaN. -/
def relu : FVal → FVal
  | .nan      => .nan
  | .inf neg  => if neg then .zero false else .inf false
  | .zero _   => .zero false
  | .finite q => if q < 0 then .zero false else .finite q

/-- The value of one element: the `fma` of `Fma.lean` rounded to nearest, with `.ftz` and
`.sat` as there, and then `.relu`. -/
def valueOf (fmt : FloatFormat) (ftz sat relu? : Bool) (a b c : FVal) : FVal :=
  let r := Fma.valueOf fmt .rn ftz sat a b c
  if relu? then relu r else r

/-- The values of a form for the bits of its three operands, one for each element, element
0 first. A NaN stands for whichever NaN the oracle chooses. -/
def values (f : Form) (a b c : BitVec f.t.width) : List FVal :=
  match formatOf f.t with
  | some fmt => Half.lanes3 f.t fmt (fun _ => valueOf fmt f.ftz f.sat f.relu) a b c
  | none => []

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (Sem.read f.t f.c).bind fun c =>
      (writeFloats f.t f.dst (values f a b c)).bind fun _ => Prog.pure Control.next

/-- A form has a value for each element of its type. -/
theorem length_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b c : BitVec f.t.width) : (values f a b c).length = f.t.count := by
  simp only [values, hf]; exact Half.length_lanes3 _ _ _ _ _ _

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- `.relu` gives no negative number, no `-Inf` and no `-0`. -/
theorem relu_isNeg (v : FVal) : (relu v).isNeg = false := by
  cases v with
  | nan => rfl
  | inf neg => cases neg <;> rfl
  | zero _ => rfl
  | finite q =>
    simp only [relu]
    split
    · rfl
    · simp only [FVal.isNeg]; rename_i h; exact decide_eq_false h

/-! ## What executing it does

The values are `values f x y z` for the bits of the three operands. If none of them is a NaN
they are written as their encodings side by side (`packed`); that they have encodings is a
hypothesis here. If one is a NaN the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `fma` does, for results none of which is a NaN.** If the sources read as `x`,
`y` and `z`, the destination can be written, and the values have the encodings `ns`, the
program has one behaviour: the destination is set to the encodings side by side, nothing
else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x y z : BitVec f.t.width}
    {ns : List Nat} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (values f x y z).any (·.isNaN) = false)
    (hn : (values f x y z).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  rw [behaves_writeFloats_bind hf (length_values f hf x y z) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `fma` does, with a NaN among the results.** The oracle is asked for the bits; if
in its answer every element is a result for its value, the program has one behaviour: the
destination is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y z bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z)
    (hw : Interp.Writes d id f.t f.dst s) (hv : (values f x y z).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x y z) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  rw [behaves_writeFloats_nan_bind hf (length_values f hf x y z) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-- With a NaN among the results, an answer of the oracle in which an element is not a
result for its value is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y z bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z)
    (hv : (values f x y z).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x y z) bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  exact not_behaves_writeFloats_nan_bind hf (length_values f hf x y z) hv hask hfit _ out

end Laws

end FmaHalf

end Instructions

end PTX
