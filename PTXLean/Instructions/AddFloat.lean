module

public import PTXLean.Instructions.Floats

/-!
# `add`, floating point (9.7.3.3)

```
add{.rnd}{.ftz}{.sat}.f32  d, a, b;
add{.rnd}{.ftz}.f32x2      d, a, b;
add{.rnd}.f64              d, a, b;
```

| Form | | How it was checked |
|---|---|---|
| `add{.rnd}{.ftz}{.sat}.f32`: the twenty forms, with each rounding modifier or none (`Form`) | defined | against an RTX 5090: each form on the same 243 pairs of operands (`scripts/probes/add-float.py`, 8,949 cases in all), the results recorded in `Tests/Instructions/AddFloatVectors.lean` (8,686 rows) and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `add{.rnd}.f64`: five forms (`Form`) | defined | the same, on 243 pairs of double-precision operands |
| `add{.rnd}{.ftz}.f32x2`: ten forms (`Pair`; PTX 8.6, `sm_100`) | defined | the same, on the 243 single-precision pairs in each element, the two elements with different pairs; the RTX 5090 is `sm_120` |
| sources: registers of the type or of the bit-size type of its size, components of a vector register; for `.f32` and `.f64` constants, `0f`, `0d` and decimal | defined | the probe, for three or four forms of each type; random programs |
| a component of a vector register as destination, without a guard, and for `.f32` without `.sat` | defined | the probe: `.x` and `.y` of a `.v2` register, `.z` and `.w` of a `.v4 .f32` register; random programs (`.f32`) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for the three types |
| `add.sat.f32` with a component of a vector register as destination, without a guard | **refused** (`unsupported`): the device does not clamp there, not even a NaN (D2) | the probe records it |
| `.sat` with `.f64` or `.f32x2`, `.ftz` with `.f64`, a constant for `.f32x2`, a modifier twice but `.sat`, two rounding modifiers, `.cc`, `.satfinite` | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.rnd`, `.ftz`, `.sat`, the type (a modifier after the type, the rounding modifier after `.ftz` or `.sat`, `.ftz` after `.sat`) | invalid (`STRICTER`) | `ptxas` accepts every order that was tried: the neighbours exchanged, one modifier left out or put in, by the sweep, and in the assembler cases a modifier after the type, the rounding modifier after `.ftz` or `.sat`, `.ftz` after `.sat`, and the whole order reversed (`add.f32.sat.ftz.rn`, `add.f32x2.ftz.rz`). The model follows the syntax of the section (review round 1, finding 1) |
| `.sat` twice; `.pred` as a modifier; the name of a device function or of the kernel as a source; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 4.5.2 and 6.4.4 do not (`units/9.7.3.3.marks`). The device reads such a constant in `add.f64` as its 32 bits extended with zeros (the probe) |
| a special register as a source | invalid | the spec says it: special registers are read by `mov` or `cvt` (chapter 10); `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here, and the model follows it |

**The value** is the sum of the two values the encodings stand for, exact, with the rules of
IEEE 754 for zeros, infinities and invalid operations (`FVal.add`), rounded once in the mode
the instruction names (`FloatFormat.round`): `.rn` to nearest, a tie to even; `.rz`, `.rm`,
`.rp` toward zero, minus infinity, plus infinity. That is `value`, a function of the two
operands with no part in the machine: a statement about the error of an `add` is a
statement about it. The program reads the operands, takes the value, and writes it; if the
value is a NaN, the oracle chooses which (`Instructions/Floats.lean`). With `.sat` there is
no NaN result, and nothing is asked.

`.ftz` and `.sat` are as `Instructions/Floats.lean` says, in this order: inputs flushed,
the exact sum, the result flushed or rounded, then clamped to `[0, 1]`, a NaN and `-0` to
`+0`.

**A NaN.** "Single-precision instructions return an unspecified NaN" and "NaN payloads are
supported for double-precision instructions" (9.7.3), which does not say which payload of
two: the model leaves the NaN to the oracle. On the RTX 5090 a single-precision NaN result
is always `0x7fffffff`, also in each element of `.f32x2`. A double-precision one is, where
an operand is a NaN, that NaN made quiet, the second operand's where both are; and for an
invalid sum of operands that are not NaNs, infinity and minus infinity, `0xfff8000000000000`
(the probe prints them).

**`.f32x2`** has two single-precision elements in a `.b64` register, element 0 in the low
32 bits. Each is added as `add.f32` is, with the rounding mode and `.ftz` of the
instruction, and the two results are written as one value (`writeFloats`). A NaN in an
element is asked of the oracle once for the instruction: its answer is the whole value, in
which that element is some NaN and the other is the encoding of its sum (`fitsValues`).

**Without a rounding modifier** the instruction "defaults to round-to-nearest-even and may
be optimized aggressively by the code optimizer. In particular, `mul`/`add` sequences with
no rounding modifiers may be optimized to use fused-multiply-add instructions". The model
of that is in `Instructions/Floats.lean`: the assembler has a choice at each such `add`,
and where it chose to fuse and the operand holds the exact product
a `mul` without a rounding modifier left there, the `add` rounds that product plus the
other operand, as a multiply-add does (`fused`, `fusedSum`). Otherwise it is the addition
rounded to nearest (`fused_zero`). So the result is one of at most three values
(`fusedSum_cases`). The launch says which choices the assembler may make at the
instruction (`Launch.choices`). With one listed it is the choice every time, and the
laws are `behaves_exec_fused` and `behaves_exec_fused_nan`. With several the oracle says
which each time the instruction runs (`behaves_exec_asked`, `behaves_exec_asked_nan`):
an optimizing assembler fuses one instruction in some of its executions and not in
others, where it unrolls a loop. So a statement about a program with such an `add` holds
for a launch with a given choice, or for every sequence of choices. `add.f32x2` has the same
model, one choice for both elements (`pairFused`); the product it would fuse is that of a
`mul.f32x2`, which this version does not define, so no operand holds one.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1), and then
nothing is fused: the assembler's choice is 0 everywhere. The probe, its recorded results
and the random programs of the gate are assembled with `ptxas -O0`. The probe was also run
with `-O3`: every case gave the same, with its operands loaded from memory and with
constants. With the optimizer on, `ptxas` fuses, and it does two more things to an `add`:
it replaces a saturating sum without a rounding modifier by a constant from the range of
its operands, also for a NaN, and it rounds a sum of two operands it knows the wrong way at
a tie, with a rounding modifier too (`docs/deviations.md`, D11 and D13). Neither is among
the probe's cases: it has no `mul` before an `add.sat`, and its two ties of two constants,
`1 + 2^-24` in single precision (`0f3f800000` and `0f33800000`, in four forms) and
`1 + 2^-53` in double precision (`0d3ff0000000000000` and `0d3ca0000000000000`, in
`add.rn.f64`, `add.rm.f64` and `add.f64`), give what the spec says with `-O3` as well.

**Versions and targets.** "Introduced in PTX ISA version 1.0", "`add.f64` requires `sm_13`
or higher", the type's feature; "`.rm`, `.rp` ... for `add.f32`, requires `sm_20` or higher"
(`directedFeature`); "`add.f32x2` introduced in PTX ISA version 8.6" and "requires `sm_100`
or higher" (`pairFeature`, PTX 8.6 and `sm_100`; `ptxas` agrees on 18 versions and 9
targets, `scripts/probes/gating.py`: PTX 6.3 to 9.2, and `sm_75`, `sm_80`, `sm_90`, `sm_90a`,
`sm_100`, `sm_100f`, `sm_120`, `sm_120f`, `sm_120a`; it rejects `add.f32x2` before 8.6, and
on `sm_90a` and below, as the table does). Single precision on `sm_1x` "flushes subnormal inputs
and results to sign-preserving zero": that is a target below the floor of the model's
semantics (`sm_70`, `Config.hasSemantics`), so the check may accept such a module and no
launch runs it. PTX 7.0 to 9.5 is the range of the project; of the versions before it the
grid has 6.3 and 6.4, and older ones are in the table as the spec gives them, not compared
with `ptxas`, which takes none of them with the targets it has.

This file has the forms with one floating-point type, `.f32`, `.f64` and `.f32x2`; the
instruction set sends an `add` there (`claims`, `claimsPair`). Half-precision `add`
(9.7.4.1) and mixed-precision `add` (9.7.5.1, `Instructions/AddMixed.lean`) are
instructions of their own.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/AddFloat.lean`; the probes `add-f32`,
`add-rounded`, `add-f32-modifiers` and the `add-f32x2` ones have theirs in
`Tests/Instructions/Add.lean`) and by the sweep (`scripts/sweep.py`); `.ftz` and `.sat`
against an RTX 5090 on 5,000 pairs near the smallest normal number and near 0 and 1
(`Tests/Instructions/AddGpu.lean`, from before the protocol). The arithmetic itself is the
core's, compared with the device on about 130,000 results (`Tests/Core/FloatGpu.lean`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AddFloat

/-- `add.rnd.t dst, a, b`, with `.ftz` and `.sat` if set. `rounded` says that the
instruction names its rounding mode; without one the mode is to nearest, and the
assembler may fuse the addition with a multiplication. -/
structure Form where
  rnd : RoundingMode
  rounded : Bool
  ftz : Bool
  sat : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

def roundings : List (String × RoundingMode) :=
  [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

/-- The scalar types of floating-point `add`. -/
def types : List DataType := [.f32, .f64]

/-- The types of the forms this file has: the two scalar ones, which `Form` has, and the
packed one, which `Pair` has. -/
def typeNames : List String := ["f32", "f64", "f32x2"]

/-- The modifiers of `add` that are not a rounding mode or a type. `.satfinite` goes with
the alternate formats only (9.7.6.1). -/
def flags : List String := ["ftz", "sat", "cc", "satfinite"]

/-- The modifiers of an instruction that are neither a rounding mode nor a flag: its
types. -/
def typeMods (i : LInstr) : List String :=
  i.mods.filter fun m => (roundings.lookup m).isNone && !flags.contains m

/-- An `add` is one of `Form`: it names one type, and that is `.f32` or `.f64`. -/
def claims (i : LInstr) : Bool :=
  match typeMods i with
  | [name] => name == "f32" || name == "f64"
  | _      => false

/-- An `add` is one of `Pair`: it names one type, and that is `.f32x2`. -/
def claimsPair (i : LInstr) : Bool := typeMods i == ["f32x2"]

/-- The operands of the form can be read and written with its type, which is one that is
defined. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (f.rounded || f.rnd == .rn) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- The place of a modifier in the syntax of the section, `add{.rnd}{.ftz}{.sat}.type`: the
rounding modifier, `.ftz`, `.sat`, then the type. -/
def rank (m : String) : Nat :=
  if (roundings.lookup m).isSome then 0 else if m == "ftz" then 1 else if m == "sat" then 2
  else 3

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- What every form of this file asks of its modifiers besides the type: each flag once,
one rounding modifier at most, no `.cc` and no `.satfinite`, and the order of the syntax
(`ptxas` takes some other orders too: `units/9.7.3.3.marks`). Gives the rounding modifiers
there are. -/
def modifiers (i : LInstr) : Except DecodeError (List RoundingMode) :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "add: a modifier twice"
  else if rnds.length > 1 then invalid "add: more than one rounding modifier"
  else if has "cc" then invalid "add: .cc does not go with a floating-point type"
  else if has "satfinite" then invalid "add: .satfinite goes with the alternate formats only"
  else if !inOrder i.mods then
    invalid "add: the modifiers are not in the order of the syntax: .rnd, .ftz, .sat, the type"
  else .ok rnds

/-- Which form an instruction is, if it is one that is defined.

A component of a vector register as destination is defined without a guard and without
`.sat`. Under a guard that does not hold the device writes the first component into the
second, third or fourth (`docs/deviations.md`, D1), and `add.sat.f32` to a component
without a guard does not clamp (D2): those forms are not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  (modifiers i).bind fun rnds =>
    match typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "add: not a type"
      | some t =>
        if !types.contains t then invalid "add: a type the instruction does not have"
        else if t == .f64 && (has "ftz" || has "sat") then
          invalid "add: .ftz and .sat apply only to single precision"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && isValue b &&
            Sem.canRead t a && Sem.canRead t b) then
          invalid "add: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "add: a guarded write to a component of a vector register"
        else if has "sat" && !Sem.guardSafe dst then
          unsupported "add.sat: a component of a vector register as destination"
        else
          match rnds with
          | [rnd] => .ok ⟨rnd, true, has "ftz", has "sat", t, dst, a, b⟩
          | _     => .ok ⟨.rn, false, has "ftz", has "sat", t, dst, a, b⟩
    | _, _ => invalid "add: one type and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of rounding a single-precision `add` toward an infinity: "`.rm`, `.rp`:
for `add.f64`, requires `sm_13` or higher; for `add.f32`, requires `sm_20` or higher"
(9.7.3.3). `add.f64` needs `sm_13` already for its type. -/
def directedFeature : Feature := ⟨"add.f32 with .rm or .rp"⟩

/-- What the form needs to be available: its type, and for `add.f32` with `.rm` or `.rp`
that rounding. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .f32 && (f.rnd == .rm || f.rnd == .rp) then [directedFeature] else [])

/-- What `add` gives for two values: the exact sum, rounded once; with `ftz` the inputs
and the result flushed, with `sat` the result clamped. -/
def valueOf (fmt : FloatFormat) (rnd : RoundingMode) (ftz sat : Bool) (a b : FVal) : FVal :=
  let input (v : FVal) : FVal := if ftz then flush fmt v else v
  let r := roundFtz fmt rnd ftz ((input a).add (input b) rnd.negZero)
  if sat then saturate r else r

/-- The value of a form for the bits of its two operands; a NaN stands for whichever NaN
the oracle chooses. -/
def value (f : Form) (a b : BitVec f.t.width) : FVal :=
  match formatOf f.t with
  | some fmt => valueOf fmt f.rnd f.ftz f.sat (fmt.decode a) (fmt.decode b)
  | none     => .nan

/-- The value of a form without a rounding modifier, for the bits of its operands, what
they hold besides their bits, and the assembler's choice: the sum `fusedSum` gives,
rounded to nearest; with `ftz` the result flushed, with `sat` clamped. -/
def fused (f : Form) (choice : Nat) (ea eb : Option Exact) (a b : BitVec f.t.width) : FVal :=
  match formatOf f.t with
  | some fmt =>
    let r := roundFtz fmt .rn f.ftz
      (fusedSum fmt f.ftz (fusionTag f.t f.ftz) choice ea eb 0 (fmt.decode a) (fmt.decode b))
    if f.sat then saturate r else r
  | none => .nan

/-- Write the result for two operands. A form with a rounding modifier writes its value.
One without asks what its operands hold and what the assembler chose, and writes the
value that gives. -/
def result (f : Form) (a b : BitVec f.t.width) : Prog Eff Unit :=
  if f.rounded then writeFloat f.t f.dst (value f a b)
  else
    (Sem.exactAt f.a).bind fun ea => (Sem.exactAt f.b).bind fun eb =>
      Sem.choice.bind fun k => writeFloat f.t f.dst (fused f k ea eb a b)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (result f a b).bind fun _ => Prog.pure Control.next

/-- Where the assembler chose no fusion, a form without a rounding modifier has the value
of the addition rounded to nearest. -/
theorem fused_zero (f : Form) (ea eb : Option Exact) (a b : BitVec f.t.width)
    (h : f.rnd = .rn) : fused f 0 ea eb a b = value f a b := by
  unfold fused value valueOf
  split
  · simp only [fusedSum_plain, h]; rfl
  · rfl

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

The value is `value f x y` for the bits of the two operands. A value that is not a NaN is
written as its encoding; that it has one is a hypothesis here. For a NaN the bits are the
answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `add` with a rounding modifier does, for a result that is not a NaN.** If the
sources read as `x` and `y`, the destination can be written, and the value has the
encoding `n`, the program has one behaviour: the destination is set to `n`, nothing else
changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {n : Nat} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hw : Interp.Writes d id f.t f.dst s)
    (hv : value f x y ≠ .nan) (hn : fmt.encode? (value f x y) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [behaves_writeFloat_bind hf hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `add` with a rounding modifier does, for a NaN.** The oracle is asked for the
bits; if its answer is a NaN of the type, the program has one behaviour: the destination
is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f x y = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [hv, behaves_writeFloat_nan_bind hf hask hnan hw]
  exact Interp.behaves_pure _ _

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hv : value f x y = .nan) (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [hv]
  exact not_behaves_writeFloat_nan_bind hf hask hnan _ out

/-- **What `add` without a rounding modifier does, for a result that is not a NaN.** If
the sources read as `x` and `y` and hold `ea` and `eb` besides their bits, the assembler's
choice at the instruction is `k`, the destination can be written, and the value `fused`
gives has the encoding `n`, the program has one behaviour: the destination is set to `n`,
nothing else changes, and control goes on. -/
theorem behaves_exec_fused {s : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ea eb : Option Exact} {k n : Nat} (hr : f.rounded = false) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hk : Interp.Chooses d id s k) (hw : Interp.Writes d id f.t f.dst s)
    (hv : fused f k ea eb x y ≠ .nan) (hn : fmt.encode? (fused f k ea eb x y) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hk.behaves_bind,
    behaves_writeFloat_bind hf hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `add` without a rounding modifier does, for a NaN.** The oracle is asked for
the bits; if its answer is a NaN of the type, the destination is set to the answer, the
answer is used up, and control goes on. -/
theorem behaves_exec_fused_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} {ea eb : Option Exact} {k : Nat} (hr : f.rounded = false)
    (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hk : Interp.Chooses d id s k) (hw : Interp.Writes d id f.t f.dst s)
    (hv : fused f k ea eb x y = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hk.behaves_bind, hv,
    behaves_writeFloat_nan_bind hf hask hnan hw]
  exact Interp.behaves_pure _ _

/-! ### Where the assembler has several choices

A launch can list several choices for the instruction (`Launch.choices`). The oracle then
says which of them the assembler made, each time the instruction runs, and that answer
comes before the one for a NaN. -/

/-- **What `add` without a rounding modifier does where the launch lists several choices,
for a result that is not a NaN.** If the next answer of the oracle is the place `i` in
the list, the choice `k` is the one at that place: the destination is set to the encoding
of the value `fused` gives for `k`, the answer is used up, and control goes on. -/
theorem behaves_exec_asked {s s' : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ea eb : Option Exact} {cs : List Nat} {i : (Code.below cs.length).type} {k n : Nat}
    (hr : f.rounded = false) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hc : Interp.Allows d id s cs) (h2 : 2 ≤ cs.length)
    (hask : Interp.ask (.below cs.length) s = .ok (i, s'))
    (hk : k = cs.getD ((Code.below cs.length).toNat i) 0)
    (hw : Interp.Writes d id f.t f.dst s)
    (hv : fused f k ea eb x y ≠ .nan) (hn : fmt.encode? (fused f k ea eb x y) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s')) := by
  subst hk
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hc.behaves_choice_bind h2 hask,
    behaves_writeFloat_bind hf hv hn (hw.of_ask hask)]
  exact Interp.behaves_pure _ _

/-- **The same for a NaN.** The oracle is asked twice: for the choice, and then for the
bits; if the second answer is a NaN of the type, the destination is set to it. -/
theorem behaves_exec_asked_nan {s s' s'' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} {ea eb : Option Exact} {cs : List Nat}
    {i : (Code.below cs.length).type} {k : Nat}
    (hr : f.rounded = false) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hc : Interp.Allows d id s cs) (h2 : 2 ≤ cs.length)
    (hask : Interp.ask (.below cs.length) s = .ok (i, s'))
    (hk : k = cs.getD ((Code.below cs.length).toNat i) 0)
    (hw : Interp.Writes d id f.t f.dst s)
    (hv : fused f k ea eb x y = .nan)
    (hask' : Interp.ask (.bits f.t.width) s' = .ok (bits, s''))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s'')) := by
  subst hk
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hc.behaves_choice_bind h2 hask, hv,
    behaves_writeFloat_nan_bind hf hask' hnan (hw.of_ask hask)]
  exact Interp.behaves_pure _ _

end Laws

/-! ## The packed type `.f32x2`

"For `.f32x2` instruction type, forms input vectors of single precision (`.f32`) values
from source operands. Single precision (`.f32`) operands are then added in parallel to
produce `.f32x2` result in destination. For `.f32x2` instruction type, operands `d`, `a`
and `b` have `.b64` type." Element `i` of an operand is its bits `32 i` to `32 i + 31`
(`fA[0] = a[0:31]`, `fA[1] = a[32:63]`), which is `DataType.lane`. Each element is the
single-precision addition of `valueOf`, with the rounding mode and `.ftz` of the
instruction; the two results are written as one value (`writeFloats`). A NaN in an element
is asked of the oracle, once for the instruction (`fitsValues`). There is no `.sat`.

Without a rounding modifier the instruction may be fused as the scalar one: the choice of
the assembler is one for both elements, and the product an element uses is one a
multiplication of `.f32x2` left there (`fusionTag`, `fusedSum`), which this version does
not define (`Instructions/Mul.lean`). So no operand holds such a product, and the values
are those of the addition rounded to nearest; the model says it all the same, as for the
half-precision types. -/

/-- `add.rnd.ftz.f32x2 dst, a, b`. `rounded` says that the instruction names its rounding
mode; without one the mode is to nearest. -/
structure Pair where
  rnd : RoundingMode
  rounded : Bool
  ftz : Bool
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The operands of the form are `.b64` registers or components of a `.v2 .b64` vector
register. -/
def Pair.typed (f : Pair) : Bool :=
  (f.rounded || f.rnd == .rn) && Sem.canWrite .f32x2 f.dst && Sem.canRead .f32x2 f.a &&
    Sem.canRead .f32x2 f.b

/-- Which `add.f32x2` an instruction is, if it is one that is defined. As for the scalar
types, a component of a vector register as destination is defined without a guard only
(`docs/deviations.md`, D1). A constant is not an operand: "operands `d`, `a` and `b` have
`.b64` type", and `ptxas` rejects one. -/
def parsePair (i : LInstr) : Except DecodeError Pair :=
  let has (m : String) : Bool := i.mods.contains m
  (modifiers i).bind fun rnds =>
    match typeMods i, i.operands.mapM atom? with
    | ["f32x2"], some [dst, a, b] =>
      if has "sat" then invalid "add: .sat does not go with .f32x2"
      else if !([dst, a, b].all isRegister && Sem.canWrite .f32x2 dst &&
          Sem.canRead .f32x2 a && Sem.canRead .f32x2 b) then
        invalid "add: an operand does not fit the type"
      else if i.guarded && !Sem.guardSafe dst then
        unsupported "add: a guarded write to a component of a vector register"
      else
        match rnds with
        | [rnd] => .ok ⟨rnd, true, has "ftz", dst, a, b⟩
        | _     => .ok ⟨.rn, false, has "ftz", dst, a, b⟩
    | _, _ => invalid "add: one type and three operands, each a register, are expected"

def decodePair (i : LInstr) : Except DecodeError Pair := (parsePair i).bind (checked Pair.typed)

/-- The feature of `add.f32x2`: "introduced in PTX ISA version 8.6", "requires `sm_100` or
higher". `ptxas` calls it so. -/
def pairFeature : Feature := ⟨"add.f32x2"⟩

/-- What `add.f32x2` needs to be available. -/
def pairFeatures (_ : Pair) : List Feature := [pairFeature]

/-- The format of an element. -/
theorem formatOf_f32x2 : formatOf .f32x2 = some .binary32 := rfl

/-- The values of a form for the bits of its two operands, element 0 first: in each
element the single-precision sum, rounded once in the mode of the instruction, with `ftz`
the inputs and the result flushed. A NaN stands for whichever NaN the oracle chooses. -/
def pairValues (f : Pair) (a b : BitVec DataType.f32x2.width) : List FVal :=
  (List.range DataType.f32x2.count).map fun i =>
    valueOf .binary32 f.rnd f.ftz false (FloatFormat.binary32.decode (DataType.f32x2.lane a i))
      (FloatFormat.binary32.decode (DataType.f32x2.lane b i))

/-- The values of a form without a rounding modifier, for the bits of its operands, what
they hold besides their bits, and the assembler's choice: for each element the sum
`fusedSum` gives, rounded to nearest, with `ftz` the result flushed. -/
def pairFused (f : Pair) (choice : Nat) (ea eb : Option Exact)
    (a b : BitVec DataType.f32x2.width) : List FVal :=
  (List.range DataType.f32x2.count).map fun i =>
    roundFtz .binary32 .rn f.ftz
      (fusedSum .binary32 f.ftz (fusionTag .f32x2 f.ftz) choice ea eb i
        (FloatFormat.binary32.decode (DataType.f32x2.lane a i))
        (FloatFormat.binary32.decode (DataType.f32x2.lane b i)))

/-- Write the results for two operands. A form with a rounding modifier writes its values.
One without asks what its operands hold and what the assembler chose, and writes the
values that gives. -/
def pairResult (f : Pair) (a b : BitVec DataType.f32x2.width) : Prog Eff Unit :=
  if f.rounded then writeFloats .f32x2 f.dst (pairValues f a b)
  else
    (Sem.exactAt f.a).bind fun ea => (Sem.exactAt f.b).bind fun eb =>
      Sem.choice.bind fun k => writeFloats .f32x2 f.dst (pairFused f k ea eb a b)

def execPair (f : Pair) : Prog Eff Control :=
  (Sem.read .f32x2 f.a).bind fun a => (Sem.read .f32x2 f.b).bind fun b =>
    (pairResult f a b).bind fun _ => Prog.pure Control.next

/-- Where the assembler chose no fusion, a form without a rounding modifier has the values
of the addition rounded to nearest. -/
theorem pairFused_zero (f : Pair) (ea eb : Option Exact) (a b : BitVec DataType.f32x2.width)
    (h : f.rnd = .rn) : pairFused f 0 ea eb a b = pairValues f a b := by
  unfold pairFused pairValues valueOf
  simp only [fusedSum_plain, h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A form has a value for each element. -/
theorem length_pairValues (f : Pair) (a b : BitVec DataType.f32x2.width) :
    (pairValues f a b).length = DataType.f32x2.count := by
  simp [pairValues]

/-- So has a form without a rounding modifier, under every choice. -/
theorem length_pairFused (f : Pair) (k : Nat) (ea eb : Option Exact)
    (a b : BitVec DataType.f32x2.width) :
    (pairFused f k ea eb a b).length = DataType.f32x2.count := by
  simp [pairFused]

/-- The value of element `i` is the single-precision `add` of the two elements. -/
theorem getElem?_pairValues (f : Pair) (a b : BitVec DataType.f32x2.width) {i : Nat}
    (hi : i < DataType.f32x2.count) :
    (pairValues f a b)[i]? =
      some (valueOf .binary32 f.rnd f.ftz false
        (FloatFormat.binary32.decode (DataType.f32x2.lane a i))
        (FloatFormat.binary32.decode (DataType.f32x2.lane b i))) := by
  simp [pairValues, hi]

/-- What the decoder accepts is well typed. -/
theorem typed_of_decodePair {i : LInstr} {f : Pair} (h : decodePair i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ### What executing `add.f32x2` does

As for the half-precision types (`Instructions/AddHalf.lean`): with no NaN among the
values they are written as their encodings side by side; with one, the bits are the
answer of the oracle, in which each element is a result for its value. -/

section PairLaws

variable {d : Decls} {id : ThreadId}

/-- **What `add.rnd.f32x2` does, for results none of which is a NaN.** If the sources read
as `x` and `y`, the destination can be written, and the values have the encodings `ns`,
the destination is set to the encodings side by side, nothing else changes, and control
goes on. -/
theorem behaves_execPair {s : Exec} (f : Pair) {x y : BitVec DataType.f32x2.width}
    {ns : List Nat} (hr : f.rounded = true)
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hw : Interp.Writes d id .f32x2 f.dst s)
    (hv : (pairValues f x y).any (·.isNaN) = false)
    (hn : (pairValues f x y).mapM FloatFormat.binary32.encode? = some ns) :
    Interp.Behaves d id (execPair f) s
      (.ok (.next, Interp.setDest id .f32x2 f.dst (packed .f32x2 ns) s)) := by
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold pairResult
  simp only [hr, ↓reduceIte]
  rw [behaves_writeFloats_bind formatOf_f32x2 (length_pairValues f x y) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `add.rnd.f32x2` does, with a NaN among the results.** The oracle is asked for the
bits; if in its answer every element is a result for its value, the destination is set to
the answer, the answer is used up, and control goes on. -/
theorem behaves_execPair_nan {s s' : Exec} (f : Pair) {x y bits : BitVec DataType.f32x2.width}
    (hr : f.rounded = true)
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hw : Interp.Writes d id .f32x2 f.dst s) (hv : (pairValues f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits DataType.f32x2.width) s = .ok (bits, s'))
    (hfit : fitsValues .f32x2 .binary32 (pairValues f x y) bits = true) :
    Interp.Behaves d id (execPair f) s (.ok (.next, Interp.setDest id .f32x2 f.dst bits s')) := by
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold pairResult
  simp only [hr, ↓reduceIte]
  rw [behaves_writeFloats_nan_bind formatOf_f32x2 (length_pairValues f x y) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-- With a NaN among the results, an answer of the oracle in which an element is not a
result for its value is no behaviour. -/
theorem not_behaves_execPair_nan {s s' : Exec} (f : Pair)
    {x y bits : BitVec DataType.f32x2.width} (hr : f.rounded = true)
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hv : (pairValues f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits DataType.f32x2.width) s = .ok (bits, s'))
    (hfit : fitsValues .f32x2 .binary32 (pairValues f x y) bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (execPair f) s out := by
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold pairResult
  simp only [hr, ↓reduceIte]
  exact not_behaves_writeFloats_nan_bind formatOf_f32x2 (length_pairValues f x y) hv hask hfit _
    out

/-- **What `add.f32x2` without a rounding modifier does, for results none of which is a
NaN.** If the sources read as `x` and `y` and hold `ea` and `eb` besides their bits, the
assembler's choice at the instruction is `k`, the destination can be written, and the
values `pairFused` gives have the encodings `ns`, the destination is set to the encodings
side by side, nothing else changes, and control goes on. -/
theorem behaves_execPair_fused {s : Exec} (f : Pair) {x y : BitVec DataType.f32x2.width}
    {ea eb : Option Exact} {k : Nat} {ns : List Nat} (hr : f.rounded = false)
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hk : Interp.Chooses d id s k) (hw : Interp.Writes d id .f32x2 f.dst s)
    (hv : (pairFused f k ea eb x y).any (·.isNaN) = false)
    (hn : (pairFused f k ea eb x y).mapM FloatFormat.binary32.encode? = some ns) :
    Interp.Behaves d id (execPair f) s
      (.ok (.next, Interp.setDest id .f32x2 f.dst (packed .f32x2 ns) s)) := by
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold pairResult
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hk.behaves_bind,
    behaves_writeFloats_bind formatOf_f32x2 (length_pairFused f k ea eb x y) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `add.f32x2` without a rounding modifier does, with a NaN among the results.**
The oracle is asked for the bits; if in its answer every element is a result for its
value, the destination is set to the answer, the answer is used up, and control goes
on. -/
theorem behaves_execPair_fused_nan {s s' : Exec} (f : Pair)
    {x y bits : BitVec DataType.f32x2.width} {ea eb : Option Exact} {k : Nat}
    (hr : f.rounded = false)
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hk : Interp.Chooses d id s k) (hw : Interp.Writes d id .f32x2 f.dst s)
    (hv : (pairFused f k ea eb x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits DataType.f32x2.width) s = .ok (bits, s'))
    (hfit : fitsValues .f32x2 .binary32 (pairFused f k ea eb x y) bits = true) :
    Interp.Behaves d id (execPair f) s (.ok (.next, Interp.setDest id .f32x2 f.dst bits s')) := by
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold pairResult
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hk.behaves_bind,
    behaves_writeFloats_nan_bind formatOf_f32x2 (length_pairFused f k ea eb x y) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-- **What `add.f32x2` without a rounding modifier does where the launch lists several
choices, for results none of which is a NaN.** If the next answer of the oracle is the
place `i` in the list, the choice `k` is the one at that place: the destination is set to
the encodings of the values `pairFused` gives for `k`, the answer is used up, and control
goes on. -/
theorem behaves_execPair_asked {s s' : Exec} (f : Pair) {x y : BitVec DataType.f32x2.width}
    {ea eb : Option Exact} {cs : List Nat} {i : (Code.below cs.length).type} {k : Nat}
    {ns : List Nat} (hr : f.rounded = false)
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hc : Interp.Allows d id s cs) (h2 : 2 ≤ cs.length)
    (hask : Interp.ask (.below cs.length) s = .ok (i, s'))
    (hk : k = cs.getD ((Code.below cs.length).toNat i) 0)
    (hw : Interp.Writes d id .f32x2 f.dst s)
    (hv : (pairFused f k ea eb x y).any (·.isNaN) = false)
    (hn : (pairFused f k ea eb x y).mapM FloatFormat.binary32.encode? = some ns) :
    Interp.Behaves d id (execPair f) s
      (.ok (.next, Interp.setDest id .f32x2 f.dst (packed .f32x2 ns) s')) := by
  subst hk
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold pairResult
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hc.behaves_choice_bind h2 hask,
    behaves_writeFloats_bind formatOf_f32x2 (length_pairFused f _ ea eb x y) hv hn
      (hw.of_ask hask)]
  exact Interp.behaves_pure _ _

/-- **The same with a NaN among the results.** The oracle is asked twice: for the choice,
and then for the bits; if in the second answer every element is a result for its value,
the destination is set to it. -/
theorem behaves_execPair_asked_nan {s s' s'' : Exec} (f : Pair)
    {x y bits : BitVec DataType.f32x2.width} {ea eb : Option Exact} {cs : List Nat}
    {i : (Code.below cs.length).type} {k : Nat} (hr : f.rounded = false)
    (ha : Interp.Reads d id .f32x2 f.a s x) (hb : Interp.Reads d id .f32x2 f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hc : Interp.Allows d id s cs) (h2 : 2 ≤ cs.length)
    (hask : Interp.ask (.below cs.length) s = .ok (i, s'))
    (hk : k = cs.getD ((Code.below cs.length).toNat i) 0)
    (hw : Interp.Writes d id .f32x2 f.dst s)
    (hv : (pairFused f k ea eb x y).any (·.isNaN) = true)
    (hask' : Interp.ask (.bits DataType.f32x2.width) s' = .ok (bits, s''))
    (hfit : fitsValues .f32x2 .binary32 (pairFused f k ea eb x y) bits = true) :
    Interp.Behaves d id (execPair f) s (.ok (.next, Interp.setDest id .f32x2 f.dst bits s'')) := by
  subst hk
  unfold execPair
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold pairResult
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hc.behaves_choice_bind h2 hask,
    behaves_writeFloats_nan_bind formatOf_f32x2 (length_pairFused f _ ea eb x y) hv hask' hfit
      (hw.of_ask hask)]
  exact Interp.behaves_pure _ _

end PairLaws

end AddFloat

end Instructions

end PTX
