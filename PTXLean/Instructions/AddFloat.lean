module

public import PTXLean.Instructions.Floats

/-!
# `add`, floating point (9.7.3.3)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `add{.rnd}{.ftz}{.sat}.f32` and `add{.rnd}.f64`, with a rounding modifier or without; sources are registers, components of a vector register or constants | `.f32x2` (PTX 8.6, `sm_100`); a component of a vector register as destination |

The sum of the two values the encodings stand for, exact, with the rules of IEEE 754 for
zeros, infinities and invalid operations (`FVal.add`), rounded once in the mode the
instruction names (`FloatFormat.round`). That is `value`, a function of the two operands
with no part in the machine: a statement about the error of an `add` is a statement about
it. The program reads the operands, takes the value, and writes it; if the value is a
NaN, the oracle chooses which (`Instructions/Floats.lean`). With `.sat` there is no NaN
result, and nothing is asked.

`.ftz` and `.sat` are as `Instructions/Floats.lean` says, in this order: inputs flushed,
the exact sum, the result flushed or rounded, then clamped to `[0, 1]`.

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
for a launch with a given choice, or for every sequence of choices.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1), and then
nothing is fused: the assembler's choice is 0 everywhere. With the optimizer on, `ptxas`
fuses, and it does two more things to an `add`: it replaces a saturating sum without a
rounding modifier by a constant from the range of its operands, also for a NaN, and it
rounds a sum of two operands it knows the wrong way at a tie, with a rounding modifier
too (`docs/deviations.md`, D11 and D13).

This file has the forms with one floating-point type, `.f32`, `.f64` and `.f32x2`; the
instruction set sends an `add` there (`claims`). Half-precision `add` (9.7.4.1) and
mixed-precision `add` (9.7.5.1, `Instructions/AddMixed.lean`) are instructions of their
own.

Follows `ptxas` where it is narrower than the text of the spec: a special register is not
a source, and the bit bucket is not a destination. Stricter than `ptxas`, which accepts
`.sat` twice, and a single-precision constant for `add.f64`.

A component of a vector register as destination is not defined, because writes to a
component by other instructions do not always do on the device what the spec says
(`docs/deviations.md`, D1 and D2), and this one was not compared with it.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/AddFloat.lean`); `.ftz` and `.sat` against an
RTX 5090 (`Tests/Instructions/AddGpu.lean`); the program on random programs
(`lake exe instrfuzz`), where the oracle is answered as the device answers. The
arithmetic itself is the core's, compared with the device on about 130,000 results
(`Tests/Core/FloatGpu.lean`).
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

/-- The types of floating-point `add` that are defined here. -/
def types : List DataType := [.f32, .f64]

/-- The types of the forms this file has. -/
def typeNames : List String := ["f32", "f64", "f32x2"]

/-- The modifiers of `add` that are not a rounding mode or a type. `.satfinite` goes with
the alternate formats only (9.7.6.1). -/
def flags : List String := ["ftz", "sat", "cc", "satfinite"]

/-- The modifiers of an instruction that are neither a rounding mode nor a flag: its
types. -/
def typeMods (i : LInstr) : List String :=
  i.mods.filter fun m => (roundings.lookup m).isNone && !flags.contains m

/-- An `add` is one of this file's: it names one type, and that is `.f32`, `.f64` or
`.f32x2`. -/
def claims (i : LInstr) : Bool :=
  match typeMods i with
  | [name] => typeNames.contains name
  | _      => false

/-- The operands of the form can be read and written with its type, which is one that is
defined. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (f.rounded || f.rnd == .rn) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "add: a modifier twice"
  else if rnds.length > 1 then invalid "add: more than one rounding modifier"
  else if has "cc" then invalid "add: .cc does not go with a floating-point type"
  else if has "satfinite" then invalid "add: .satfinite goes with the alternate formats only"
  else
    match typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "add: not a type"
      | some t =>
        if name == "f32x2" then
          -- Packed single precision: the operands are `.b64` registers, or components
          -- of a vector register of that type.
          if has "sat" then invalid "add: .sat does not go with .f32x2"
          else if !([dst, a, b].all isRegister && Sem.canWrite t dst && Sem.canRead t a &&
              Sem.canRead t b) then
            invalid "add: an operand does not fit the type"
          else unsupported "add: the packed type .f32x2"
        else if !types.contains t then invalid "add: a type the instruction does not have"
        else if t == .f64 && (has "ftz" || has "sat") then
          invalid "add: .ftz and .sat apply only to single precision"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && isValue b &&
            Sem.canRead t a && Sem.canRead t b) then
          invalid "add: an operand does not fit the type"
        else if !Sem.guardSafe dst then
          unsupported "add: a component of a vector register as destination"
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

end AddFloat

end Instructions

end PTX
