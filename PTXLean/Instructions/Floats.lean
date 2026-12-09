module

public import PTXLean.Instructions.Common

/-!
# What the floating-point instructions share

The core gives the exact result of an operation and one rounding step
(`PTXLean/Core/Float`). What an instruction does around that is here, once:

* **`.ftz`** "flushes subnormal inputs and results to sign-preserving zero" (9.7.3):
  `flush` for an input; `roundFtz` for a result.
* **`.sat`** "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f":
  `saturate`.
* **Multiply-add fusion**: the exact product a multiplication without a rounding modifier
  leaves with its destination, and the sum an addition without one rounds (`fusionTag`,
  `fusedSum`, `fusedSum_cases`).
* **A NaN as result** is asked of the oracle: `writeFloat`. What is asked is that the
  answer is a NaN (`admitted_writeFloat_nan`); a result that is not a NaN asks nothing
  (`admitted_writeFloat_of_ne_nan`).
* **The laws of `writeFloat`**, for the laws of the instructions: what follows the write
  of a result that is not a NaN behaves as it does from the state with the destination
  set to the encoding (`behaves_writeFloat_bind`); for a NaN, from the state with the
  destination set to the answer of the oracle, if the answer is a NaN
  (`behaves_writeFloat_nan_bind`), and an answer that is not a NaN is no behaviour
  (`not_behaves_writeFloat_nan_bind`).

* **The results of a packed type** are written together: `writeFloats` takes a value for
  each element. If none is a NaN it writes their encodings side by side. Otherwise the
  oracle is asked once, for the whole value: `fitsValues` says that each element that is
  a NaN is some NaN, and every other element is the encoding of its value. Values that
  are not one for each element stop the program (`writeFloats_of_length_ne`). The laws are
  those of `writeFloat` (`behaves_writeFloats_bind`, `behaves_writeFloats_nan_bind`,
  `not_behaves_writeFloats_nan_bind`).

* **An approximate result** is asked of the oracle too: `writeAmong` writes a result the
  oracle chooses among those a test allows. The test of an instruction that is accurate to
  some units in the last place is `withinUlps`, with `withinUlpsFtz` for `.ftz`. The laws
  are those of a NaN result, with the test in place of "is a NaN"
  (`behaves_writeAmong_bind`, `not_behaves_writeAmong_bind`).

**When a result is flushed.** The spec does not say when a result counts as subnormal: by
its exact value, or after rounding. The two differ for an exact result just below the
smallest normal number. On an RTX 5090 it is after rounding, in the sense of IEEE 754
(7.5, "after rounding"): the exact result is rounded to the precision of the format as if
the exponent had no lower bound, and the result is flushed if that is still below the
smallest normal number. So `(1 - 2^-24) * 2^-126`, which has 24 significant bits, is
flushed in every rounding mode, although rounding it in the format gives the smallest
normal number; and `(1 - 2^-46) * 2^-126` is not flushed when rounding to nearest or
upward, because with 24 bits it is `2^-126`. `roundFtz` follows that
(`scripts/probes/fma.ptx`; about 36,000 results near the boundary agreed with this rule
and 135 of them not with "the exact value is below the smallest normal number", which a
first version had).

**Which NaN.** "Single-precision instructions return an unspecified NaN", and programs
"should not rely on the specific single-precision NaNs being generated"; "NaN payloads
are supported for double-precision instructions" (9.7.3), without a rule for which
operand's payload the result has. So for both the result is some NaN encoding, the
oracle's choice, and what is asked of the oracle is that it is one (`isNaNBits`).

That no rule should be built in shows on the device (`scripts/probes/fma-nan.ptx`). On an
RTX 5090 a single-precision NaN result is always `0x7fffffff`. A double-precision `fma`
at run time returns the NaN of its second operand if that is one, else of the third, else
of the first, made quiet; but where the assembler evaluates the instruction itself,
because its operands are constants, the result can be another of the operands' NaNs. So
one instruction has more than one NaN, depending on what the assembler knows.
-/

@[expose] public section

namespace PTX

namespace Instructions

/-- The packed types of the alternate floating-point formats an instruction can name for
a source (9.7.6). An operand of such a type is a `.b32` register, or a `.b16` register for
`.e2m1x4`, which is what `Sem.canRead` and `Sem.canWrite` say for these types. -/
def altTypes : List String :=
  ["e5m2x4", "e4m3x4", "e3m2x4", "e2m3x4", "e2m1x4", "e2m1p4x4", "ue8m0x4"]

/-- The alternate formats an instruction can name for its result (9.7.6). -/
def altResults : List String := ["e5m2x4", "e4m3x4"]

/-- The feature of computing in half precision: the instructions of 9.7.4 on `.f16` and
`.f16x2` "require `sm_53` or higher", each by its own note. It is apart from the types: an
`.f16` register can be declared, loaded and stored on a target that cannot add two of
them. `ptxas` has one feature for all of them, "f16 arithemetic and compare instructions"
(its spelling), and so has the model. -/
def halfFeature : Feature := ⟨"f16 arithmetic and compare instructions"⟩

/-- The format of a floating-point instruction type. -/
def formatOf (t : DataType) : Option FloatFormat :=
  match t.elem with
  | .float k => k.format?
  | _        => none

/-- A number below the smallest normal number of the format, and not zero. -/
def isTiny (fmt : FloatFormat) : FVal → Bool
  | .finite q => decide (q.abs < pow2 fmt.emin)
  | _         => false

/-- An input as `.ftz` sees it: a number below the smallest normal number of the format is
a zero of the same sign. -/
def flush (fmt : FloatFormat) (v : FVal) : FVal :=
  if isTiny fmt v then .zero v.isNeg else v

/-- The format with the same precision and exponents far below its smallest: rounding in
it is rounding "as though the exponent range were unbounded" (IEEE 754, 7.5), for every
result an instruction on the format can have. -/
def unbounded (fmt : FloatFormat) : FloatFormat := { fmt with expBits := 2 * fmt.expBits + 2 }

/-- Round an exact result. With `ftz` a result that is below the smallest normal number
after rounding without a lower bound on the exponent is a zero of the same sign. -/
def roundFtz (fmt : FloatFormat) (m : RoundingMode) (ftz : Bool) (exact : FVal) : FVal :=
  if ftz && isTiny fmt ((unbounded fmt).round m exact) then .zero exact.isNeg
  else fmt.round m exact

/-- A result as `.sat` leaves it: in the range from 0 to 1, with `+0` for a NaN and for
everything negative, `-0` included. -/
def saturate : FVal → FVal
  | .nan      => .zero false
  | .inf neg  => if neg then .zero false else .finite 1
  | .zero _   => .zero false
  | .finite q => if q < 0 then .zero false else if 1 < q then .finite 1 else .finite q

/-- The bits are a NaN of the type. -/
def isNaNBits (t : DataType) (v : BitVec t.width) : Bool :=
  match formatOf t with
  | some fmt => fmt.isNaNCode v.toNat
  | none     => false

/-- Write a floating-point result of type `t`: its encoding, or for a NaN an encoding the
oracle chooses among the NaNs of the type. A result the format cannot hold stops the
program; rounding gives none. -/
def writeFloat (t : DataType) (dst : LAtom) (v : FVal) : Prog Eff Unit :=
  match v, formatOf t with
  | .nan, some _ =>
    (Sem.choose (.bits t.width) fun bits => isNaNBits t bits = true).bind fun bits =>
      Sem.write t dst bits
  | v, some fmt =>
    match fmt.encode? v with
    | some n => Sem.write t dst (BitVec.ofNat _ n)
    | none   => Sem.unsupported "a floating-point result the format cannot hold"
  | _, none => Sem.unsupported "a type that is not a floating-point format"

/-! ## A result for each element

An instruction of a packed type computes each element on its own and writes them as one
value. A NaN can come up in one element and not in the other. The oracle is then asked
once for the whole value, and what is asked of it fixes every element that is not a NaN:
so one instruction uses up at most one answer, and one that has no NaN uses none.

On an RTX 5090 the NaN of a half-precision element is `0x7fff`, for `.f16` and `.bf16`
(`scripts/probes/add-half-vectors.py`); the model says only that it is a NaN. -/

/-- The bits `c` are a result for the value `v`: for a NaN some NaN of the format, for
another value its encoding. -/
def fitsValue (fmt : FloatFormat) (v : FVal) (c : Nat) : Bool :=
  match v with
  | .nan => fmt.isNaNCode c
  | v    => fmt.encode? v == some c

/-- Every element of `bits` is a result for its value, the values being those of the
elements in order, and the padding between elements is zero. -/
def fitsValues (t : DataType) (fmt : FloatFormat) (vs : List FVal) (bits : BitVec t.width) :
    Bool :=
  ((List.range t.count).all fun i => fitsValue fmt (vs.getD i .nan) (t.lane bits i).toNat) &&
    decide (t.Padded bits)

/-- The value of type `t` with the encodings `ns` as its elements, in order. -/
def packed (t : DataType) (ns : List Nat) : BitVec t.width :=
  t.pack fun i => BitVec.ofNat _ (ns.getD i 0)

/-- Write the results of an instruction of type `t`, one value for each element: their
encodings side by side, or, if one of them is a NaN, a value the oracle chooses in which
that element is a NaN of the format and every other element is the encoding of its value.
A result the format cannot hold stops the program; rounding gives none.

The values have to be as many as the type has elements, or the program stops. Without
that test a list that is too short would be written with zeros in the elements it lacks,
or ask the oracle for them, and one that is too long could ask for a NaN that is in no
element. -/
def writeFloats (t : DataType) (dst : LAtom) (vs : List FVal) : Prog Eff Unit :=
  match formatOf t with
  | some fmt =>
    if vs.length != t.count then
      Sem.unsupported "a result for each element of the type is expected"
    else if vs.any (·.isNaN) then
      (Sem.choose (.bits t.width) fun bits => fitsValues t fmt vs bits = true).bind fun bits =>
        Sem.write t dst bits
    else
      match vs.mapM fmt.encode? with
      | some ns => Sem.write t dst (packed t ns)
      | none    => Sem.unsupported "a floating-point result the format cannot hold"
  | none => Sem.unsupported "a type that is not a floating-point format"

/-! ## Results within a bound

Some instructions are approximate: the spec bounds the error and does not give the result
("the maximum ulp error is 1", 9.7.3.13). Such an instruction has a set of results, and
the oracle chooses one.

The spec does not say which unit in the last place the error is measured in, the one at
the exact value or the one at the result; they differ where the two lie on the two sides
of a power of two. The larger of the two is taken here, which allows more, so a statement
proved for every allowed result holds under either reading. -/

/-- The unit in the last place at a number that is not zero: the distance between the
numbers of the format next to it, as though the exponent had no upper bound. -/
def ulpAt (fmt : FloatFormat) (q : Rat) : Rat :=
  let e := ilog2 q.abs
  pow2 ((if e < fmt.emin then fmt.emin else e) - fmt.manBits)

/-- The power of two above the largest number of the format. An infinity counts as this
number where a distance is measured. -/
def beyond (fmt : FloatFormat) : Rat := pow2 (ilog2 fmt.maxFinite + 1)

/-- `r` is within `k` units in the last place of the exact value `q`, which is not zero.
The unit is the larger of the one at `q` and the one at `r`. A zero or an infinity has
the sign of `q`; an infinity is within the bound if `q` is beyond the format or at most
that far below it. A NaN is not within the bound. -/
def withinUlps (fmt : FloatFormat) (k : Nat) (q : Rat) : FVal → Bool
  | .nan      => false
  | .finite x =>
    let u := if ulpAt fmt q ≤ ulpAt fmt x then ulpAt fmt x else ulpAt fmt q
    decide ((x - q).abs ≤ k * u)
  | .zero neg =>
    neg == decide (q < 0) && decide (q.abs ≤ k * pow2 (fmt.emin - fmt.manBits))
  | .inf neg  =>
    let u := if ulpAt fmt q ≤ ulpAt fmt (beyond fmt) then ulpAt fmt (beyond fmt) else ulpAt fmt q
    neg == decide (q < 0) && decide (beyond fmt - q.abs ≤ k * u)

/-- The same with `.ftz`, which makes a result below the smallest normal number a zero of
its sign. So no such number is a result, and a zero is one where a number below the
smallest normal number is within the bound: where `q` is at most `k - 1` units above the
smallest normal number. (For a `k` so small that this is still in the lowest binade.) -/
def withinUlpsFtz (fmt : FloatFormat) (k : Nat) (q : Rat) : FVal → Bool
  | .zero neg =>
    neg == decide (q < 0) &&
      decide (q.abs ≤ pow2 fmt.emin + ((k : Rat) - 1) * pow2 (fmt.emin - fmt.manBits))
  | r => !isTiny fmt r && withinUlps fmt k q r

/-- Write a floating-point result of type `t` that the oracle chooses among the encodings
whose value `ok` allows. -/
def writeAmong (t : DataType) (dst : LAtom) (ok : FVal → Bool) : Prog Eff Unit :=
  match formatOf t with
  | some fmt =>
    (Sem.choose (.bits t.width) fun bits => ok (fmt.decode bits) = true).bind fun bits =>
      Sem.write t dst bits
  | none => Sem.unsupported "a type that is not a floating-point format"

/-! ## Multiply-add fusion

"`mul`/`add` and `mul`/`sub` sequences with no rounding modifiers may be optimized to use
fused-multiply-add instructions on the target device" (9.7.3.5). Whether it does so is the
assembler's choice, and how far it follows a product is a data-flow analysis inside it
(`scripts/probes/fusion.py`). The model does not reproduce that analysis. It has two
pieces (`docs/design.md`, 8.6):

* a multiplication without a rounding modifier leaves its exact product with the
  destination register (`Exact`, `Sem.keep`), where it stays until the register is
  written; `mov` copies it;
* at an addition without a rounding modifier the assembler has a choice
  (`Launch.choices`, `Sem.choice`): 0 for no fusion, 1 to use the exact product of the
  first source if it holds one, 2 for the second. The launch lists the choices the
  assembler may make at the instruction: one, which is then the choice every time, or
  several, among which the oracle says which each time the instruction runs.

So an addition is fused only where a product reaches it, and the fused result is that of
a multiply-add: the exact product plus the other operand, rounded once.

For a packed type the register holds a product for each element, and the choice at the
addition is one for all of them (`usable` and `fusedSum` take the element): on the device
both elements are fused or none (`scripts/probes/fusion-packed.py`). -/

/-- The mark of an exact product: the type of the instruction, as its place among the
types the spec names, and whether the instruction has `.ftz`. An addition uses a product
only with its own mark: `ptxas` fuses a `mul` and an `add` of one type that both have
`.ftz` or both have not.

The mark names the type and not its width, because the bits of a product can reach an
addition of another type of the same width: a `mov.b32` takes the exact values along, and
a `.b32` register is an operand of `.f32`, `.f16x2` and `.bf16x2` alike. The exact
products of a `mul.f16x2` are not what an `add.bf16x2` adds, which reads the same bits as
other numbers (`fusionTag_inj`). -/
def fusionTag (t : DataType) (ftz : Bool) : Nat :=
  2 * DataType.named.findIdx (·.2 == t) + ftz.toNat

/-- Two marks are equal only for one type and one setting of `.ftz`, for a type the spec
names. -/
theorem fusionTag_inj {t t' : DataType} {z z' : Bool} (ht : t.name?.isSome = true)
    (h : fusionTag t z = fusionTag t' z') : t = t' ∧ z = z' := by
  unfold fusionTag at h
  have hi : DataType.named.findIdx (·.2 == t) = DataType.named.findIdx (·.2 == t') ∧ z = z' := by
    cases z <;> cases z' <;> simp only [Bool.toNat_true, Bool.toNat_false] at h <;>
      first
        | exact ⟨by omega, rfl⟩
        | exact absurd h (by omega)
  refine ⟨?_, hi.2⟩
  have hlt : DataType.named.findIdx (·.2 == t) < DataType.named.length := by
    apply List.findIdx_lt_length_of_exists
    unfold DataType.name? at ht
    rw [Option.isSome_map, List.find?_isSome] at ht
    exact ht
  have h1 := List.findIdx_getElem (p := (·.2 == t)) (xs := DataType.named) (w := hlt)
  have hlt' : DataType.named.findIdx (·.2 == t') < DataType.named.length := hi.1 ▸ hlt
  have h2 := List.findIdx_getElem (p := (·.2 == t')) (xs := DataType.named) (w := hlt')
  have e1 := eq_of_beq h1
  have e2 := eq_of_beq h2
  rw [← e1, ← e2]
  simp only [hi.1]

/-- The choices of the assembler at an addition without a rounding modifier. -/
def fuseLeft : Nat := 1
def fuseRight : Nat := 2

/-- The exact value an addition uses for element `i` of an operand, if the operand holds
exact values with the mark of the addition. A scalar type has element 0 only. -/
def usable (tag : Nat) (e : Option Exact) (i : Nat) : Option FVal :=
  (e.filter (·.tag == tag)).bind (·.lane? i)

/-- The exact sum an addition without a rounding modifier rounds, for element `i` of its
operands, whose values there are `a` and `b`. With the choice to fuse on a side, and that
operand holding an exact product for the element, it is the product plus the other
operand, the sum of a multiply-add. Otherwise it is the sum of the two operands. With
`ftz` the operands are flushed; an exact product is used as it is.

The choice is one for the execution of the instruction: for a packed type every element
is fused on the same side. On an RTX 5090 that is what `ptxas` does (`scripts/probes/fusion-packed.py`). -/
def fusedSum (fmt : FloatFormat) (ftz : Bool) (tag choice : Nat) (ea eb : Option Exact)
    (i : Nat) (a b : FVal) : FVal :=
  let input (v : FVal) : FVal := if ftz then flush fmt v else v
  if choice == fuseLeft then
    match usable tag ea i with
    | some p => p.add (input b)
    | none   => (input a).add (input b)
  else if choice == fuseRight then
    match usable tag eb i with
    | some p => (input a).add p
    | none   => (input a).add (input b)
  else (input a).add (input b)

/-- **The sum is one of three**: that of the two operands, or the exact product of the
first operand plus the second, or the first plus the exact product of the second. One
multiply-add uses one product. -/
theorem fusedSum_cases (fmt : FloatFormat) (ftz : Bool) (tag choice : Nat)
    (ea eb : Option Exact) (i : Nat) (a b : FVal) :
    let input (v : FVal) : FVal := if ftz then flush fmt v else v
    fusedSum fmt ftz tag choice ea eb i a b = (input a).add (input b) ∨
    (∃ p, usable tag ea i = some p ∧
      fusedSum fmt ftz tag choice ea eb i a b = p.add (input b)) ∨
    (∃ p, usable tag eb i = some p ∧
      fusedSum fmt ftz tag choice ea eb i a b = (input a).add p) := by
  intro input
  unfold fusedSum
  by_cases h1 : (choice == fuseLeft) = true
  · simp only [h1, ↓reduceIte]
    cases h : usable tag ea i with
    | none => exact .inl rfl
    | some p => exact .inr (.inl ⟨p, rfl, rfl⟩)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (choice == fuseRight) = true
    · simp only [h2, ↓reduceIte]
      cases h : usable tag eb i with
      | none => exact .inl rfl
      | some p => exact .inr (.inr ⟨p, rfl, rfl⟩)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact .inl rfl

/-- Where the assembler chose no fusion, or no operand holds a product, the sum is that
of the two operands. -/
theorem fusedSum_plain (fmt : FloatFormat) (ftz : Bool) (tag : Nat) (ea eb : Option Exact)
    (i : Nat) (a b : FVal) :
    fusedSum fmt ftz tag 0 ea eb i a b =
      (if ftz then flush fmt a else a).add (if ftz then flush fmt b else b) := by
  simp [fusedSum, fuseLeft, fuseRight]

/-! ## What is asked of the oracle -/

/-- A result that is not a NaN asks nothing of the oracle. -/
theorem admitted_writeFloat_of_ne_nan {d : Decls} {id : ThreadId} (t : DataType) (dst : LAtom)
    {v : FVal} (h : v ≠ .nan) (s : Exec) : Interp.Admitted d id (writeFloat t dst v) s := by
  unfold writeFloat
  split
  · exact absurd rfl h
  · split
    · exact Interp.admitted_write _ _ _ _ _
    · exact Interp.admitted_unsupported _ _
  · exact Interp.admitted_unsupported _ _

/-- For a NaN result, the oracle respected what was asked exactly if its answer is a NaN
of the type. -/
theorem admitted_writeFloat_nan {d : Decls} {id : ThreadId} (t : DataType) (dst : LAtom)
    {fmt : FloatFormat} (hf : formatOf t = some fmt) (s : Exec) :
    Interp.Admitted d id (writeFloat t dst .nan) s ↔
      ∀ bits s', Interp.ask (.bits t.width) s = .ok (bits, s') → isNaNBits t bits = true := by
  unfold writeFloat
  rw [hf]
  simp only
  rw [Interp.admitted_bind, Interp.admitted_choose]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun _ _ _ => Interp.admitted_write _ _ _ _ _⟩

/-! ## What writing a result does -/

section Laws

variable {β : Type} {d : Decls} {id : ThreadId}

/-- A result that is not a NaN and has the encoding `n` is written as `n`. -/
theorem writeFloat_of_encode? {t : DataType} {dst : LAtom} {v : FVal} {fmt : FloatFormat}
    {n : Nat} (hf : formatOf t = some fmt) (hv : v ≠ .nan) (hn : fmt.encode? v = some n) :
    writeFloat t dst v = Sem.write t dst (BitVec.ofNat _ n) := by
  cases v <;> simp_all [writeFloat]

/-- A NaN result is asked of the oracle and written. -/
theorem writeFloat_nan {t : DataType} {dst : LAtom} {fmt : FloatFormat}
    (hf : formatOf t = some fmt) :
    writeFloat t dst .nan =
      (Sem.choose (.bits t.width) fun bits => isNaNBits t bits = true).bind fun bits =>
        Sem.write t dst bits := by
  simp [writeFloat, hf]

/-- What follows the write of a result that is not a NaN behaves as it does from the
state with the destination set to the encoding. -/
theorem behaves_writeFloat_bind {t : DataType} {dst : LAtom} {v : FVal} {fmt : FloatFormat}
    {n : Nat} {s : Exec} (hf : formatOf t = some fmt) (hv : v ≠ .nan)
    (hn : fmt.encode? v = some n) (hw : Interp.Writes d id t dst s) (f : Unit → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((writeFloat t dst v).bind f) s out ↔
      Interp.Behaves d id (f ()) (Interp.setDest id t dst (BitVec.ofNat _ n) s) out := by
  rw [writeFloat_of_encode? hf hv hn]
  exact hw.behaves_bind _ f out

/-- What follows the write of a NaN behaves as it does from the state with the destination
set to the answer of the oracle, if the answer is a NaN. -/
theorem behaves_writeFloat_nan_bind {t : DataType} {dst : LAtom} {fmt : FloatFormat}
    {s s' : Exec} {bits : BitVec t.width} (hf : formatOf t = some fmt)
    (hask : Interp.ask (.bits t.width) s = .ok (bits, s')) (hnan : isNaNBits t bits = true)
    (hw : Interp.Writes d id t dst s) (f : Unit → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((writeFloat t dst .nan).bind f) s out ↔
      Interp.Behaves d id (f ()) (Interp.setDest id t dst bits s') out := by
  rw [writeFloat_nan hf, Prog.bind_assoc, Interp.behaves_choose_bind hask hnan]
  exact (hw.of_ask hask).behaves_bind bits f out

/-- An answer that is not a NaN is no behaviour. -/
theorem not_behaves_writeFloat_nan_bind {t : DataType} {dst : LAtom} {fmt : FloatFormat}
    {s s' : Exec} {bits : BitVec t.width} (hf : formatOf t = some fmt)
    (hask : Interp.ask (.bits t.width) s = .ok (bits, s')) (hnan : isNaNBits t bits = false)
    (f : Unit → Prog Eff β) (out : Except Failure (β × Exec)) :
    ¬ Interp.Behaves d id ((writeFloat t dst .nan).bind f) s out := by
  rw [writeFloat_nan hf, Prog.bind_assoc]
  exact Interp.not_behaves_choose_bind hask (by simp [hnan]) _ out

/-! ### The results of a packed type -/

/-- Results none of which is a NaN, with the encodings `ns`, are written side by side. -/
theorem writeFloats_of_encode? {t : DataType} {dst : LAtom} {vs : List FVal} {fmt : FloatFormat}
    {ns : List Nat} (hf : formatOf t = some fmt) (hl : vs.length = t.count)
    (hv : vs.any (·.isNaN) = false) (hn : vs.mapM fmt.encode? = some ns) :
    writeFloats t dst vs = Sem.write t dst (packed t ns) := by
  simp [writeFloats, hf, hl, hv, hn]

/-- Results with a NaN among them are asked of the oracle and written. -/
theorem writeFloats_nan {t : DataType} {dst : LAtom} {vs : List FVal} {fmt : FloatFormat}
    (hf : formatOf t = some fmt) (hl : vs.length = t.count) (hv : vs.any (·.isNaN) = true) :
    writeFloats t dst vs =
      (Sem.choose (.bits t.width) fun bits => fitsValues t fmt vs bits = true).bind fun bits =>
        Sem.write t dst bits := by
  simp [writeFloats, hf, hl, hv]

/-- Values that are not one for each element of the type are not written: the program
stops, and the oracle is not asked. -/
theorem writeFloats_of_length_ne {t : DataType} {dst : LAtom} {vs : List FVal}
    {fmt : FloatFormat} (hf : formatOf t = some fmt) (hl : vs.length ≠ t.count) :
    writeFloats t dst vs = Sem.unsupported "a result for each element of the type is expected" := by
  simp [writeFloats, hf, hl]

/-- Results none of which is a NaN ask nothing of the oracle. -/
theorem admitted_writeFloats_of_no_nan (t : DataType) (dst : LAtom) {vs : List FVal}
    (hv : vs.any (·.isNaN) = false) (s : Exec) :
    Interp.Admitted d id (writeFloats t dst vs) s := by
  unfold writeFloats
  split
  · split
    · exact Interp.admitted_unsupported _ _
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Interp.admitted_write _ _ _ _ _
      · exact Interp.admitted_unsupported _ _
  · exact Interp.admitted_unsupported _ _

/-- With a NaN among the results, the oracle respected what was asked exactly if in its
answer every element is a result for its value. -/
theorem admitted_writeFloats_nan (t : DataType) (dst : LAtom) {vs : List FVal}
    {fmt : FloatFormat} (hf : formatOf t = some fmt) (hl : vs.length = t.count)
    (hv : vs.any (·.isNaN) = true) (s : Exec) :
    Interp.Admitted d id (writeFloats t dst vs) s ↔
      ∀ bits s', Interp.ask (.bits t.width) s = .ok (bits, s') →
        fitsValues t fmt vs bits = true := by
  rw [writeFloats_nan hf hl hv, Interp.admitted_bind, Interp.admitted_choose]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun _ _ _ => Interp.admitted_write _ _ _ _ _⟩

/-- What follows the write of results none of which is a NaN behaves as it does from the
state with the destination set to their encodings side by side. -/
theorem behaves_writeFloats_bind {t : DataType} {dst : LAtom} {vs : List FVal}
    {fmt : FloatFormat} {ns : List Nat} {s : Exec} (hf : formatOf t = some fmt)
    (hl : vs.length = t.count)
    (hv : vs.any (·.isNaN) = false) (hn : vs.mapM fmt.encode? = some ns)
    (hw : Interp.Writes d id t dst s) (f : Unit → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((writeFloats t dst vs).bind f) s out ↔
      Interp.Behaves d id (f ()) (Interp.setDest id t dst (packed t ns) s) out := by
  rw [writeFloats_of_encode? hf hl hv hn]
  exact hw.behaves_bind _ f out

/-- What follows the write of results with a NaN among them behaves as it does from the
state with the destination set to the answer of the oracle, if every element of the
answer is a result for its value. -/
theorem behaves_writeFloats_nan_bind {t : DataType} {dst : LAtom} {vs : List FVal}
    {fmt : FloatFormat} {s s' : Exec} {bits : BitVec t.width} (hf : formatOf t = some fmt)
    (hl : vs.length = t.count) (hv : vs.any (·.isNaN) = true)
    (hask : Interp.ask (.bits t.width) s = .ok (bits, s'))
    (hfit : fitsValues t fmt vs bits = true)
    (hw : Interp.Writes d id t dst s) (f : Unit → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((writeFloats t dst vs).bind f) s out ↔
      Interp.Behaves d id (f ()) (Interp.setDest id t dst bits s') out := by
  rw [writeFloats_nan hf hl hv, Prog.bind_assoc, Interp.behaves_choose_bind hask hfit]
  exact (hw.of_ask hask).behaves_bind bits f out

/-- An answer in which an element is not a result for its value is no behaviour. -/
theorem not_behaves_writeFloats_nan_bind {t : DataType} {dst : LAtom} {vs : List FVal}
    {fmt : FloatFormat} {s s' : Exec} {bits : BitVec t.width} (hf : formatOf t = some fmt)
    (hl : vs.length = t.count) (hv : vs.any (·.isNaN) = true)
    (hask : Interp.ask (.bits t.width) s = .ok (bits, s'))
    (hfit : fitsValues t fmt vs bits = false)
    (f : Unit → Prog Eff β) (out : Except Failure (β × Exec)) :
    ¬ Interp.Behaves d id ((writeFloats t dst vs).bind f) s out := by
  rw [writeFloats_nan hf hl hv, Prog.bind_assoc]
  exact Interp.not_behaves_choose_bind hask (by simp [hfit]) _ out

/-- An element of the encodings written side by side is the encoding of its value. -/
theorem lane_packed {t : DataType} (ns : List Nat) {i : Nat} (ht : t.WellFormed)
    (hi : i < t.count) : t.lane (packed t ns) i = BitVec.ofNat _ (ns.getD i 0) :=
  DataType.lane_pack t _ i ht hi

/-- In an answer the oracle may give, an element whose value is a NaN is a NaN, and
another element is the encoding of its value. -/
theorem fitsValue_of_fitsValues {t : DataType} {fmt : FloatFormat} {vs : List FVal}
    {bits : BitVec t.width} (h : fitsValues t fmt vs bits = true) {i : Nat} (hi : i < t.count) :
    fitsValue fmt (vs.getD i .nan) (t.lane bits i).toNat = true := by
  unfold fitsValues at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 i (List.mem_range.mpr hi)

/-- A result among those allowed is asked of the oracle and written. -/
theorem writeAmong_eq {t : DataType} {dst : LAtom} {ok : FVal → Bool} {fmt : FloatFormat}
    (hf : formatOf t = some fmt) :
    writeAmong t dst ok =
      (Sem.choose (.bits t.width) fun bits => ok (fmt.decode bits) = true).bind fun bits =>
        Sem.write t dst bits := by
  simp [writeAmong, hf]

/-- What follows the write of an approximate result behaves as it does from the state
with the destination set to the answer of the oracle, if the answer is allowed. -/
theorem behaves_writeAmong_bind {t : DataType} {dst : LAtom} {ok : FVal → Bool}
    {fmt : FloatFormat} {s s' : Exec} {bits : BitVec t.width} (hf : formatOf t = some fmt)
    (hask : Interp.ask (.bits t.width) s = .ok (bits, s')) (hok : ok (fmt.decode bits) = true)
    (hw : Interp.Writes d id t dst s) (f : Unit → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((writeAmong t dst ok).bind f) s out ↔
      Interp.Behaves d id (f ()) (Interp.setDest id t dst bits s') out := by
  rw [writeAmong_eq hf, Prog.bind_assoc, Interp.behaves_choose_bind hask hok]
  exact (hw.of_ask hask).behaves_bind bits f out

/-- An answer that is not allowed is no behaviour. -/
theorem not_behaves_writeAmong_bind {t : DataType} {dst : LAtom} {ok : FVal → Bool}
    {fmt : FloatFormat} {s s' : Exec} {bits : BitVec t.width} (hf : formatOf t = some fmt)
    (hask : Interp.ask (.bits t.width) s = .ok (bits, s')) (hok : ok (fmt.decode bits) = false)
    (f : Unit → Prog Eff β) (out : Except Failure (β × Exec)) :
    ¬ Interp.Behaves d id ((writeAmong t dst ok).bind f) s out := by
  rw [writeAmong_eq hf, Prog.bind_assoc]
  exact Interp.not_behaves_choose_bind hask (by simp [hok]) _ out

end Laws

/-! ## Multiply-subtract fusion

A `sub` without a rounding modifier may be fused with a product as an `add` is
(9.7.3.4), and the product can be either operand: `a * b - c` is a multiply-add of the
product and `-c`, and `c - a * b` one of `-(a * b)` and `c`. So the choices of the
assembler are those of an addition (`fuseLeft`, `fuseRight`), with the exact product used
in place of the operand it is the value of, and the difference taken as `FVal.sub` takes
it: the first value plus the negated second, rounded once. On an RTX 5090 `ptxas -O3`
fuses a `mul` with a later `sub` on either side, and `-O0` with neither
(`scripts/probes/fusion.py`, `sub d,t,-c` and `sub d,-c,t`). -/

/-- The exact difference a subtraction without a rounding modifier rounds, for element `i`
of its operands, whose values there are `a` and `b`. With the choice to fuse on a side, and
that operand holding an exact product for the element, it is the product minus the other
operand, or the other operand minus the product. Otherwise it is the difference of the two
operands. With `ftz` the operands are flushed; an exact product is used as it is. -/
def fusedDiff (fmt : FloatFormat) (ftz : Bool) (tag choice : Nat) (ea eb : Option Exact)
    (i : Nat) (a b : FVal) : FVal :=
  let input (v : FVal) : FVal := if ftz then flush fmt v else v
  if choice == fuseLeft then
    match usable tag ea i with
    | some p => p.sub (input b)
    | none   => (input a).sub (input b)
  else if choice == fuseRight then
    match usable tag eb i with
    | some p => (input a).sub p
    | none   => (input a).sub (input b)
  else (input a).sub (input b)

/-- **The difference is one of three**: that of the two operands, or the exact product of
the first operand minus the second, or the first minus the exact product of the second. -/
theorem fusedDiff_cases (fmt : FloatFormat) (ftz : Bool) (tag choice : Nat)
    (ea eb : Option Exact) (i : Nat) (a b : FVal) :
    let input (v : FVal) : FVal := if ftz then flush fmt v else v
    fusedDiff fmt ftz tag choice ea eb i a b = (input a).sub (input b) ∨
    (∃ p, usable tag ea i = some p ∧
      fusedDiff fmt ftz tag choice ea eb i a b = p.sub (input b)) ∨
    (∃ p, usable tag eb i = some p ∧
      fusedDiff fmt ftz tag choice ea eb i a b = (input a).sub p) := by
  intro input
  unfold fusedDiff
  by_cases h1 : (choice == fuseLeft) = true
  · simp only [h1, ↓reduceIte]
    cases h : usable tag ea i with
    | none => exact .inl rfl
    | some p => exact .inr (.inl ⟨p, rfl, rfl⟩)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (choice == fuseRight) = true
    · simp only [h2, ↓reduceIte]
      cases h : usable tag eb i with
      | none => exact .inl rfl
      | some p => exact .inr (.inr ⟨p, rfl, rfl⟩)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact .inl rfl

/-- Where the assembler chose no fusion, the difference is that of the two operands. -/
theorem fusedDiff_plain (fmt : FloatFormat) (ftz : Bool) (tag : Nat) (ea eb : Option Exact)
    (i : Nat) (a b : FVal) :
    fusedDiff fmt ftz tag 0 ea eb i a b =
      (if ftz then flush fmt a else a).sub (if ftz then flush fmt b else b) := by
  simp [fusedDiff, fuseLeft, fuseRight]

/-! ## Results within a relative bound

Some approximate instructions are bounded by a relative error and not in units in the last
place: "the maximum relative error over the entire positive finite floating-point range is
2^-23" (`sqrt.approx.f32`, 9.7.3.15). A result `r` is within the relative error `e` of the
exact value `y` if `|r - y| ≤ e * |y|`.

The exact value need not be rational: a square root is not, in general. So it is given by
its sign and by how a rational number that is not negative compares with its magnitude (a
cut); for a square root `rootCut`. The test itself is then on rationals:
`|r| / (1 + e) ≤ |y|` and, for `e < 1`, `|y| ≤ |r| / (1 - e)`.

The edges, as `withinUlps` has them:

* the bound is the same on both sides of a power of two, because it is measured against
  the exact value and not in a unit of the format;
* a zero is within the bound only if `e` is at least 1, and has the sign of the exact value;
* an infinity counts as the power of two above the largest number (`beyond`), as in
  `withinUlps`; it has the sign of the exact value;
* a NaN is not within the bound. -/

/-- A number `x`, not zero, is within the relative error `e` of the exact value whose sign is
`neg` and whose magnitude `cut` compares with: `cut p` is `compare p |y|`, for a rational
`p` that is not negative. -/
def closeRel (e : Rat) (neg : Bool) (cut : Rat → Ordering) (x : Rat) : Bool :=
  if decide (x < 0) == neg then
    cut (x.abs / (1 + e)) != .gt && (decide (1 ≤ e) || cut (x.abs / (1 - e)) != .lt)
  else decide (1 < e) && cut (x.abs / (e - 1)) != .gt

/-- `r` is within the relative error `e` of the exact value, which is not zero; its sign is
`neg`, and `cut` compares a rational that is not negative with its magnitude. -/
def withinRel (fmt : FloatFormat) (e : Rat) (neg : Bool) (cut : Rat → Ordering) : FVal → Bool
  | .nan      => false
  | .zero n   => n == neg && decide (1 ≤ e)
  | .finite x => closeRel e neg cut x
  | .inf n    => n == neg && closeRel e neg cut (if neg then -beyond fmt else beyond fmt)

/-- The cut of `√x`, for `x > 0`: a rational `p` that is not negative is below `√x` exactly
if `p * p` is below `x`. -/
def rootCut (x : Rat) (p : Rat) : Ordering :=
  if p * p < x then .lt else if p * p = x then .eq else .gt
/-! ## A bound from an exact value that is not a number

`withinUlps` measures from an exact value that is a number other than zero. A bound that
holds "across the full range of inputs" (`div.full`, 9.7.3.8) also has exact values that
are a zero or an infinity. -/

/-- `r` is within `k` units in the last place of the exact value `v`. For a number other
than zero as `withinUlps`. For a zero, a zero of either sign (the error is no distance
between numbers), or a number at most `k` units from zero, the unit at zero being the
distance between the numbers next to it, the smallest subnormal one. For an infinity, as
`withinUlps` from the power of two above the largest number with the sign of the
infinity, which is where `withinUlps` counts an infinity as a result. Nothing is within a
bound of a NaN. -/
def withinUlpsOf (fmt : FloatFormat) (k : Nat) : FVal → FVal → Bool
  | .finite q, r => withinUlps fmt k q r
  | .zero _, r =>
    match r with
    | .zero _   => true
    | .finite x => decide (x.abs ≤ k * pow2 (fmt.emin - fmt.manBits))
    | _         => false
  | .inf neg, r => withinUlps fmt k (if neg then -beyond fmt else beyond fmt) r
  | .nan, _ => false

/-- The same with `.ftz`: no result is below the smallest normal number. -/
def withinUlpsOfFtz (fmt : FloatFormat) (k : Nat) : FVal → FVal → Bool
  | .finite q, r => withinUlpsFtz fmt k q r
  | v, r => !isTiny fmt r && withinUlpsOf fmt k v r

/-! ## Results within some units of a rounded result

"The maximum ulp error is 2 ulp from correctly rounded result" (`ex2.approx.f32`, 9.7.3.21)
measures from a value of the format, the correctly rounded result, and not from the exact
value: `withinUlpsOfRounded` takes that value, which can also be a zero or an infinity. For
a number it is `withinUlps` (with `.ftz`, `withinUlpsFtz`) with the number as the exact
value, so the unit is the larger of the one at it and the one at the result; and the result
has the sign of the value, as the correctly rounded result of an exact value has. The other
edges:

* an infinity counts as the power of two above the largest number (`beyond`), with its
  sign, as in `withinUlps`; so it is within the bound of the numbers near that power of two,
  by the rule of every power of two, and they of it;
* a zero is within the bound of a zero of the same sign, and, without `.ftz`, so is a
  number of that sign at most `k` times the smallest subnormal number: the numbers within
  `k` units of the zero, whose unit is that of the lowest binade; with `.ftz` no such
  number is a result;
* a NaN is within the bound only of a NaN.

So every result has the sign of the value it is measured from: no number of the other
sign, and no zero of the other sign. (Floating-point `div` has a test of its own for a
reference that is a rounded value, for other edges.) -/

/-- `r` is within `k` units in the last place of `c`, a value already rounded to the format,
and has its sign; with `ftz` no result is below the smallest normal number. -/
def withinUlpsOfRounded (fmt : FloatFormat) (k : Nat) (ftz : Bool) : FVal → FVal → Bool
  | .nan, r      => r.isNaN
  | .finite c, r =>
    !r.isNaN && r.isNeg == decide (c < 0) &&
      if ftz then withinUlpsFtz fmt k c r else withinUlps fmt k c r
  | .inf neg, r  =>
    let q := if neg then -beyond fmt else beyond fmt
    !r.isNaN && r.isNeg == neg && if ftz then withinUlpsFtz fmt k q r else withinUlps fmt k q r
  | .zero neg, r =>
    match r with
    | .zero n   => n == neg
    | .finite x =>
      !ftz && decide (x < 0) == neg && decide (x.abs ≤ k * pow2 (fmt.emin - fmt.manBits))
    | _         => false

end Instructions

end PTX
