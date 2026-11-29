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
  first source if it holds one, 2 for the second. The choice is fixed for the launch.

So an addition is fused only where a product reaches it, and the fused result is that of
a multiply-add: the exact product plus the other operand, rounded once. -/

/-- The mark of an exact product: the width of the type and whether the instruction has
`.ftz`. An addition uses a product only with its own mark: `ptxas` fuses a `mul` and an
`add` of one type that both have `.ftz` or both have not. -/
def fusionTag (t : DataType) (ftz : Bool) : Nat := 2 * t.width + ftz.toNat

/-- The choices of the assembler at an addition without a rounding modifier. -/
def fuseLeft : Nat := 1
def fuseRight : Nat := 2

/-- The exact value an addition uses for an operand, if the operand holds one with the
mark of the addition. -/
def usable (tag : Nat) (e : Option Exact) : Option FVal := (e.filter (·.tag == tag)).map (·.value)

/-- The exact sum an addition without a rounding modifier rounds. With the choice to fuse
on a side, and that operand holding an exact product, it is the product plus the other
operand, the sum of a multiply-add. Otherwise it is the sum of the two operands. With
`ftz` the operands are flushed; an exact product is used as it is. -/
def fusedSum (fmt : FloatFormat) (ftz : Bool) (tag choice : Nat) (ea eb : Option Exact)
    (a b : FVal) : FVal :=
  let input (v : FVal) : FVal := if ftz then flush fmt v else v
  if choice == fuseLeft then
    match usable tag ea with
    | some p => p.add (input b)
    | none   => (input a).add (input b)
  else if choice == fuseRight then
    match usable tag eb with
    | some p => (input a).add p
    | none   => (input a).add (input b)
  else (input a).add (input b)

/-- **The sum is one of three**: that of the two operands, or the exact product of the
first operand plus the second, or the first plus the exact product of the second. One
multiply-add uses one product. -/
theorem fusedSum_cases (fmt : FloatFormat) (ftz : Bool) (tag choice : Nat)
    (ea eb : Option Exact) (a b : FVal) :
    let input (v : FVal) : FVal := if ftz then flush fmt v else v
    fusedSum fmt ftz tag choice ea eb a b = (input a).add (input b) ∨
    (∃ p, usable tag ea = some p ∧ fusedSum fmt ftz tag choice ea eb a b = p.add (input b)) ∨
    (∃ p, usable tag eb = some p ∧ fusedSum fmt ftz tag choice ea eb a b = (input a).add p) := by
  intro input
  unfold fusedSum
  by_cases h1 : (choice == fuseLeft) = true
  · simp only [h1, ↓reduceIte]
    cases h : usable tag ea with
    | none => exact .inl rfl
    | some p => exact .inr (.inl ⟨p, rfl, rfl⟩)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (choice == fuseRight) = true
    · simp only [h2, ↓reduceIte]
      cases h : usable tag eb with
      | none => exact .inl rfl
      | some p => exact .inr (.inr ⟨p, rfl, rfl⟩)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact .inl rfl

/-- Where the assembler chose no fusion, or no operand holds a product, the sum is that
of the two operands. -/
theorem fusedSum_plain (fmt : FloatFormat) (ftz : Bool) (tag : Nat) (ea eb : Option Exact)
    (a b : FVal) :
    fusedSum fmt ftz tag 0 ea eb a b =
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

end Instructions

end PTX
