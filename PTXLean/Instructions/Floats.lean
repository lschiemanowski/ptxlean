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
* **A NaN as result** is asked of the oracle: `writeFloat`. What is asked is that the
  answer is a NaN (`admitted_writeFloat_nan`); a result that is not a NaN asks nothing
  (`admitted_writeFloat_of_ne_nan`).
* **The laws of `writeFloat`**, for the laws of the instructions: what follows the write
  of a result that is not a NaN behaves as it does from the state with the destination
  set to the encoding (`behaves_writeFloat_bind`); for a NaN, from the state with the
  destination set to the answer of the oracle, if the answer is a NaN
  (`behaves_writeFloat_nan_bind`), and an answer that is not a NaN is no behaviour
  (`not_behaves_writeFloat_nan_bind`).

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

end Laws

end Instructions

end PTX
