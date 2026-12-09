module

public import PTXLean.Instructions.Floats

/-!
# `testp` (9.7.3.1)

```
testp.op.type  p, a;  // result is .pred

.op   = { .finite, .infinite, .number, .notanumber, .normal, .subnormal };
.type = { .f32, .f64 };
```

"testp tests common properties of floating-point numbers and returns a predicate value of 1
if True and 0 if False." The result is exact: a function of the bits of `a` (`test`), with
nothing to round and nothing for the oracle to choose.

| Form | | Checked |
|---|---|---|
| `testp.op.f32 p, a` and `testp.op.f64 p, a`, each of the six tests, without a guard: twelve forms | defined | the device: every one of the 2^32 single-precision operands and 4,128,768 double-precision ones through each test (`scripts/probes/testp-exhaustive.c`); the probe with each form on 65 values of its type from registers; random programs |
| sources: registers of the type or of the bit-size type of its size, components of vector registers, constants (`0f` for `.f32`, `0d` for both, decimal for both) | defined | the probe, for each of the twelve forms; random programs (not decimal constants) |
| any of them under a guard, also one that is the destination itself (`@p testp.op.t p, a`) | **not defined** (`unsupported`): `ptxas` drops the guard, and the device writes the result of the test also where the guard does not hold (`docs/deviations.md`, D22) | the probe, 384 guarded cases: where the guard holds (192) as the section says; where it does not (192) the result of the test, which differs from the value `p` had in 144 and coincides with it in 48; a guarded `setp` beside each as a control, which keeps its guard |
| the bit bucket, or a register that is not a predicate, as destination; the pair `p\|q`; an integer constant, `WARP_SZ`, a register of another type (`.u32`, `.s32`, the other float type, `.f16`, `.b128`), a predicate, a special register, a variable or an address as the source; a whole vector register; `.ftz`, `.sat`, a rounding modifier, a vector modifier, another type, a test twice, two tests, no type | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`) |
| no test (`testp.f32 p, a`); the type before the test (`testp.f32.finite`); a single-precision constant (`0f`) with `.f64`; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not (`units/9.7.3.1.marks`). What the device gives for the first and the third is recorded by the probe |

Every form of the section is defined without a guard, and refused by name under one (D22).
The destination is a predicate register, which has no components, so the guarded write to a
component of a vector register (`docs/deviations.md`, D1) does not arise.

**How the six tests are read.** On the value the encoding stands for (`FloatFormat.decode`),
and in terms of the fields of the encoding, `E` the exponent field and `M` the fraction
field (`Op.onFields`):

* `.finite`, "not infinite or NaN": `E` is not all ones;
* `.infinite`, "positive or negative infinity": `E` all ones and `M` zero;
* `.number`, "not NaN": not `E` all ones with `M` not zero;
* `.notanumber`, NaN: `E` all ones and `M` not zero, quiet or signalling, of either sign;
* `.subnormal`, "a subnormal number (not NaN, not infinity)": `E` zero and `M` not zero, a
  value that is not zero and below the smallest normal number in magnitude (`isTiny`, which
  `.ftz` flushes; `Floats.lean`);
* `.normal`, "a normal number (not NaN, not infinity)": finite and not subnormal. "As a
  special case, positive and negative zero are considered normal numbers": a zero is
  normal, so `.normal` is `E` not all ones and not (`E` zero and `M` not zero).

The words in brackets, "(not NaN, not infinity)", are read as a reminder of what a normal or
a subnormal number is not, and not as a further condition: no NaN and no infinity is a normal
or a subnormal number in IEEE 754 either. Every encoding is then exactly one of a normal
number (the zeros among them), a subnormal number, an infinity and a NaN. The device confirms
this reading on every single-precision operand (below).

**The laws** of the six tests (of the forms without a guard, the only ones defined), proved for every format with an exponent field
(`Op.onFields`, for `0 < top`) and for the operands of `testp` (`test_number`, ...):
`.number` is the negation of `.notanumber` (`number_eq_not_notanumber`); `.finite` holds
exactly when `.normal` or `.subnormal` does (`finite_eq_normal_or_subnormal`); no encoding is
both normal and subnormal (`not_normal_and_subnormal`); `.number` holds exactly when
`.finite` or `.infinite` does (`number_eq_finite_or_infinite`); no encoding is both finite
and infinite (`not_finite_and_infinite`); and of `.normal`, `.subnormal`, `.infinite` and
`.notanumber` exactly one holds (`exactly_one`). Tied to the value, for a format with the
infinities and NaNs of IEEE 754 (proved): `.notanumber` holds exactly for the encodings of a
NaN (`notanumber_iff_isNaN`), and `.infinite` exactly for those of an infinity
(`infinite_iff`). That `.subnormal` is `isTiny` of the value and `.normal` a finite value that
is not, is checked by the kernel on eighteen single-precision and sixteen double-precision
edges (`Tests/Instructions/Testp.lean`), not proved.

**The operands.** `a` is a register of the type, or of the bit-size type of its size (5.2.1:
`.b32` for `.f32`, `.b64` for `.f64`), a component of a vector register of such a type, or a
constant of the type: `0f` for `.f32`, `0d` for either, and a decimal number for either; a
double is rounded to nearest for `.f32`, and a NaN stays a NaN (`Const.toBits?`, the core's).
So `testp.infinite.f32 p, 1e40` holds, and `testp.normal.f32 p, 0d0000000000000001` holds (the
smallest subnormal double is `+0` as a single). `p` is a predicate register: not the bit
bucket, which `ptxas` refuses ("Result discard mode is not allowed for instruction 'testp'"),
and the syntax has `p` and no `_`. It is written as `setp` writes a predicate (`Sem.write
.pred`).

**Guards.** By 9.3 an instruction whose guard does not hold is not executed, and the core
would skip it. The device does not: `ptxas` leaves the guard of `testp` out of the code it
makes, and `@g testp.notanumber.f32 p, a` with `g` false sets `p` to whether `a` is a NaN; so
does `@p testp.notanumber.f32 p, a` with `p` false (D22, at `-O0` and `-O3`). Whether a guard
holds is not known when the module is decoded, so every guarded `testp` is refused by name
(`unsupported`), after everything that makes it invalid.

**The modifiers** stand in the order of the syntax: the test, then the type, each once.

**Where this follows the spec, and `ptxas` takes more**: `testp.f32 p, a` and `testp.f64 p, a`
without a test; the type before the test (`testp.f32.finite`); a single-precision constant
(`0f`) as the source of `testp.f64`, which the device does not read as the number it stands
for (`testp.infinite.f64 p, 0f7f800000` is false and `testp.subnormal.f64` of it true): its
results agree with the 32 bits extended with zeros, a subnormal double or zero, but any other
subnormal double would give the same six results, so which encoding the device reads is not
established; and the
name of a device function or of the kernel as the source. Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`, and those the sweep tries are marks of it
(`units/9.7.3.1.marks`). Without a test the device leaves `%p` as it was, false or true
(`no_test` in `scripts/probes/testp.py`).

**Where this follows `ptxas`, which is narrower than the text of the section**: nowhere this
unit found. A special register is not a source, which the spec says itself: special
registers are "accessed through mov or cvt instructions" (chapter 10); `ptxas` refuses it
("Special register argument not allowed").

**What the device ran.** On an RTX 5090 with the module assembled by `ptxas -O0` for
`sm_120`, compared with the section as read in Python or C from the value, not with the
model:

* `scripts/probes/testp-exhaustive.c`, built and run by the probe: each of the six tests,
  without a guard, on every one of the 2^32 single-precision encodings, and on 4,128,768 double-precision ones
  (each sign and each of the 2,048 exponent fields, with 1,008 fraction fields: 0, 1, 2,
  2^50, 2^51 - 1, 2^51, 2^51 + 1, 2^52 - 1 and 1,000 pseudo-random ones). Each result is
  compared with the section applied to the class the host's `fpclassify` gives the value
  (NaN, infinity, zero, subnormal, normal), not to the fields of the encoding. No result
  differs: 16,777,214 NaNs, 2 infinities, 2 zeros, 16,777,214 subnormal and 4,261,412,864
  normal single-precision operands; 2,014, 2, 2, 2,014 and 4,124,736 double-precision ones.
* `scripts/probes/testp.py`, 2,364 cases: each of the twelve forms on 65 values of its type
  from a register (both zeros, the smallest and the largest subnormal and normal number of
  either sign, 1 and -1, both infinities, quiet NaNs with three payloads of either sign,
  signalling NaNs with three positive and two negative payloads, twenty values of any bits, ten subnormal numbers and ten
  NaNs at random); on twelve values from a register of the bit-size type and from components
  of vector registers (`.x` and `.y` of `.v2 .f32`, `.z` and `.w` of `.v4 .f32`, `.y` of
  `.v2 .b32`; `.x` and `.y` of `.v2 .f64`, `.y` of `.v2 .b64`), the other components holding a
  value for which the test gives the other result; on constants, for `.f32` fourteen `0f`,
  seventeen `0d` (doubles that round to `+0`, to the smallest and the largest subnormal
  number, to the smallest normal and the largest number, to infinity at a tie, and a
  signalling NaN), eleven decimal ones (`1e40`, `1e-45`, `1e-50`, `-0.0`, ...) and two
  constant expressions (`(1.0 + 1.0)`, `(1e30 * 1e30)`), for `.f64` fourteen `0d`, six decimal
  ones and the same two expressions; under eight guards each, four that hold and four that
  do not (D22); the two examples of the section with the names they have there
  (`testp.notanumber.f32 isnan, f0`, `testp.infinite.f64 p, X`); `0f` with `.f64` (five
  constants, each test); and `testp` without a test (24 values, `%p` false and true before).
  The destination holds the complement of the result before each case, so that a write shows,
  except where it is its own guard: there it holds what the guard asks (true for `@p`, false
  for `@!p`), and in 48 of the 2,094 executed cases of defined forms (18 under `@p` with the
  result true, 30 under `@!p` with the result false) a missing write would not show.
  Every case without a guard, and the 192 with a guard that holds, give what the section says;
  the 192 with a guard that does not hold give the result of the test (D22): 144 differ from
  the value `p` had, 48 coincide with it. Beside each case a `setp` under the same guard is a
  control: it is set exactly where the guard holds, in all 384 guarded cases; `0f` with `.f64` gives
  results that agree with the 32 bits extended with zeros; without a test, `%p` keeps its
  value, false or true. Before it
  runs, the probe checks that its values tell each test from each other test.
* `scripts/probes/testp-vectors.py` writes what the device gives for the cases whose form the
  model defines (no guard, no `STRICTER` form) into `Tests/Instructions/TestpVectors.lean`:
  1,176 rows, a source and the result, against which the model's `test` is checked by the
  kernel, the constants read with `Const.toBits?`.

**Random programs** are those of `lake exe instrfuzz` (`genTestp`): each of the six tests
with `.f32` and `.f64`, the source a register of the type or of the bit-size type, a component
of the `.v4 .b32` register (`.f32`), or a constant (`0f` and `0d` for `.f32`, `0d` for
`.f64`; no decimal constant), and no guard (D22). The manifest (`units/9.7.3.1.unit`) has a
pattern for each. They compare the predicate registers at the end of a program, where a later
instruction may have written them again.

**Versions and targets.** "Introduced in PTX ISA version 2.0", "Requires `sm_20` or
higher": each form names the feature `testp` (`Instructions/Features.lean`, from PTX 2.0 on
`sm_20` and later) and its type; `.f64` is a type from PTX 1.0 on `sm_13` and later
(`typeAvailability`). Both from the spec only: the `ptxas` at hand takes no target below
`sm_75` and no version before 6.3 with the targets it takes (`Instructions/Features.lean`),
so the boundary cannot be asked. The sweep asks PTX 9.2 and `sm_120`.

The model is of a module assembled with `ptxas -O0` (`docs/design.md`, 9.1).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Testp

/-- The tests (`.op`). -/
inductive Op where
  | finite | infinite | number | notanumber | normal | subnormal
deriving DecidableEq, Repr

def opNames : List (String × Op) :=
  [("finite", .finite), ("infinite", .infinite), ("number", .number),
   ("notanumber", .notanumber), ("normal", .normal), ("subnormal", .subnormal)]

/-- The types of `testp` (`.type`). -/
def types : List DataType := [.f32, .f64]

/-- `testp.op.t p, a`. -/
structure Form where
  op : Op
  t  : DataType
  p  : LAtom
  a  : LAtom
deriving DecidableEq, Repr

/-- The type is one of the instruction's, the destination can be written as a predicate and
the source read with the type. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && Sem.canWrite .pred f.p && Sem.canRead f.t f.a

/-- The destination: a predicate register. Not the bit bucket: `ptxas` refuses it ("Result
discard mode is not allowed for instruction 'testp'"), and the syntax has `p`. -/
def isDest : LAtom → Bool
  | .reg r none => r.type == ⟨.pred, 1⟩
  | _           => false

/-- Which form an instruction is. Everything that makes an instruction invalid is tested
before the guard, which makes it not defined (`docs/deviations.md`, D22). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let ops := i.mods.filterMap (opNames.lookup ·)
  let rest := i.mods.filter fun m => (opNames.lookup m).isNone
  match ops, rest with
  | [], _ =>
    invalid "testp: a test is required: .finite, .infinite, .number, .notanumber, .normal or \
      .subnormal"
  | _ :: _ :: _, _ => invalid "testp: more than one test"
  | [op], [name] =>
    match DataType.ofName? name with
    | none   => invalid "testp: not a type"
    | some t =>
      if !types.contains t then invalid "testp: a type the instruction does not have"
      else if i.mods.getLast? != some name then
        invalid "testp: the modifiers are not in the order of the syntax: .op, then .type"
      else
        match i.operands with
        | [.atom p, .atom a] =>
          if !isDest p then invalid "testp: the destination is not a predicate register"
          else if !(isValue a && Sem.canRead t a) then
            invalid "testp: the source is not a register or a constant of the type"
          else if i.guarded then
            unsupported "testp: under a guard; ptxas drops the guard, and the device writes \
              the result also where the guard does not hold (docs/deviations.md, D22)"
          else .ok ⟨op, t, p, a⟩
        | _ => invalid "testp: a destination and one source are expected"
  | [_], _ => invalid "testp: one type is expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Introduced in PTX ISA version 2.0", "requires `sm_20` or higher". -/
def feature : Feature := ⟨"testp"⟩

/-- What the form needs to be available: its type, and `testp`. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-! ## What a test says

Each test is a function of the fields of the encoding: `E` the exponent field, `M` the
fraction field, and `top` the exponent field of the infinities and NaNs (all ones). -/

/-- The test on the fields of an encoding. -/
def Op.onFields (op : Op) (top E M : Nat) : Bool :=
  match op with
  | .finite     => E != top
  | .infinite   => E == top && M == 0
  | .number     => !(E == top && M != 0)
  | .notanumber => E == top && M != 0
  | .normal     => E != top && !(E == 0 && M != 0)
  | .subnormal  => E == 0 && M != 0

/-- The test on the encoding `c` of the format. -/
def Op.holds (op : Op) (fmt : FloatFormat) (c : Nat) : Bool :=
  op.onFields (2 ^ fmt.expBits - 1) (fmt.expField c) (fmt.manField c)

/-- The test on the bits of an operand of type `t`. -/
def test (op : Op) (t : DataType) (x : BitVec t.width) : Bool :=
  match formatOf t with
  | some fmt => op.holds fmt x.toNat
  | none     => false

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  Sem.write .pred f.p (BitVec.ofBool (test f.op f.t x))
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## The laws of the six tests

For any format whose exponent field is not empty (`0 < top`), and so for `.f32` and `.f64`.
-/

section Fields

variable {top E M : Nat}

/-- `.number` is the negation of `.notanumber`. -/
theorem number_eq_not_notanumber : Op.number.onFields top E M = !Op.notanumber.onFields top E M := by
  unfold Op.onFields
  cases ha : (E == top) <;> cases hb : (E == 0) <;> cases hm : (M == 0) <;>
    simp only [bne, *] <;> (try decide) <;>
    (simp only [beq_iff_eq] at ha hb; omega)

/-- `.finite` holds exactly where `.normal` or `.subnormal` does. -/
theorem finite_eq_normal_or_subnormal (h : 0 < top) :
    Op.finite.onFields top E M = (Op.normal.onFields top E M || Op.subnormal.onFields top E M) := by
  unfold Op.onFields
  cases ha : (E == top) <;> cases hb : (E == 0) <;> cases hm : (M == 0) <;>
    simp only [bne, *] <;> (try decide) <;>
    (simp only [beq_iff_eq] at ha hb; omega)

/-- No encoding is both normal and subnormal. -/
theorem not_normal_and_subnormal :
    (Op.normal.onFields top E M && Op.subnormal.onFields top E M) = false := by
  unfold Op.onFields
  cases ha : (E == top) <;> cases hb : (E == 0) <;> cases hm : (M == 0) <;>
    simp only [bne, *] <;> (try decide) <;>
    (simp only [beq_iff_eq] at ha hb; omega)

/-- `.number` holds exactly where `.finite` or `.infinite` does. -/
theorem number_eq_finite_or_infinite :
    Op.number.onFields top E M = (Op.finite.onFields top E M || Op.infinite.onFields top E M) := by
  unfold Op.onFields
  cases ha : (E == top) <;> cases hb : (E == 0) <;> cases hm : (M == 0) <;>
    simp only [bne, *] <;> (try decide) <;>
    (simp only [beq_iff_eq] at ha hb; omega)

/-- No encoding is both finite and infinite. -/
theorem not_finite_and_infinite :
    (Op.finite.onFields top E M && Op.infinite.onFields top E M) = false := by
  unfold Op.onFields
  cases ha : (E == top) <;> cases hb : (E == 0) <;> cases hm : (M == 0) <;>
    simp only [bne, *] <;> (try decide) <;>
    (simp only [beq_iff_eq] at ha hb; omega)

/-- Every encoding is exactly one of a normal number (zeros among them), a subnormal number,
an infinity and a NaN. -/
theorem exactly_one (h : 0 < top) :
    ([Op.normal, .subnormal, .infinite, .notanumber].filter (·.onFields top E M)).length = 1 := by
  unfold Op.onFields
  cases ha : (E == top) <;> cases hb : (E == 0) <;> cases hm : (M == 0) <;>
    simp only [bne, *] <;> (try decide) <;>
    (simp only [beq_iff_eq] at ha hb; omega)

end Fields

/-- The types of `testp` have a format, and an exponent field that is not empty (8 and 11
bits). -/
theorem formatOf_of_types {t : DataType} (ht : types.contains t = true) :
    ∃ fmt, formatOf t = some fmt ∧ 0 < 2 ^ fmt.expBits - 1 := by
  simp only [types, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at ht
  rcases ht with rfl | rfl <;> exact ⟨_, rfl, by decide⟩

section Bits

variable {t : DataType} (ht : types.contains t = true) (x : BitVec t.width)
include ht

/-- The laws for an operand of `testp`. -/
theorem test_number : test .number t x = !test .notanumber t x := by
  obtain ⟨fmt, hf, _⟩ := formatOf_of_types ht
  simp only [test, hf, Op.holds]; exact number_eq_not_notanumber

theorem test_finite : test .finite t x = (test .normal t x || test .subnormal t x) := by
  obtain ⟨fmt, hf, hpos⟩ := formatOf_of_types ht
  simp only [test, hf, Op.holds]; exact finite_eq_normal_or_subnormal hpos

theorem test_normal_subnormal : (test .normal t x && test .subnormal t x) = false := by
  obtain ⟨fmt, hf, _⟩ := formatOf_of_types ht
  simp only [test, hf, Op.holds]; exact not_normal_and_subnormal

theorem test_number_finite : test .number t x = (test .finite t x || test .infinite t x) := by
  obtain ⟨fmt, hf, _⟩ := formatOf_of_types ht
  simp only [test, hf, Op.holds]; exact number_eq_finite_or_infinite

theorem test_finite_infinite : (test .finite t x && test .infinite t x) = false := by
  obtain ⟨fmt, hf, _⟩ := formatOf_of_types ht
  simp only [test, hf, Op.holds]; exact not_finite_and_infinite

theorem test_exactly_one :
    ([Op.normal, .subnormal, .infinite, .notanumber].filter (test · t x)).length = 1 := by
  obtain ⟨fmt, hf, hpos⟩ := formatOf_of_types ht
  simp only [test, hf, Op.holds]; exact exactly_one hpos

end Bits

/-! ## The tests and the value of the encoding

The tests are of the encoding; this is what they say of the value it stands for
(`FloatFormat.decode`), in a format with infinities and NaNs as IEEE 754 has them. -/

section Value

variable {fmt : FloatFormat} (hs : fmt.specials = .ieee) (c : Nat)
include hs

/-- `.notanumber` holds exactly for the encodings of NaN. -/
theorem notanumber_iff_isNaN : Op.notanumber.holds fmt c = (fmt.decodeNat c).isNaN := by
  unfold Op.holds Op.onFields FloatFormat.decodeNat FloatFormat.decodeFields
  rw [hs]
  dsimp only
  split
  · rename_i h1
    split
    · rename_i h2; simp [h1, h2, FVal.isNaN]
    · rename_i h2; simp [h1, h2, FVal.isNaN]
  · rename_i h1
    split <;> simp [h1, FVal.isNaN]

/-- `.infinite` holds exactly for the encodings of an infinity. -/
theorem infinite_iff : Op.infinite.holds fmt c = true ↔ ∃ n, fmt.decodeNat c = .inf n := by
  unfold Op.holds Op.onFields FloatFormat.decodeNat FloatFormat.decodeFields
  rw [hs]
  dsimp only
  split
  · rename_i h1
    split
    · rename_i h2; simp [h1, h2]
    · rename_i h2; simp [h1, h2]
  · rename_i h1
    split <;> simp [h1]

end Value

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `testp` does.** If the source reads as `x` and the destination can be written, the
program has one behaviour: the destination is set to the test of `x`, nothing else changes,
and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hp : Interp.Writes d id .pred f.p s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id .pred f.p (BitVec.ofBool (test f.op f.t x)) s)) := by
  obtain ⟨op, t, p, a⟩ := f
  replace ha : Interp.Reads d id t a s x := ha
  replace hp : Interp.Writes d id .pred p s := hp
  show Interp.Behaves d id ((Sem.read t a).bind fun x =>
    (Sem.write .pred p (BitVec.ofBool (test op t x))).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind]
  exact (hp.behaves_bind _ _ _).mpr (Interp.behaves_pure _ _)

end Laws

end Testp

end Instructions

end PTX
