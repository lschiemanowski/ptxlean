module

public import PTXLean.Instructions.RcpApproxFtzF64

/-!
# `rsqrt.approx.ftz.f64` (9.7.3.17)

```
rsqrt.approx.ftz.f64  d, a;
```

| Form | | How it was checked |
|---|---|---|
| `rsqrt.approx.ftz.f64 d, a` | defined, as a set of results (`allowed`): the table of the section and its NaN exactly, the low word of the result zero, a NaN with the low word zero for `-Inf` and for a negative normal upper word, and for a positive normal upper word any positive normal number with the low word zero (`shaped`). The section gives no bound, so the model gives no error bound for this form | against an RTX 5090: every one of the 2^32 upper words, each with the low word `0x00000000` and `0xffffffff`, by hand (`scripts/probes/rsqrt-approx-ftz-f64-exhaustive.c`); `scripts/probes/rsqrt-approx-ftz-f64.py` on 142 upper words, each with six low words (four fixed, two of pseudo-random bits), and the kinds of operand below; the results of the cases in which the instruction runs and whose form is defined are recorded in `Tests/Instructions/RsqrtApproxFtzF64Vectors.lean` and checked there by the kernel, as membership in the allowed set (the guard cases are the probe's alone); random programs (`lake exe instrfuzz`), where the oracle is answered with the device's result |
| sources: registers of `.f64` or `.b64`, components of a `.v2` register of 64 bits, constants `0d` and decimal | defined | the probe, a component as the source also under a guard that holds and one that does not; random programs, without decimal constants (the fuzzer writes a floating-point constant as `0d` only) and without components (the fuzzer's vector register is `.v4 .b32`) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2 .f64`, each component starting with a value of its own, with a number, a NaN and an infinity as result |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`, by `parse` of this file): where the guard does not hold the device writes the first component into the second (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it |
| the modifiers in another order than the syntax's, `.approx`, `.ftz`, `.f64`; `.approx` twice; `.pred` as a modifier | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section does not (`units/9.7.3.17.marks`). These spellings are not claimed by this line of the decoder: they go to the line of `rsqrt` (9.7.3.16, `Rsqrt.parse`), which says invalid to each, as it did before |
| the name of a device function or of the kernel as the source; a single-precision constant (`0f`) | invalid (`STRICTER`) | `ptxas` accepts them; 6.4.4 and 4.5.2 do not (`units/9.7.3.17.marks`). This line of the decoder refuses them (`parse` of this file: the source does not fit `.f64`). The device gives `+Inf` for each `0f` constant tried, also for `0fc0400000` (the probe, `STRICT_CASES`, which reads the result only): consistent with the 32 bits extended with zeros, which give the upper word `+0`, but not a proof of it; any placement that leaves a zero or subnormal upper word gives the same |
| `.ftz` twice; `.sat`; a rounding modifier; `.b64` or a second type; an integer constant; a special register as the source; an operand of another type | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`); `.ftz` twice, a rounding modifier and a second type go to the line of `rsqrt`, the others are refused by `parse` of this file |
| the bit bucket as destination | invalid | `ptxas` rejects it ("Result discard mode is not allowed"); it is narrower than the text here, and the model follows it |
| `rsqrt.approx.f64`, without `.ftz` | defined by 9.7.3.16 | not a form of this section; the line of `rsqrt` decides it, as before |

**The decoder.** `rsqrt.approx.ftz.f64` has the opcode of `rsqrt` (9.7.3.16), whose line of
the decoder refused it as "not defined yet". The line of this section stands before it and
claims an `rsqrt` written with exactly the modifiers of the syntax, `.approx`, `.ftz`, `.f64`
in this order (`claims`); every other spelling of `rsqrt` goes on to the line of `rsqrt`, whose
verdict is unchanged (`Rsqrt.lean` is not changed). So the two sections are told apart by the
modifiers alone: `rsqrt.approx.f64` and `rsqrt.approx{.ftz}.f32` are 9.7.3.16's, and
`rsqrt.approx.ftz.f64` is this one's. Every spelling that reached the "not defined yet" of
`Rsqrt.parse` is exactly this one: another order, a modifier twice or a further modifier is
invalid there before that test.

**What the section fixes.** "Compute a double-precision (.f64) approximation of the square
root reciprocal of a value. The least significant 32 bits of the double-precision (.f64)
destination d are all zeros." The semantics: `tmp = a[63:32]; // upper word of a, 1.11.20
format`, `d[63:32] = 1.0 / sqrt(tmp); d[31:0] = 0x00000000`. So only the upper word of the
operand counts (`allowed_upper`), read in the 1.11.20 format: the fields are those of
9.7.3.14, taken from the 64 bits (`RcpApproxFtzF64.sign`, `expField`, `manHigh`, `lowWord`,
used here unchanged). In particular:

* a NaN upper word gives exactly `0x7fffffff00000000`: "Input NaNs map to a canonical NaN
  with encoding `0x7fffffff00000000`". The section gives the bits, so the model does too;
* the table: `+Inf` gives `+0.0`; `-0.0` and a negative subnormal upper word give `-Inf`,
  `+0.0` and a positive subnormal one `+Inf` ("Subnormal inputs [...] are flushed to
  sign-preserving zero"); `-Inf` gives a NaN;
* the low word of every result is zero (`lowWord_of_allowed`).

**The input is the upper word, also for the NaN.** An operand can be a NaN as an `.f64` while
its upper word is not: `a = 0x7ff00000ffffffff` has the exponent all ones and a mantissa in
the low word only, so its upper word `tmp = 0x7ff00000` is `+Inf`. Two readings: (a) the
block's, `tmp = a[63:32]; // upper word of a, 1.11.20 format`, with the table and the
sentence on input NaNs read on `tmp`: `+Inf` gives `+0.0`; (b) "Input NaNs map to a canonical
NaN" read on the whole operand: `0x7fffffff00000000`. The model takes (a): the block defines
the input, and the table is of `tmp`. 9.7.3.14 says the same in words, "ignore the
least-significant 32 bits of a". The device gives `+0` (`0x0`) for it, and for every low word
the probe tried with the upper word `0x7ff00000` (`scripts/probes/rsqrt-approx-ftz-f64.py`, whose
reference asserts `+0` for this operand; recorded in `Tests/Instructions/RsqrtApproxFtzF64Vectors.lean`,
as a register and as a `0d` constant); likewise `0xfff00000ffffffff` gives the NaN of `-Inf` and
`0x00000000ffffffff`, a subnormal `.f64` whose upper word is `+0`, gives `+Inf`.

**What it leaves open, and how the model settles it** (proposed by the implementer, decided by
the merger of the unit on 2026-12-10):

1. *A negative normal upper word.* The table has no row for it. The semantics give
   `1.0 / sqrt(tmp)` of a negative number, which has no real value; IEEE 754 gives a NaN for the
   square root of a negative number, the table gives a NaN for `-Inf`, and `rsqrt.approx.f64`
   (9.7.3.16, `Rsqrt.allowed`) gives a NaN for a negative normal number. So the model gives a
   NaN (`nanLow`): that is the model's reading of the semantics block, for a case the table
   does not have. (9.7.3.16 gives a NaN for a negative subnormal number too; here the table
   flushes it to `-0.0` and gives `-Inf`.)
2. *The bits of that NaN, and of the NaN of `-Inf`.* "Input NaNs map to a canonical NaN" speaks
   of NaN operands; for a NaN made from a number or from `-Inf` the section gives no bits. As
   everywhere in the group where the spec does not fix the encoding of a NaN, the result is any
   NaN the oracle picks; the low word is zero, as for every result ("the least significant 32
   bits [...] are all zeros"). So `nanLow`: the exponent all ones, the 20 bits of mantissa of
   the upper word not all zero, the low word zero, either sign.
3. *Subnormal results.* For a normal `tmp`, `1 / sqrt(tmp)` lies between `2^-512` and `2^511`
   (`tmp` between `2^-1022` and below `2^1024`): no exact result is subnormal, and none is near
   the subnormal numbers. So "results are flushed" has nothing to act on here: what is flushed
   is the subnormal inputs, which become a zero and give an infinity. So for a positive normal upper word the model
   allows a positive normal number (`shaped`), and not a zero: unlike 9.7.3.14, where `1 / tmp`
   is below `2^-1022` for `|tmp| > 2^1022` and a zero of the sign is of the right shape.

**What it does not fix**: how close the result is to `1 / sqrt(tmp)` for a positive normal
upper word. The section says "a double-precision (.f64) approximation", and "a fast
approximation" in its notes, and gives no bound. What the spec leaves unspecified is an answer
of the oracle, and no bound is invented (as for `rsqrt.approx.f64`, `Rsqrt.lean`, and for
`rcp.approx.ftz.f64`, `RcpApproxFtzF64.lean`). So for a positive normal upper word the result
is any 64 bits of the right shape (`shaped`, `shaped_of_allowed`): the low word zero, the sign
plus, and the upper word a normal number; not a zero, not an infinity, not a NaN, not a
subnormal number. **So the model gives a proof about a kernel no error bound for
`rsqrt.approx.ftz.f64`**: a proof that needs one should use `sqrt.rn.f64` with `rcp.rn.f64` or
`div.rn.f64`, whose results the model gives exactly.

**What that admits.** For `a = 0x4010000000000000` (`+4`) the model allows
`0x7fefffff00000000`, about `1.8 * 10^308`, as the reciprocal square root, and as well
`0x0010000000000000`, `2^-1022`: each has the sign plus, the low word zero, and a normal upper
word, which is all the section fixes for a positive normal operand. It is admitted because the
section gives no error bound, only "a fast approximation", and the model invents none. The
device gives `0x3fe0000000000000`, `0.5`, for it (the probe). A proof about a kernel that uses
this instruction gets no numerical bound on its result from the model.

**Where this section and 9.7.3.14 differ**, line by line:

* *Description.* 9.7.3.14: "a fast, gross approximation to the reciprocal", computed "using
  the most-significant 20 bits of the mantissa of operand a", the result placed "in 1.11.20
  IEEE floating-point format in the most-significant 32-bits of destination d", and "zero the
  least significant 32 mantissa bits". This section: "a double-precision (.f64) approximation
  of the square root reciprocal of a value", and "the least significant 32 bits of [...] d are
  all zeros". It does not say that the operand's low word is ignored, nor in which format the
  result is placed; its semantics block says both (`tmp = a[63:32]`, `d[63:32] = ...`,
  `d[31:0] = 0`), as that of 9.7.3.14 does. The model reads both the same way.
* *Semantics.* `1.0 / sqrt(tmp)` for `1.0 / tmp`.
* *Notes.* "a fast approximation" for "a fast, gross approximation". The table is headed
  "Input" and "Result" here, "Input a[63:32]" and "Result d[63:32]" there; the semantics say
  `tmp = a[63:32]`, so the model reads the table on the upper word in both. The rows: `-Inf`
  gives a NaN here and `-0.0` there; `-subnormal` and `-0.0` give `-Inf` in both, `+0.0` and
  `+subnormal` `+Inf`, `+Inf` gives `+0.0`, a NaN a NaN. The two sentences on the canonical NaN
  and on flushing are the same.
* *What the model makes of them.* A negative normal upper word gives a NaN here and a negative
  result there; the NaN of `-Inf` and of a negative number is any NaN with the low word zero
  (the section gives no bits for it); a positive normal upper word gives a positive normal
  number, not a zero (point 3 above), where 9.7.3.14 allows the zero of the sign.
* *Versions and targets.* PTX ISA 4.0 here, 2.1 there; `sm_20` in both.
* *Example.* `rsqrt.approx.ftz.f64 xi,x;`, the same operands.

**What an RTX 5090 does**, as an observation that is not part of the model
(`scripts/probes/rsqrt-approx-ftz-f64-exhaustive.c`, every one of the 2^32 upper words, each
with the low word `0x00000000` and `0xffffffff`, the module assembled by `ptxas -O0`, run by
hand on 2026-12-10): every result is allowed; the two results of an upper word (with the low
word `0x00000000` and `0xffffffff`) are equal, and `scripts/probes/rsqrt-approx-ftz-f64.py`
gives the same result for six low words of each of its 142 upper words (`0`, `1`,
`0x80000000`, `0xffffffff` and two of pseudo-random bits); other low words are not compared;
the low word of every result is zero; every NaN result is `0x7fffffff00000000`, also that of
`-Inf` and of each of the 2,145,386,496 negative normal upper words; the table holds, also for
`0x7ff00000ffffffff` (`+0`), `0xfff00000ffffffff` (the NaN) and `0x00000000ffffffff` (`+Inf`).
Each of the 2,145,386,496 positive normal upper words gives a positive normal number, none a
zero. Of these, 1,023 (the powers of four) give `1 / sqrt(tmp)` exactly, 2,144,271,426 a result
within one unit of the 20-bit mantissa at `1 / sqrt(tmp)` and 1,115,070 one beyond (at most
1.0628 units); the largest relative error is `0.9750 * 2^-20` (the errors computed in the
host's `long double`). The model does not have that function: another device may have
another. Fixing the NaN of a negative operand at `0x7fffffff00000000`, or giving a bound,
would be a change of `nanLow` or of `shaped` alone: it would take results away for those upper
words only, and the table, the NaN of a NaN and the low word would stay as they are.

**What the random programs show.** The harness of the fuzzer answers the oracle as the device
does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result of every
`rsqrt` that runs, the model is run with that log as the answers, and a result the model does
not allow stops the comparison. So random programs with `rsqrt.approx.ftz.f64` show that each
result the device computed there is one the model allows, and that the registers and the
memory agree at the end of the program.

**Versions and targets.** "`rsqrt.approx.ftz.f64` introduced in PTX ISA version 4.0."
"`rsqrt.approx.ftz.f64` requires `sm_20` or higher." So the form names `feature`, PTX 4.0 and
`sm_20` (`Instructions/Features.lean`), besides `.f64`. `ptxas` of CUDA 13.2 has neither a
version nor a target that low: it takes the instruction on every pair of
`scripts/probes/gating.py` whose version has the target, and the bounds are from the text
alone (`Tests/Instructions/RsqrtApproxFtzF64.lean`).

The instruction always asks the oracle, also where one result is allowed. A statement about a
program with it is a statement about every allowed result.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/RsqrtApproxFtzF64.lean` and, for the probes in
the section of `rsqrt`, in `Tests/Instructions/Rsqrt.lean`) and by the sweep
(`scripts/sweep.py`), that of 9.7.3.16 as well as this section's.

-/

@[expose] public section

namespace PTX

namespace Instructions

namespace RsqrtApproxFtzF64

open RcpApproxFtzF64 (sign expField manHigh lowWord canonicalNaN infOf)

/-- `rsqrt.approx.ftz.f64 dst, a`. -/
structure Form where
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The modifiers of the section, in the order of its syntax. -/
def spelling : List String := ["approx", "ftz", "f64"]

/-- The line of the decoder for this section claims an `rsqrt` with exactly the modifiers of
its syntax. Every other `rsqrt` is left to the line of `rsqrt` (9.7.3.16), which says what it
said before: another order of these modifiers, one of them twice, or a further modifier are
invalid there, and `rsqrt.approx.f64` is its own form. -/
def claims (i : LInstr) : Bool := i.opcode == "rsqrt" && i.mods == spelling

/-- The operands can be read and written as `.f64`. -/
def Form.typed (f : Form) : Bool := Sem.canWrite .f64 f.dst && Sem.canRead .f64 f.a

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. A component of a
vector register as destination is defined without a guard. Under a guard it is not: where the
guard does not hold the device writes the first component into the second
(`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  if i.mods != spelling then invalid "rsqrt.approx.ftz.f64: the modifiers are .approx, .ftz, .f64"
  else
    match i.operands.mapM atom? with
    | some [dst, a] =>
      if !(isRegister dst && Sem.canWrite .f64 dst && isValue a && Sem.canRead .f64 a) then
        invalid "rsqrt: an operand does not fit the type"
      else if i.guarded && !Sem.guardSafe dst then
        unsupported "rsqrt: a guarded write to a component of a vector register"
      else .ok ⟨dst, a⟩
    | _ => invalid "rsqrt: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of the instruction: "`rsqrt.approx.ftz.f64` introduced in PTX ISA version
4.0", "requires `sm_20` or higher". -/
def feature : Feature := ⟨"rsqrt.approx.ftz.f64"⟩

/-- What the form needs to be available: `.f64`, and the instruction's own feature. -/
def features (_ : Form) : List Feature := DataType.f64.feature?.toList ++ [feature]

/-- **A NaN with the low word zero**: the exponent field all ones, the 20 bits of mantissa of
the upper word not all zero, the low word zero, either sign. What `-Inf` and a negative normal
upper word give; the section does not give its bits. -/
def nanLow (r : BitVec 64) : Bool := lowWord r == 0 && expField r == 2047 && manHigh r != 0

/-- **A result of the right shape** for a positive normal upper word: the low word is zero,
the sign plus, and the upper word a normal number; not a zero (no exact result is near the
subnormal numbers, so none is flushed), not an infinity, not a NaN. -/
def shaped (r : BitVec 64) : Bool :=
  lowWord r == 0 && sign r == 0 && expField r != 2047 && expField r != 0

/-- **The results the section allows** for the bits `a` of the operand, as 64 bits `r`. Only
the upper word of `a` counts:

* a NaN (exponent all ones, mantissa not zero): exactly `0x7fffffff00000000`;
* `+Inf`: `+0`; `-Inf`: a NaN with the low word zero (`nanLow`);
* a zero or a subnormal number (exponent zero): flushed to the zero of its sign, whose
  reciprocal square root is the infinity of that sign;
* a negative normal number: a NaN with the low word zero (`nanLow`);
* a positive normal number: a result of the right shape (`shaped`), which the oracle picks; the
  section gives no bound on its distance from `1 / sqrt(a)`, and the model gives none. -/
def allowed (a r : BitVec 64) : Bool :=
  if expField a == 2047 then
    if manHigh a != 0 then r.toNat == canonicalNaN
    else if sign a == 0 then r.toNat == 0 else nanLow r
  else if expField a == 0 then r.toNat == infOf (sign a)
  else if sign a == 0 then shaped r else nanLow r

/-- Write the result for the bits of the operand: one the oracle chooses among those
allowed. -/
def result (f : Form) (a : BitVec DataType.f64.width) : Prog Eff Unit :=
  (Sem.choose (.bits DataType.f64.width) fun r => allowed a r = true).bind fun r =>
    Sem.write .f64 f.dst r

def exec (f : Form) : Prog Eff Control :=
  (Sem.read .f64 f.a).bind fun a => (result f a).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What the definition says, as laws -/

/-- **Only the upper word counts**: two operands with the same upper word allow the same
results. -/
theorem allowed_upper {a b : BitVec 64} (h : a.toNat / 2 ^ 32 = b.toNat / 2 ^ 32)
    (r : BitVec 64) : allowed a r = allowed b r := by
  have hs : sign a = sign b := by
    unfold sign
    rw [show (2 : Nat) ^ 63 = 2 ^ 32 * 2 ^ 31 by rfl, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, h]
  have he : expField a = expField b := by
    unfold expField
    rw [show (2 : Nat) ^ 52 = 2 ^ 32 * 2 ^ 20 by rfl, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, h]
  have hm : manHigh a = manHigh b := by unfold manHigh; rw [h]
  unfold allowed
  rw [hs, he, hm]

/-- **The low word of every result is zero.** -/
theorem lowWord_of_allowed {a r : BitVec 64} (h : allowed a r = true) : lowWord r = 0 := by
  have hn : nanLow r = true → lowWord r = 0 := fun h => by
    simp only [nanLow, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  unfold allowed at h
  split at h
  · split at h
    · rw [lowWord, beq_iff_eq.mp h]; decide
    · split at h
      · rw [lowWord, beq_iff_eq.mp h]
      · exact hn h
  · split at h
    · rw [lowWord, beq_iff_eq.mp h, infOf]; omega
    · split at h
      · simp only [shaped, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.1.1
      · exact hn h

/-- **For a positive normal upper word the result is a positive normal number**, with the low
word zero. -/
theorem shaped_of_allowed {a r : BitVec 64} (he : expField a ≠ 2047) (h0 : expField a ≠ 0)
    (hs : sign a = 0) (h : allowed a r = true) : shaped r = true := by
  unfold allowed at h
  simp only [beq_iff_eq, he, h0, hs, ite_false, ite_true] at h
  exact h

/-- **For a negative normal upper word the result is a NaN** with the low word zero. -/
theorem nanLow_of_allowed {a r : BitVec 64} (he : expField a ≠ 2047) (h0 : expField a ≠ 0)
    (hs : sign a ≠ 0) (h : allowed a r = true) : nanLow r = true := by
  unfold allowed at h
  simp only [beq_iff_eq, he, h0, hs, ite_false] at h
  exact h

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `rsqrt.approx.ftz.f64` does.** The oracle is asked for the bits; if its answer is one
of the results allowed for the operand, the program has one behaviour: the destination is set
to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec {s s' : Exec} (f : Form) {x bits : BitVec DataType.f64.width}
    (ha : Interp.Reads d id .f64 f.a s x) (hw : Interp.Writes d id .f64 f.dst s)
    (hask : Interp.ask (.bits DataType.f64.width) s = .ok (bits, s')) (hok : allowed x bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id .f64 f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [Prog.bind_assoc, Interp.behaves_choose_bind hask hok, (hw.of_ask hask).behaves_bind]
  exact Interp.behaves_pure _ _

/-- An answer of the oracle that is not allowed for the operand is no behaviour. -/
theorem not_behaves_exec {s s' : Exec} (f : Form) {x bits : BitVec DataType.f64.width}
    (ha : Interp.Reads d id .f64 f.a s x) (hask : Interp.ask (.bits DataType.f64.width) s = .ok (bits, s'))
    (hok : allowed x bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [Prog.bind_assoc]
  exact Interp.not_behaves_choose_bind hask (by simp [hok]) _ out

end Laws

end RsqrtApproxFtzF64

end Instructions

end PTX
