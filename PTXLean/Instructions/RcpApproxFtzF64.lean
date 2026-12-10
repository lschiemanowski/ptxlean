module

public import PTXLean.Instructions.Floats

/-!
# `rcp.approx.ftz.f64` (9.7.3.14)

```
rcp.approx.ftz.f64  d, a;
```

| Form | | How it was checked |
|---|---|---|
| `rcp.approx.ftz.f64 d, a` | defined, as a set of results (`allowed`): the table of the section and its NaN exactly, the low word of the result zero, and for a normal upper word any result of the right shape (`shaped`). The section gives no bound, so the model gives no error bound for this form | against an RTX 5090: every one of the 2^32 upper words, each with the low word `0x00000000` and `0xffffffff`, by hand (`scripts/probes/rcp-approx-ftz-f64-exhaustive.c`); `scripts/probes/rcp-approx-ftz-f64.py` on 130 upper words, each with six low words (four fixed, two of pseudo-random bits), and the kinds of operand below; the results of the cases in which the instruction runs and whose form is defined are recorded in `Tests/Instructions/RcpApproxFtzF64Vectors.lean` and checked there by the kernel, as membership in the allowed set (the guard cases are the probe's alone); random programs (`lake exe instrfuzz`), where the oracle is answered with the device's result |
| sources: registers of `.f64` or `.b64`, components of a `.v2` register of 64 bits, constants `0d` and decimal | defined | the probe, a component as the source also under a guard that holds and one that does not; random programs, without decimal constants (the fuzzer writes a floating-point constant as `0d` only) and without components (the fuzzer's vector register is `.v4 .b32`) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2 .f64`, each component starting with a value of its own, with a number, a NaN and an infinity as result |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it |
| the modifiers in another order than the syntax's, `.approx`, `.ftz`, `.f64`; `.approx` twice; `.pred` as a modifier | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section does not (`units/9.7.3.14.marks`). These spellings are not claimed by this line of the decoder: they go to the line of `rcp` (9.7.3.13), which says invalid to each |
| the name of a device function or of the kernel as the source; a single-precision constant (`0f`) | invalid (`STRICTER`) | `ptxas` accepts them; 6.4.4 and 4.5.2 do not (`units/9.7.3.14.marks`). This line of the decoder refuses them (`parse`: the source does not fit `.f64`). On the device the result is `+Inf` for `0f40000000`, `0f00000000`, `0f7f800000` and `0fc0400000` (the probe, `STRICT_CASES`; only the destination is read). That is consistent with the 32 bits extended with zeros (upper word `+0`), and with any placement that leaves a zero or subnormal upper word of sign `+` |
| `.ftz` twice; `.sat`; a rounding modifier; `.b64` or a second type; an integer constant; a special register as the source; an operand of another type | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`) |
| the bit bucket as destination | invalid | `ptxas` rejects it ("Result discard mode is not allowed"); it is narrower than the text here, and the model follows it |
| `rcp.approx.f64`, without `.ftz` | invalid | not a form of this section nor of 9.7.3.13; `ptxas` rejects it. The line of `rcp` decides it, as before |

**The decoder.** `rcp.approx.ftz.f64` has the opcode of `rcp` (9.7.3.13), whose line of the
decoder refused it as "not defined yet". The line of this section stands before it and
claims an `rcp` written with exactly the modifiers of the syntax, `.approx`, `.ftz`, `.f64`
in this order (`claims`); every other spelling of `rcp` goes on to the line of `rcp`, whose
verdict is unchanged. So the two sections are told apart by the modifiers alone: the sweep of
9.7.3.13 and that of 9.7.3.14 both agree with `ptxas` up to their marks on this tree.

**What the section fixes.** "Extract the most-significant 32 bits of `.f64` operand `a` in
1.11.20 IEEE floating-point format (i.e., ignore the least-significant 32 bits of `a`)",
compute the reciprocal of that value, "place the resulting 32-bits in 1.11.20 IEEE
floating-point format in the most-significant 32-bits of destination `d`, and zero the least
significant 32 mantissa bits". The semantics: `tmp = a[63:32]; d[63:32] = 1.0 / tmp;
d[31:0] = 0x00000000`. The 1.11.20 format of the upper word has a sign, the exponent field of
11 bits and 20 bits of mantissa, the upper 20 of the double; so the fields are read from the
64 bits (`sign`, `expField`, `manHigh`), and the low word (`lowWord`) of the operand plays no
part (`allowed_upper`). What "subnormal" means for the upper word alone: its exponent field
is zero and its 20 bits of mantissa are not. An operand whose upper word has a zero exponent
field and a mantissa only in the low word has a zero upper word; both give the infinity of
the sign, so the two readings agree on the result. In particular:

* a NaN upper word gives exactly `0x7fffffff00000000`: "Input NaNs map to a canonical NaN
  with encoding `0x7fffffff00000000`". The section gives the bits, so the model does too (not
  a NaN of the oracle's choice);
* the table: `-Inf` gives `-0.0`, `+Inf` gives `+0.0`; `-0.0` and a negative subnormal upper
  word give `-Inf`, `+0.0` and a positive subnormal one `+Inf` ("Subnormal inputs [...] are
  flushed to sign-preserving zero"). An upper word that is an infinity, with a low word that
  is not zero, is a NaN of double precision; the section looks at the upper word, and gives
  the zero;
* the low word of every result is zero (`lowWord_of_allowed`).

**What it does not fix**: how close the result is to `1 / tmp` for a normal upper word. The
section calls it "a fast, gross approximation" computed "using the most-significant 20 bits of
the mantissa", and gives no bound. What the spec leaves unspecified is an answer of the oracle,
and no bound is invented (as for `rsqrt.approx.f64`, `Rsqrt.lean`). So for a normal upper word
the result is any 64 bits of the right shape (`shaped`, `shaped_of_allowed`): the low word
zero, the sign of the operand (the sign of `1 / tmp`), and the upper word a normal number or
a zero of that sign, as "Subnormal [...] results are flushed to sign-preserving zero" leaves
it; not an infinity, not a NaN, not a subnormal number. `1 / tmp` is at most `2^1022` for a
normal `tmp`, so a result near it is finite. **So the model gives a proof about a kernel no
error bound for `rcp.approx.ftz.f64`**: a proof that needs one should use `rcp.rn.f64` or
`div.rn.f64`, whose results the model gives exactly.

**What that admits** (the review's case, not accepted as a finding: the decision stands). For
`a = 0x3ff0000000000000` (`+1`) the model allows `0x7fefffff00000000`, about `1.8 * 10^308`, as
the reciprocal: it has the sign, the low word zero, and a normal upper word, which is all the
section fixes for a normal operand. It is admitted because the section gives no error bound,
only "a fast, gross approximation", and the model invents none. The device gives
`0x3ff0000000000000` for it (the probe). A proof about a kernel that uses this instruction gets
no numerical bound on its result from the model.

**What an RTX 5090 does**, as an observation that is not part of the model
(`scripts/probes/rcp-approx-ftz-f64-exhaustive.c`, every one of the 2^32 upper words, each
with the low word `0x00000000` and `0xffffffff`, the module assembled by `ptxas -O0`, run by
hand on 2026-12-10): every result is allowed; the two results of an upper word (with the low
word `0x00000000` and `0xffffffff`) are equal, and `scripts/probes/rcp-approx-ftz-f64.py` gives
the same result for six low words of each of its 130 upper words (`0`, `1`, `0x80000000`,
`0xffffffff` and two of pseudo-random bits); other low words are not compared; the
low word of every result is zero; every NaN result is `0x7fffffff00000000`; the table holds,
also for `0x7ff00000ffffffff` (`+0`) and `0x00000000ffffffff` (`+Inf`). For a normal upper
word the result is a zero of its sign exactly where `|tmp| > 2^1022` (4,194,302 upper words),
where `1 / tmp` is below `2^-1022`; `tmp = ±2^1022` gives `±2^-1022`. Every other result is
within one unit of the 20-bit mantissa at `1 / tmp` (at most 0.9886 units), and its relative
error at most `0.9704 * 2^-20`. The model does not have that function: another device may
have another. Allowing a zero only where `|tmp| > 2^1022` (the device's behaviour), or giving a
bound, would be a change of `shaped` alone, the allowed set of a normal upper word: it would
take results away for normal upper words only, and the table, the NaN and the low word would
stay as they are. (Decided by the merger of the unit: the text says "gross approximation" and
gives no bound, and "subnormal results are flushed" speaks of the result the instruction
computed, not of the exact value; so a zero of the sign is allowed for every normal upper word.)

**What the random programs show.** The harness of the fuzzer answers the oracle as the device
does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result of every
`rcp.approx` that runs, the model is run with that log as the answers, and a result the model
does not allow stops the comparison. So random programs with `rcp.approx.ftz.f64` show that
each result the device computed there is one the model allows, and that the registers and the
memory agree at the end of the program.

**Versions and targets.** "`rcp.approx.ftz.f64` introduced in PTX ISA version 2.1."
"`rcp.approx.ftz.f64` requires `sm_20` or higher." So the form names `feature`, PTX 2.1 and
`sm_20` (`Instructions/Features.lean`), besides `.f64`. `ptxas` of CUDA 13.2 has neither a
version nor a target that low: it takes the instruction on every pair of
`scripts/probes/gating.py` whose version has the target, and the bounds are from the text
alone (`Tests/Instructions/RcpApproxFtzF64.lean`).

The instruction always asks the oracle, also where one result is allowed. A statement about a
program with it is a statement about every allowed result.

`rsqrt.approx.ftz.f64` (9.7.3.17) is the twin of this section, with `1.0 / sqrt(tmp)`; it is
not defined here.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/RcpApproxFtzF64.lean` and, for the probes in the
section of `rcp`, in `Tests/Instructions/Rcp.lean`) and by the sweep (`scripts/sweep.py`).

-/

@[expose] public section

namespace PTX

namespace Instructions

namespace RcpApproxFtzF64

/-- `rcp.approx.ftz.f64 dst, a`. -/
structure Form where
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The modifiers of the section, in the order of its syntax. -/
def spelling : List String := ["approx", "ftz", "f64"]

/-- The line of the decoder for this section claims an `rcp` with exactly the modifiers of
its syntax. Every other `rcp` is left to the line of `rcp` (9.7.3.13), which says what it
said before: another order of these modifiers, one of them twice, `.approx.f64` without
`.ftz` are invalid there. -/
def claims (i : LInstr) : Bool := i.opcode == "rcp" && i.mods == spelling

/-- The operands can be read and written as `.f64`. -/
def Form.typed (f : Form) : Bool := Sem.canWrite .f64 f.dst && Sem.canRead .f64 f.a

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. A component of a
vector register as destination is defined without a guard. Under a guard it is not: where the
guard does not hold the device writes the first component into the second
(`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  if i.mods != spelling then invalid "rcp.approx.ftz.f64: the modifiers are .approx, .ftz, .f64"
  else
    match i.operands.mapM atom? with
    | some [dst, a] =>
      if !(isRegister dst && Sem.canWrite .f64 dst && isValue a && Sem.canRead .f64 a) then
        invalid "rcp: an operand does not fit the type"
      else if i.guarded && !Sem.guardSafe dst then
        unsupported "rcp: a guarded write to a component of a vector register"
      else .ok ⟨dst, a⟩
    | _ => invalid "rcp: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of the instruction: "`rcp.approx.ftz.f64` introduced in PTX ISA version
2.1", "requires `sm_20` or higher". -/
def feature : Feature := ⟨"rcp.approx.ftz.f64"⟩

/-- What the form needs to be available: `.f64`, and the instruction's own feature. -/
def features (_ : Form) : List Feature := DataType.f64.feature?.toList ++ [feature]

/-! ## The fields of a word

The section reads the upper 32 bits of the operand "in 1.11.20 IEEE floating-point format":
a sign, an exponent field of 11 bits, a mantissa of 20 bits. They are the sign, the exponent
field and the upper 20 bits of the mantissa of the double, so the fields are taken from the
64 bits directly. -/

/-- The sign bit. -/
def sign (w : BitVec 64) : Nat := w.toNat / 2 ^ 63

/-- The exponent field, 11 bits. -/
def expField (w : BitVec 64) : Nat := w.toNat / 2 ^ 52 % 2 ^ 11

/-- The mantissa of the upper word: the upper 20 bits of the mantissa of the double. -/
def manHigh (w : BitVec 64) : Nat := w.toNat / 2 ^ 32 % 2 ^ 20

/-- The low word, the 32 bits the section ignores in the operand and zeroes in the result. -/
def lowWord (w : BitVec 64) : Nat := w.toNat % 2 ^ 32

/-- The NaN the section gives for a NaN: "Input NaNs map to a canonical NaN with encoding
`0x7fffffff00000000`." -/
def canonicalNaN : Nat := 0x7fffffff00000000

/-- The zero of a sign, as 64 bits. -/
def zeroOf (s : Nat) : Nat := s * 0x8000000000000000

/-- The infinity of a sign, as 64 bits. -/
def infOf (s : Nat) : Nat := s * 0x8000000000000000 + 0x7ff0000000000000

/-- **A result of the right shape** for a normal upper word of the sign `s`: the low word is
zero, the sign is `s`, and the upper word is a normal number or a zero (a subnormal result is
flushed to the zero of its sign); not an infinity, not a NaN. -/
def shaped (s : Nat) (r : BitVec 64) : Bool :=
  lowWord r == 0 && sign r == s && expField r != 2047 && (expField r != 0 || manHigh r == 0)

/-- **The results the section allows** for the bits `a` of the operand, as 64 bits `r`. Only
the upper word of `a` counts:

* a NaN (exponent all ones, mantissa not zero): exactly `0x7fffffff00000000`;
* an infinity (exponent all ones, mantissa zero): the zero of its sign;
* a zero or a subnormal number (exponent zero): flushed to the zero of its sign, whose
  reciprocal is the infinity of that sign;
* a normal number: a result of the right shape (`shaped`), which the oracle picks; the
  section gives no bound on its distance from `1 / a`, and the model gives none. -/
def allowed (a r : BitVec 64) : Bool :=
  let s := sign a
  if expField a == 2047 then
    if manHigh a != 0 then r.toNat == canonicalNaN else r.toNat == zeroOf s
  else if expField a == 0 then r.toNat == infOf s
  else shaped s r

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
  unfold allowed at h
  split at h
  · split at h
    · rw [lowWord, beq_iff_eq.mp h]; decide
    · rw [lowWord, beq_iff_eq.mp h, zeroOf]; omega
  · split at h
    · rw [lowWord, beq_iff_eq.mp h, infOf]; omega
    · simp only [shaped, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1.1

/-- **For a normal upper word the result has its sign**, and is not an infinity or a NaN. -/
theorem shaped_of_allowed {a r : BitVec 64} (he : expField a ≠ 2047) (h0 : expField a ≠ 0)
    (h : allowed a r = true) : shaped (sign a) r = true := by
  unfold allowed at h
  simp only [beq_iff_eq, he, h0, ite_false] at h
  exact h

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `rcp.approx.ftz.f64` does.** The oracle is asked for the bits; if its answer is one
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

end RcpApproxFtzF64

end Instructions

end PTX
