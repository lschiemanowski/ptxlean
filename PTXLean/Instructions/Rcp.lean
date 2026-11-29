module

public import PTXLean.Instructions.Floats

/-!
# `rcp` (9.7.3.13)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `rcp.approx{.ftz}.f32`; `rcp.rnd{.ftz}.f32` and `rcp.rnd.f64` with the four rounding modes; the source is a register, a component of a vector register or a constant | `rcp.approx.ftz.f64` (9.7.3.14), which is an instruction of its own; a component of a vector register as destination |

**With a rounding modifier** `rcp` is the reciprocal "with IEEE 754 compliant rounding":
the exact `1 / a` on the value the encoding stands for (`FVal.div`), rounded once in the
mode the instruction names. That is `value`, a function of the operand. If it is a NaN,
the oracle chooses which (`Instructions/Floats.lean`).

**`rcp.approx.f32`** "implements a fast approximation to reciprocal. The maximum ulp error
is 1 across the full range of inputs." The spec gives a bound and not a result, so the
instruction has a set of results, `allowed`, and the oracle chooses one of them:

* for a NaN, a NaN; for an infinity, the zero of its sign; for a zero, the infinity of its
  sign (the table of the spec);
* for any other operand, a result within one unit in the last place of the exact `1 / a`
  (`withinUlps`, which says what that means at a power of two, at zero and at infinity).

The instruction always asks the oracle, also where one result is allowed. A statement
about a program with `rcp.approx` is a statement about every allowed result.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal
operand is a zero, so its reciprocal is an infinity. A rounded result is flushed as for
`fma` (`roundFtz`). An approximate result is not subnormal, and is a zero where a
subnormal number would be allowed (`withinUlpsFtz`).

What an RTX 5090 does (`scripts/probes/rcp-exhaustive.c`, all 2^32 operands, with and
without `.ftz`): every result is allowed; about 87 of 100 are the correctly rounded
reciprocal, the others its neighbour above or below. The model does not have that
function: another device may have another.

Each form names what it needs beyond its type: `rcp.rnd.f32` "requires `sm_20` or
higher", and so does `rcp.f64` with `.rz`, `.rm` or `.rp`; `rcp.rn.f64` needs what `.f64`
needs, and `rcp.approx.f32` is "supported on all target architectures".

Follows `ptxas` where it is narrower than the text of the spec: a special register is not
a source, and the bit bucket is not a destination. Stricter than `ptxas`, which accepts
`.approx` twice and `.ftz` with `rcp.rnd.f64`. One of `.approx` and a rounding modifier
is required (PTX 1.4 and later).

A component of a vector register as destination is not defined, because writes to a
component by other instructions do not always do on the device what the spec says
(`docs/deviations.md`, D1 and D2), and this one was not compared with it.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Rcp.lean`); `allowed` and `value` against an
RTX 5090 (`Tests/Instructions/RcpGpu.lean`), and the device against the set of allowed
results for every operand (`scripts/probes/rcp-exhaustive.c`); the program on random
programs (`lake exe instrfuzz`), where the oracle is answered with what the device
computed.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Rcp

/-- How the result is determined: rounded in a mode, or approximate. -/
inductive Mode where
  | rounded (rnd : RoundingMode)
  | approx
deriving DecidableEq, Repr

/-- `rcp.rnd.t dst, a` or `rcp.approx.t dst, a`, with `.ftz` if set. -/
structure Form where
  mode : Mode
  ftz  : Bool
  t    : DataType
  dst  : LAtom
  a    : LAtom
deriving DecidableEq, Repr

def roundings : List (String × RoundingMode) :=
  [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

def types : List DataType := [.f32, .f64]

/-- The modifiers of `rcp` that are not a rounding mode or a type. -/
def flags : List String := ["approx", "ftz"]

/-- The operands of the form can be read and written with its type, which is one that is
defined; the approximate form is single precision. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (f.mode != .approx || f.t == .f32) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  let names := i.mods.filter fun m => (roundings.lookup m).isNone && !flags.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "rcp: a modifier twice"
  else if rnds.length > 1 then invalid "rcp: more than one rounding modifier"
  else if has "approx" == !rnds.isEmpty then
    invalid "rcp: one of .approx and a rounding modifier is required"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "rcp: not a type"
      | some t =>
        if !types.contains t then invalid "rcp: a type the instruction does not have"
        -- `rcp.rnd.f64` has no `.ftz`, and the approximate double-precision reciprocal
        -- is `rcp.approx.ftz.f64`.
        else if t == .f64 && has "ftz" != has "approx" then
          invalid "rcp: .ftz goes with .approx for double precision, and with nothing else"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "rcp: an operand does not fit the type"
        else if t == .f64 && has "approx" then unsupported "rcp.approx.ftz.f64"
        else if !Sem.guardSafe dst then
          unsupported "rcp: a component of a vector register as destination"
        else
          match rnds with
          | [rnd] => .ok ⟨.rounded rnd, has "ftz", t, dst, a⟩
          | _     => .ok ⟨.approx, has "ftz", t, dst, a⟩
    | _, _ => invalid "rcp: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `rcp.f32` with a rounding modifier: "`rcp.rnd.f32` requires `sm_20` or
higher". -/
def roundedFeature : Feature := ⟨"rcp.f32 with a rounding modifier"⟩

/-- The feature of `rcp.f64` rounded in another mode than to nearest:
"`rcp.{rz,rm,rp}.f64` requires `sm_20` or higher". -/
def directedFeature : Feature := ⟨"rcp.f64 with .rz, .rm or .rp"⟩

/-- What the form needs to be available: its type, and for a rounded form what the spec
says of its rounding. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    match f.mode with
    | .approx      => []
    | .rounded rnd =>
      if f.t == .f32 then [roundedFeature]
      else if rnd != .rn then [directedFeature]
      else []

/-- What `rcp` with a rounding modifier gives for a value: the exact reciprocal, rounded
once; with `ftz` the input and the result flushed. -/
def valueOf (fmt : FloatFormat) (rnd : RoundingMode) (ftz : Bool) (a : FVal) : FVal :=
  roundFtz fmt rnd ftz ((FVal.finite 1).div (if ftz then flush fmt a else a))

/-- The results `rcp.approx` may give for a value: a NaN for a NaN, the zero of its sign
for an infinity, the infinity of its sign for a zero, and otherwise a result within one
unit in the last place of the exact reciprocal. With `ftz` the input is flushed, and a
result is not subnormal. -/
def allowed (fmt : FloatFormat) (ftz : Bool) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan      => r.isNaN
  | .inf neg  => r == .zero neg
  | .zero neg => r == .inf neg
  | .finite x => if ftz then withinUlpsFtz fmt 1 (1 / x) r else withinUlps fmt 1 (1 / x) r

/-- The value of a rounded form for the bits of its operand; a NaN stands for whichever
NaN the oracle chooses. -/
def value (f : Form) (rnd : RoundingMode) (a : BitVec f.t.width) : FVal :=
  match formatOf f.t with
  | some fmt => valueOf fmt rnd f.ftz (fmt.decode a)
  | none     => .nan

/-- The results the approximate form may give for the bits of its operand. -/
def allows (f : Form) (a : BitVec f.t.width) (r : FVal) : Bool :=
  match formatOf f.t with
  | some fmt => allowed fmt f.ftz (fmt.decode a) r
  | none     => false

/-- Write the result for an operand: the value of a rounded form, or for the approximate
form a result the oracle chooses among those allowed. -/
def result (f : Form) (a : BitVec f.t.width) : Prog Eff Unit :=
  match f.mode with
  | .rounded rnd => writeFloat f.t f.dst (value f rnd a)
  | .approx      => writeAmong f.t f.dst (allows f a)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (result f a).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

A rounded form behaves like the other rounded instructions: the destination is set to the
encoding of `value`, or for a NaN to the answer of the oracle. The approximate form always
asks: the destination is set to the answer, if `allows` allows it, and an answer that is
not allowed is no behaviour. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What a rounded `rcp` does, for a result that is not a NaN.** If the source reads as
`x`, the destination can be written, and the value has the encoding `n`, the program has
one behaviour: the destination is set to `n`, nothing else changes, and control goes on. -/
theorem behaves_exec_rounded {s : Exec} (f : Form) {rnd : RoundingMode} {fmt : FloatFormat}
    {x : BitVec f.t.width} {n : Nat} (hm : f.mode = .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f rnd x ≠ .nan)
    (hn : fmt.encode? (value f rnd x) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [hm]
  rw [behaves_writeFloat_bind hf hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What a rounded `rcp` does, for a NaN.** The oracle is asked for the bits; if its
answer is a NaN of the type, the destination is set to it, the answer is used up, and
control goes on. -/
theorem behaves_exec_rounded_nan {s s' : Exec} (f : Form) {rnd : RoundingMode}
    {fmt : FloatFormat} {x bits : BitVec f.t.width} (hm : f.mode = .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f rnd x = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [hm]
  simp only
  rw [hv, behaves_writeFloat_nan_bind hf hask hnan hw]
  exact Interp.behaves_pure _ _

/-- **What `rcp.approx` does.** The oracle is asked for the bits; if its answer is one of
the results allowed for the operand, the program has one behaviour: the destination is
set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_approx {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hm : f.mode = .approx) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x (fmt.decode bits) = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [hm]
  simp only
  rw [behaves_writeAmong_bind hf hask hok hw]
  exact Interp.behaves_pure _ _

/-- An answer of the oracle that is not allowed for the operand is no behaviour of
`rcp.approx`. -/
theorem not_behaves_exec_approx {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hm : f.mode = .approx) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x (fmt.decode bits) = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [hm]
  exact not_behaves_writeAmong_bind hf hask hok _ out

end Laws

end Rcp

end Instructions

end PTX
