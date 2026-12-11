module

public import PTXLean.Instructions.Fma
public import PTXLean.Instructions.Mixed

/-!
# `fma`, mixed precision (9.7.5.3)

```
fma{.rnd}{.sat}.cdtype.abtype  d, a, b, c;
fma{.rnd}.dtype.atype.btype.ctype d, a, b, c;

.abtype = { .f16, .bf16 };
.cdtype = { .f32 };
.atype  = { .f16x2, .bf16x2 };
.btype  = .ctype = .dtype = { .f32x2 };
.rnd    = { .rn, .rz, .rm, .rp };
```

| Form | | How it was checked |
|---|---|---|
| `fma.rnd{.sat}.f32.f16` and `.f32.bf16`: sixteen forms, each rounding modifier with `.sat` and without (`Form`; PTX 8.6, `sm_100`) | defined | against an RTX 5090, with the module assembled by `ptxas -O0`: each form on the same 270 (`.f16`) or 288 (`.bf16`) triples of operands (`scripts/probes/fma-mixed.py`, 4,892 cases in all, run by the gate; with `ptxas -O3` the same, run by hand on 2026-12-11 with exit status 0, which the logs of the gate do not hold), the results recorded in `Tests/Instructions/FmaMixedResults.lean` and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `a` and `b`: registers of `.f16` or `.b16` (`.f16`), of `.b16` (`.bf16`), or components of vector registers of these; `c`: a register of `.f32` or `.b32`, a component, a constant (`0f`, `0d`, decimal) | defined | the probe, for six forms; random programs |
| a component of a vector register as destination, without a guard and without `.sat` | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4` register, for four forms (`fma.rn.f32.f16`, `fma.rp.f32.f16`, `fma.rm.f32.bf16`, `fma.rn.f32.bf16`; the other two of its six, `fma.rz.sat.f32.f16` and `fma.rp.sat.f32.bf16`, are the cases of D2); random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for both 16-bit types |
| `fma.rnd.sat.f32.f16` and `.f32.bf16` with a component of a vector register as destination, without a guard | **refused** (`unsupported`): the device does not clamp there, not even a NaN (D2) | the probe records it: above 1, below 0, `-0`, an infinity and a NaN, to `.x` and `.y` of a `.v2` and `.z` and `.w` of a `.v4` register, for both 16-bit types |
| `fma.rnd.f32x2.f16x2.f32x2.f32x2` and `.f32x2.bf16x2.f32x2.f32x2`: eight forms (PTX 9.4, `sm_107f`) | **refused** (`unsupported`): the section does not say what the elements of `b` are (below) | from the spec only: the `ptxas` of CUDA 13.2 does not know them, and the RTX 5090 is `sm_120`, of another family |
| no rounding modifier | invalid | the notes say "Rounding modifiers (no default)", and `ptxas` requires one ("Rounding modifier required for instruction 'fma'"); the braces of `{.rnd}` in the syntax are looser than that (`SPEC` in `units/9.7.5.3.marks`). The packed forms likewise, from the spec only |
| `.ftz`, `.relu`, `.oob`, `.satfinite`, `.cc`; `.sat` with a packed type; other lists of types; a rounding modifier twice; two rounding modifiers | invalid | `ptxas` rejects each that it knows (the forms on `.f32`; a rounding modifier twice: "Multiple rounding modifiers specified"); the others from the syntax. `.sat` twice `ptxas` takes: it is below (`STRICTER`) |
| the modifiers in another order than the syntax's: a rounding modifier after `.sat` or after a type, `.sat` after a type | invalid (`STRICTER`) | `ptxas` accepts them (`units/9.7.5.3.marks`). The example of the section, `fma.rz.sat.f32.f16`, has the order of the syntax, so `.sat` is taken before the types only |
| `.sat` twice; `.pred` as a modifier; the name of a device function or of the kernel as `c` or as a factor | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not (`units/9.7.5.3.marks`) |
| a `.bf16` operand in an `.f16` register | invalid | the spec: data of `.bf16` is held in a `.b16` register (5.2.3); `ptxas` rejects it too |
| a constant as `a` or `b`, a special register as a source, the bit bucket as destination | invalid | `ptxas` rejects each; it is narrower there than the text of the spec, and the model follows it |

**The value.** "Converts input operands `a`, `b` and `c` to `.cdtype`", and
`d = convert(a) * convert(b) + c`; "`fma.f32.{f16/bf16}` computes the product of `a` and
`b` to infinite precision and then adds `c` to this product, again in infinite precision.
The resulting value is then rounded to single precision using the rounding mode specified
by `.rnd`." `a` and `b` are half-precision numbers, or with `.bf16` numbers of 8 bits of
exponent and 7 of fraction (5.2.3); `c` and `d` are single precision. Every number of the
two 16-bit formats is a single-precision number, so the conversion changes no value
(`Instructions/Mixed.lean`), and the instruction is the single-precision `fma` of the
values of the three operands: the exact `a * b + c`, with the rules of IEEE 754 for zeros,
infinities and invalid operations (zero times infinity is a NaN whatever `c` is), rounded
once in the mode the instruction names (`Fma.valueOf` with `.binary32` and without `.ftz`;
"By default, subnormal numbers are supported", and the section has no `.ftz`). With `.sat`
the result is clamped to `[0, 1]`, with `+0` for a NaN and for `-0` ("`fma.sat` clamps the
result to [0.0, 1.0]. NaN results are flushed to +0.0f"). The program reads the three
operands, takes the value, and writes it; if the value is a NaN, the oracle chooses which.
On the RTX 5090 it is always `0x7fffffff`: 596 results of the probe where the section gives a
NaN, and 24 more in the cases of D2, where the section gives a number (620 in all). With `.sat` there is no
NaN result, and nothing is asked.

The product of two `.f16` numbers has at most 22 significant bits and lies between `2^-48`
and `2^32`, so it is a single-precision number: for `.f16` the instruction rounds the sum of
two singles once. The product of two `.bf16` numbers can leave the range of single
precision on either side; there the fused result is not what a rounded product would give,
and the probe has such triples (a product above the largest single brought back by `c`, a
product below the smallest subnormal single beside `c`).

**A rounding modifier is required.** The syntax writes `{.rnd}`, and the notes say
"Rounding modifiers(no default)": the section gives no rounding for a form without one,
and `ptxas` rejects such a form. The model says invalid, as `ptxas` does; the forms the
expansion of the syntax gives without one are marked `SPEC` for the sweep.

**The packed forms are refused by name.** The syntax gives `a` the type `.f16x2` or
`.bf16x2` and `b`, `c` and `d` the type `.f32x2`; the semantics reads
"`d[0:31] = convert(a[0:15]) * convert(b[0:15]) + c[0:31]`" and
"`d[32:63] = convert(a[16:31]) * convert(b[16:31]) + c[32:63]`", that is, `b` as two 16-bit
elements. The two do not fit: with `b` of `.f32x2` an element of `b` is 32 bits wide, and
`b[0:15]` is the low half of the first single, which is no number of its own. The section
does not say which is meant (`b` of `.f16x2` or `.bf16x2`, whose spelling would then be
another, or `b[0:31]` and `b[32:63]`), the `ptxas` of CUDA 13.2 does not know these forms,
and no device of the family `sm_107f` is at hand. So the model gives them no value: they
are decoded as the syntax spells them, with the operands it gives them, and refused. The
feature row is there (`packedFeature`, PTX 9.4, `sm_107f`).

**Not fused, and no product.** Every form names its rounding mode and rounds once: it is
fused with nothing, and leaves no exact product for a later addition (`Form.unrounded` in
`Set.lean` does not name it).

**Versions and targets** (`Mixed.scalarSince`, `Mixed.packedSince`): "`fma.f32.{f16/bf16}`
introduced in PTX ISA version 8.6", "requires `sm_100` or higher" (`feature`, by the name
`ptxas` gives it: `fma.f32.f16`, `fma.f32.bf16`); "`fma` with `.f16x2`/`.bf16x2`/`.f32x2`
types introduced in PTX ISA version 9.4", "supported on following family-specific
architectures: `sm_107f` or higher in the same family" (`packedFeature`).

The instruction set sends an `fma` here when two or four of its modifiers name a type of
this section (`claims`); `fma` of one type is `Instructions/Fma.lean` and
`Instructions/FmaHalf.lean`, and the alternate formats (9.7.6.4), with three types, stay
with `Instructions/Fma.lean`.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, the cases
`fmam-`, with an example for each in `Tests/Instructions/FmaMixed.lean`) and by the sweep
(`scripts/sweep.py`, the forms on `.f32`; the others are not known to `ptxas`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace FmaMixed

/-- `fma.rnd.f32.n dst, a, b, c`, with `.sat` if set: `n` is the type of `a` and `b`. -/
structure Form where
  rnd : RoundingMode
  sat : Bool
  n   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The types of the two factors. -/
def narrow : List DataType := Mixed.narrow

/-- The names of the types of this section. -/
def typeNames : List String := ["f32", "f16", "bf16", "f32x2", "f16x2", "bf16x2"]

/-- An `fma` is one of this file's: two or four of the modifiers that are not a rounding
mode or a flag of `fma` (`Fma.typeMods`) name a type of this section. -/
def claims (i : LInstr) : Bool :=
  let k := ((Fma.typeMods i).filter typeNames.contains).length
  k == 2 || k == 4

/-- The operands of the form can be read and written with its types. -/
def Form.typed (f : Form) : Bool :=
  narrow.contains f.n && Sem.canWrite .f32 f.dst && Sem.canRead f.n f.a &&
    Sem.canRead f.n f.b && Sem.canRead .f32 f.c

/-- Which form an instruction is, if it is one that is defined.

The modifiers are those of the syntax in its order, `{.rnd}{.sat}` and then the types
(`Mixed.modifiers`; `ptxas` takes other orders too: `units/9.7.5.3.marks`), and a rounding
modifier is required. A component of a vector register as destination is defined without a
guard and without `.sat`: under a guard that does not hold the device writes the first
component into the second, third or fourth (`docs/deviations.md`, D1), and
`fma.sat.f32.f16` to a component without a guard does not clamp (D2). The packed forms are
refused: the section does not say what the elements of `b` are. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  if has "relu" || has "oob" then
    invalid "fma: .relu and .oob go with half precision only"
  else
  (Mixed.modifiers "fma" false i).bind fun rnds =>
    let types := Mixed.typeMods i
    if has "ftz" then invalid "fma: mixed precision has no .ftz"
    else if has "satfinite" then invalid "fma: .satfinite goes with the alternate formats only"
    else if !types.all typeNames.contains then
      invalid "fma: a modifier that the syntax of mixed-precision fma does not have"
    else if rnds.isEmpty then
      invalid "fma: a rounding modifier is required (\"no default\")"
    else
      match types, i.operands.mapM atom? with
      | [wide, name], some [dst, a, b, c] =>
        match DataType.ofName? name with
        | some n =>
          if !(wide == "f32" && narrow.contains n) then
            invalid "fma: two types that do not go together"
          else if !(isRegister dst && Sem.canWrite .f32 dst && isRegister a && Sem.canRead n a &&
              isRegister b && Sem.canRead n b && isValue c && Sem.canRead .f32 c) then
            invalid "fma: an operand does not fit the types"
          else
            match Mixed.componentRefusal "fma" i.guarded (has "sat") dst, rnds with
            | some why, _ => unsupported why
            | none, rnd :: _ => .ok ⟨rnd, has "sat", n, dst, a, b, c⟩
            | none, [] => invalid "fma: a rounding modifier is required (\"no default\")"
        | none => invalid "fma: two types that do not go together"
      | [d, x, y, z], some [dst, a, b, c] =>
        match DataType.ofName? d, DataType.ofName? x, DataType.ofName? y, DataType.ofName? z with
        | some td, some tx, some ty, some tz =>
          if has "sat" then invalid "fma: .sat does not go with the packed types"
          else if !(td == .f32x2 && Mixed.narrowPacked.contains tx && ty == .f32x2 &&
              tz == .f32x2) then
            invalid "fma: four types that do not go together"
          else if !([dst, a, b, c].all isRegister && Sem.canWrite td dst && Sem.canRead tx a &&
              Sem.canRead ty b && Sem.canRead tz c) then
            invalid "fma: an operand does not fit the types"
          else
            unsupported s!"fma.f32x2.{x}.f32x2.f32x2: the syntax gives b the type .f32x2 and the \
              semantics reads b[0:15] and b[16:31], so the section does not say what the \
              elements of b are"
        | _, _, _, _ => invalid "fma: four types that do not go together"
      | [_, _], _ => invalid "fma: two types and four operands, each a register or a value, are expected"
      | [_, _, _, _], _ => invalid "fma: four types and four operands, each a register, are expected"
      | _, _ => invalid "fma: two types or four are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The features of mixed-precision `fma`, by the names `ptxas` gives the forms on `.f32`;
it does not know the packed ones. -/
def names : Mixed.Features :=
  ⟨⟨"fma.f32.f16"⟩, ⟨"fma.f32.bf16"⟩, ⟨"fma with .f16x2/.bf16x2/.f32x2 types"⟩⟩

/-- The feature of the form, by the name `ptxas` gives it: `fma.f32.f16` or `fma.f32.bf16`
(PTX 8.6, `sm_100`). -/
def feature (n : DataType) : Feature := names.scalar n

/-- The feature of the packed forms (PTX 9.4, `sm_107f`). The forms are refused, so no
decoded form names it; the row is for the unit that defines them. -/
def packedFeature : Feature := names.packed

/-- What the form needs to be available: its two types, and the instruction with them. -/
def features (f : Form) : List Feature :=
  DataType.f32.feature?.toList ++ f.n.feature?.toList ++ [feature f.n]

/-- What the instruction gives for the values of the two 16-bit factors and that of the
single-precision addend: the single-precision `fma`, the exact `a * b + c` rounded once,
without `.ftz`; with `sat` clamped. The conversion of the factors changes no value. -/
def valueOf (rnd : RoundingMode) (sat : Bool) (a b c : FVal) : FVal :=
  Fma.valueOf .binary32 rnd false sat a b c

/-- The value of a form for the bits of its three operands; a NaN stands for whichever NaN
the oracle chooses. -/
def value (f : Form) (a b : BitVec f.n.width) (c : BitVec DataType.f32.width) : FVal :=
  match formatOf f.n with
  | some fmt => valueOf f.rnd f.sat (fmt.decode a) (fmt.decode b) (FloatFormat.binary32.decode c)
  | none     => .nan

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.n f.a).bind fun a => (Sem.read f.n f.b).bind fun b =>
    (Sem.read .f32 f.c).bind fun c =>
      (writeFloat .f32 f.dst (value f a b c)).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- The result is a single-precision number. -/
theorem formatOf_f32 : formatOf .f32 = some .binary32 := rfl

/-! ## What executing it does

The value is `value f x y z` for the bits of the three operands. A value that is not a NaN
is written as its single-precision encoding; that it has one is a hypothesis here. For a
NaN the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What mixed-precision `fma` does, for a result that is not a NaN.** If the sources
read as `x`, `y` and `z`, the destination can be written, and the value has the encoding
`n`, the program has one behaviour: the destination is set to `n`, nothing else changes,
and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {x y : BitVec f.n.width}
    {z : BitVec DataType.f32.width} {n : Nat}
    (ha : Interp.Reads d id f.n f.a s x) (hb : Interp.Reads d id f.n f.b s y)
    (hc : Interp.Reads d id .f32 f.c s z) (hw : Interp.Writes d id .f32 f.dst s)
    (hv : value f x y z ≠ .nan) (hn : FloatFormat.binary32.encode? (value f x y z) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id .f32 f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  rw [behaves_writeFloat_bind formatOf_f32 hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What mixed-precision `fma` does, for a NaN.** The oracle is asked for the bits; if its
answer is a single-precision NaN, the program has one behaviour: the destination is set to
the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {x y : BitVec f.n.width}
    {z bits : BitVec DataType.f32.width}
    (ha : Interp.Reads d id f.n f.a s x) (hb : Interp.Reads d id f.n f.b s y)
    (hc : Interp.Reads d id .f32 f.c s z) (hw : Interp.Writes d id .f32 f.dst s)
    (hv : value f x y z = .nan)
    (hask : Interp.ask (.bits DataType.f32.width) s = .ok (bits, s'))
    (hnan : isNaNBits .f32 bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id .f32 f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hv]
  rw [behaves_writeFloat_nan_bind formatOf_f32 hask hnan hw]
  exact Interp.behaves_pure _ _

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {x y : BitVec f.n.width}
    {z bits : BitVec DataType.f32.width}
    (ha : Interp.Reads d id f.n f.a s x) (hb : Interp.Reads d id f.n f.b s y)
    (hc : Interp.Reads d id .f32 f.c s z) (hv : value f x y z = .nan)
    (hask : Interp.ask (.bits DataType.f32.width) s = .ok (bits, s'))
    (hnan : isNaNBits .f32 bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hv]
  exact not_behaves_writeFloat_nan_bind formatOf_f32 hask hnan _ out

end Laws

end FmaMixed

end Instructions

end PTX
