module

public import PTXLean.Instructions.AddFloat
public import PTXLean.Instructions.Mixed

/-!
# `add`, mixed precision (9.7.5.1)

```
add{.rnd}{.sat}.cdtype.atype  d, a, c;

add{.rnd}.dtype2.atype2.ctype2   d, a, c;
add.rz.ftz.dtype3.atype3.ctype2  d, a, c;
add.rz.dtype4.atype3.ctype2      d, a, c;

.atype = { .f16, .bf16 };
.cdtype = { .f32 };
.atype2 = { .f16x2, .bf16x2 };
.dtype2 = .ctype2 = .atype3 = { .f32x2 };
.dtype3 = { .f16x2 };
.dtype4 = { .bf16x2 };
.rnd   = { .rn, .rz, .rm, .rp };
```

| Form | | How it was checked |
|---|---|---|
| `add{.rnd}{.sat}.f32.f16` and `.f32.bf16`: twenty forms, with each rounding modifier or none (`Form`; PTX 8.6, `sm_100`) | defined | against an RTX 5090: each form on the same 209 (`.f16`) or 221 (`.bf16`) pairs of operands (`scripts/probes/add-mixed.py`, 4,698 cases in all), the results recorded in `Tests/Instructions/AddMixedResults.lean` and checked there by the kernel; the pilot's 69,520 results of eleven forms on 6,320 pairs (`add.rnd.f32.f16` with each of the four modes, `add.rn.sat.f32.f16`, `add.rz.sat.f32.f16`, `add.rnd.f32.bf16` with each of the four modes, `add.rn.sat.f32.bf16`; `scripts/probes/add-mixed-vectors.py`, `Tests/Instructions/AddMixedVectors.lean`, checked by the evaluator in `Tests/Instructions/AddMixedGpu.lean`); in random programs (`lake exe instrfuzz`) |
| `a`: a register of `.f16` or `.b16` (`.f16`), of `.b16` (`.bf16`), or a component of a vector register of these; `c`: a register of `.f32` or `.b32`, a component, a constant (`0f`, `0d`, decimal) | defined | the probe, for six forms; random programs |
| a component of a vector register as destination, without a guard and without `.sat` | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4` register, for six forms; random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for both 16-bit types |
| `add.sat.f32.f16` and `add.sat.f32.bf16` with a component of a vector register as destination, without a guard | **refused** (`unsupported`): the device does not clamp there, not even a NaN (D2) | the probe records it: above 1, below 0, `-0`, an infinity and a NaN, to `.x` and `.y` of a `.v2` and `.z` and `.w` of a `.v4` register |
| `add{.rnd}.f32x2.f16x2.f32x2` and `.f32x2.bf16x2.f32x2`: ten forms (`Packed`; PTX 9.4, `sm_107f`) | defined | from the spec only: the `ptxas` of CUDA 13.2 does not know them, and the RTX 5090 is `sm_120`, of another family |
| `add.rz.bf16x2.f32x2.f32x2` (`Packed`; PTX 9.4, `sm_107f`) | defined | from the spec only, as above |
| `add.rz.ftz.f16x2.f32x2.f32x2` (PTX 9.4, `sm_107f`) | **refused** (`unsupported`): the section does not say what `.ftz` does here (below) | from the spec only |
| `.ftz` with `.f32` or with a conversion up, `.sat` with a packed type, another rounding modifier than `.rz` or none with a conversion down, `.f16x2` down without `.ftz`, `.bf16x2` down with it, other lists of types, a modifier twice, two rounding modifiers, `.cc`, `.satfinite` | invalid | `ptxas` rejects each that it knows (the forms on `.f32`); the others from the syntax |
| `.sat` after the two types, `add.rz.f32.bf16.sat`: the spelling of the example of the section | defined, as `add.rz.sat.f32.bf16` | the syntax line puts `.sat` before the types and the example of the section after them; both are the spec's, so both places are taken (`Mixed.inOrder` with `satLast`); `ptxas` accepts both |
| the modifiers in any other order: a rounding modifier after `.sat` or after a type, `.sat` between the two types | invalid (`STRICTER`) | `ptxas` accepts every order that was tried (`units/9.7.5.1.marks`) |
| `.sat` twice; `.pred` as a modifier; the name of a device function or of the kernel as `c` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not (`units/9.7.5.1.marks`) |
| a `.bf16` operand in an `.f16` register | invalid | the spec: data of `.bf16` is held in a `.b16` register (5.2.3); `ptxas` rejects it too |
| a constant as `a`, a special register as a source, the bit bucket as destination | invalid | `ptxas` rejects each; it is narrower there than the text of the spec, and the model follows it |

**The value.** "Converts input operands, with performing addition, `a` and `c` to
`cdtype`/`dtype`", and `d = convert(a) + c`. `a` is a half-precision number, or with `.bf16`
one of 8 bits of exponent and 7 of fraction (5.2.3); `c` and `d` are single precision.
Every number of the two 16-bit formats is a single-precision number, so the conversion
changes no value (`Instructions/Mixed.lean`), and the instruction is the single-precision
`add` of the value of `a` and that of `c`: the exact sum, rounded once in the mode the
instruction names (`AddFloat.valueOf`; "the default value of rounding modifier is
`.rn`"). With `.sat` the result is clamped to `[0, 1]`, with `+0` for a NaN, as for
`add.f32` (`Instructions/Floats.lean`; "Mixed precision `add`, `sub`, `fma` support
saturation of results to the range [0.0, 1.0], with NaN being flushed to positive zero",
9.7.5). There is no `.ftz`: "By default, subnormal numbers are supported." The program
reads the two operands, takes the value, and writes it; if the value is a NaN, the oracle
chooses which. On the RTX 5090 it is always `0x7fffffff` (543 NaN results of the probe).
With `.sat` there is no NaN result, and nothing is asked.

**Without a rounding modifier** the instruction "defaults to round-to-nearest-even and may
be optimized aggressively by the code optimizer. In particular, mul/add sequences with no
rounding modifiers may be optimized to use fused-multiply-add instructions". The model is
that of `Instructions/AddFloat.lean`: at the instruction the assembler has a choice, and
where it chose to fuse on the side of `c` and `c` holds the exact product a `mul.f32`
without a rounding modifier and without `.ftz` left there, the `add` rounds that product
plus the value of `a`, once (`fused`). Otherwise it is the sum rounded to nearest
(`fused_zero`). The 16-bit operand is added as its bits say. On the RTX 5090 `ptxas`
fused none of the pairs that were tried, at `-O0` or at `-O3`, where it fuses a `mul.f32`
and an `add.f32` with the same operands (`scripts/probes/add-mixed-fusion.py`): the model
allows what the section allows, and without the optimizer, which is the model's toolchain,
the choice is 0.

**The packed forms** are from PTX 9.4. Element `i` of an operand is its bits `32 i` to
`32 i + 31` for `.f32x2` and `16 i` to `16 i + 15` for `.f16x2` and `.bf16x2` (`d[0:31]`,
`a[0:15]`), element 0 in the low bits (`DataType.lane`). Converting up,
`add{.rnd}.f32x2.f16x2.f32x2`: "`d[0:31] = convert(a[0:15]) + c[0:31]`", each element the
single-precision `add` of the scalar form, without `.sat`; without a rounding modifier the
choice of the assembler is one for both elements, and the product an element may use is
one a `mul.f32x2` left in `c` (`packedFused`). Converting down,
`add.rz.bf16x2.f32x2.f32x2`: "`d[0:15] = convert(a[0:31] + c[0:31]); // Apply rz for
output`". The rounding modifier of the instruction is `.rz`, and the model rounds the exact
sum once toward zero to `.bf16`. That is what rounding toward zero to single precision first
gives as well, since every `.bf16` number is a single, so the place of the rounding does not
matter for this form. The results of an instruction are written together (`writeFloats`):
a NaN in an element is asked of the oracle, once for the instruction (`fitsValues`).

**`add.rz.ftz.f16x2.f32x2.f32x2`** is refused by name. The section gives `.ftz` in the
syntax and says nothing of it: its notes say only "By default, subnormal numbers are
supported." Elsewhere `.ftz` flushes subnormal inputs and results of single precision
(9.7.3; and for `cvt`, "applies only to single precision (`.f32`) inputs and results",
9.7.10.24), or of half precision too (9.7.4). Here the inputs are single and the result is
half precision, and the readings differ for a result below `2^-14`: flushed to zero by the
second, kept by the first. The section does not choose, and no device of the family
`sm_107f` is at hand to say which the hardware does.

**The alternate formats** (9.7.6.1), `add{.rn}{.satfinite}.e5m2x4.e4m3x4` and the like,
are an instruction of their own, from PTX 9.4 and for `sm_100a` and `sm_103a`. It names two
types as well, so it is recognized here, and decodes as not defined. The `ptxas` of CUDA
13.2 does not know it either.

**Versions and targets** (`Mixed.scalarSince`, `Mixed.packedSince`): "`add.f32.{f16/bf16}`
introduced in PTX ISA version 8.6", "requires `sm_100` or higher" (`feature`, by the name
`ptxas` gives it: `add.f32.f16`, `add.f32.bf16`); "`add` with `.f16x2`/`.bf16x2`/`.f32x2`
types introduced in PTX ISA version 9.4", "supported on following family-specific
architectures: `sm_107f` or higher in the same family" (`packedFeature`).

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/AddMixed.lean`) and by the sweep
(`scripts/sweep.py`, the forms on `.f32`; the others are not known to `ptxas`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AddMixed

/-! ## The forms on `.f32` -/

/-- `add.rnd.f32.n dst, a, c`, with `.sat` if set: `n` is the type of `a`. `rounded` says
that the instruction names its rounding mode; without one the mode is to nearest, and the
assembler may fuse the addition with a multiplication. -/
structure Form where
  rnd : RoundingMode
  rounded : Bool
  sat : Bool
  n   : DataType
  dst : LAtom
  a   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The types of the 16-bit operand. -/
def narrow : List DataType := Mixed.narrow

/-- An `add` is one of `Form`: it names two types. -/
def claims (i : LInstr) : Bool := (Mixed.typeMods i).length == 2

/-- An `add` is one of `Packed`: it names more than two types. -/
def claimsPacked (i : LInstr) : Bool := (Mixed.typeMods i).length > 2

/-- The names of the types of this section, and of the alternate formats (9.7.6.1), which
it recognizes. -/
def typeNames : List String := ["f32", "f16", "bf16", "f32x2", "f16x2", "bf16x2"] ++ altTypes

/-- The instruction names none of them: it is claimed here for the number of its types
only (`add.cc.pred.u32`), and what is wrong with it is that it has more than one type and
none of this section. -/
def namesNone (i : LInstr) : Bool := !((Mixed.typeMods i).any typeNames.contains)

/-- The operands of the form can be read and written with its types. -/
def Form.typed (f : Form) : Bool :=
  narrow.contains f.n && (f.rounded || f.rnd == .rn) && Sem.canWrite .f32 f.dst &&
    Sem.canRead f.n f.a && Sem.canRead .f32 f.c

/-- Which form an instruction is, if it is one that is defined.

A component of a vector register as destination is defined without a guard and without
`.sat`. Under a guard that does not hold the device writes the first component into the
second, third or fourth (`docs/deviations.md`, D1), and `add.sat.f32.f16` to a component
without a guard does not clamp (D2): those forms are not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  if namesNone i then invalid "add: two types, and none of them a type of mixed precision" else
  (Mixed.modifiers "add" true i).bind fun rnds =>
    match Mixed.typeMods i, i.operands.mapM atom? with
    | [wide, name], some [dst, a, c] =>
      match DataType.ofName? name with
      | some n =>
        if altResults.contains wide && altTypes.contains name then
          -- The alternate formats (9.7.6.1), an instruction of its own that is not
          -- defined: four numbers in each operand, `c` and `d` of the first type and `a`
          -- of the second. `.rn` is the only rounding mode and may be left out.
          match DataType.ofName? wide with
          | some w =>
            if has "ftz" || has "sat" || !(rnds == [] || rnds == [.rn]) then
              invalid "add: a modifier that does not go with the alternate formats"
            else if !([dst, a, c].all isRegister && Sem.canWrite w dst && Sem.canRead n a &&
                Sem.canRead w c) then
              invalid "add: an operand does not fit the types"
            else unsupported "add: the alternate formats"
          | none => invalid "add: two types that do not go together"
        else if has "satfinite" then
          invalid "add: .satfinite goes with the alternate formats only"
        else if !(wide == "f32" && narrow.contains n) then
          invalid "add: two types that do not go together"
        else if has "ftz" then invalid "add: .ftz does not go with .f32 and a 16-bit type"
        else if !(isRegister dst && Sem.canWrite .f32 dst && isRegister a && Sem.canRead n a &&
            isValue c && Sem.canRead .f32 c) then
          invalid "add: an operand does not fit the types"
        else
          match Mixed.componentRefusal "add" i.guarded (has "sat") dst with
          | some why => unsupported why
          | none =>
            match rnds with
            | [rnd] => .ok ⟨rnd, true, has "sat", n, dst, a, c⟩
            | _     => .ok ⟨.rn, false, has "sat", n, dst, a, c⟩
      | none => invalid "add: two types that do not go together"
    | _, _ => invalid "add: two types and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The features of mixed-precision `add`, by the names `ptxas` gives the forms on `.f32`;
it does not know the packed ones. -/
def names : Mixed.Features :=
  ⟨⟨"add.f32.f16"⟩, ⟨"add.f32.bf16"⟩, ⟨"add with .f16x2/.bf16x2/.f32x2 types"⟩⟩

/-- The feature of the form, by the name `ptxas` gives it: `add.f32.f16` or `add.f32.bf16`
(PTX 8.6, `sm_100`). -/
def feature (n : DataType) : Feature := names.scalar n

/-- What the form needs to be available: its two types, and the instruction with them. -/
def features (f : Form) : List Feature :=
  DataType.f32.feature?.toList ++ f.n.feature?.toList ++ [feature f.n]

/-- What the instruction gives for the value of the 16-bit operand and that of the
single-precision one: the single-precision sum, rounded once; with `sat` clamped. The
conversion of the first operand changes no value. -/
def valueOf (rnd : RoundingMode) (sat : Bool) (a c : FVal) : FVal :=
  AddFloat.valueOf .binary32 rnd false sat a c

/-- The value of a form for the bits of its two operands; a NaN stands for whichever NaN
the oracle chooses. -/
def value (f : Form) (a : BitVec f.n.width) (c : BitVec DataType.f32.width) : FVal :=
  match formatOf f.n with
  | some fmt => valueOf f.rnd f.sat (fmt.decode a) (FloatFormat.binary32.decode c)
  | none     => .nan

/-- The value of a form without a rounding modifier, for the bits of its operands, what
`c` holds besides its bits, and the assembler's choice: the sum `fusedSum` gives, with
the mark of single precision without `.ftz` and no product on the side of `a`, rounded to
nearest; with `sat` clamped. -/
def fused (f : Form) (choice : Nat) (ec : Option Exact) (a : BitVec f.n.width)
    (c : BitVec DataType.f32.width) : FVal :=
  match formatOf f.n with
  | some fmt =>
    let r := roundFtz .binary32 .rn false
      (fusedSum .binary32 false (fusionTag .f32 false) choice none ec 0 (fmt.decode a)
        (FloatFormat.binary32.decode c))
    if f.sat then saturate r else r
  | none => .nan

/-- Write the result for two operands. A form with a rounding modifier writes its value.
One without asks what `c` holds and what the assembler chose, and writes the value that
gives. -/
def result (f : Form) (a : BitVec f.n.width) (c : BitVec DataType.f32.width) : Prog Eff Unit :=
  if f.rounded then writeFloat .f32 f.dst (value f a c)
  else
    (Sem.exactAt f.c).bind fun ec => Sem.choice.bind fun k =>
      writeFloat .f32 f.dst (fused f k ec a c)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.n f.a).bind fun a => (Sem.read .f32 f.c).bind fun c =>
    (result f a c).bind fun _ => Prog.pure Control.next

/-- Where the assembler chose no fusion, a form without a rounding modifier has the value
of the addition rounded to nearest. -/
theorem fused_zero (f : Form) (ec : Option Exact) (a : BitVec f.n.width)
    (c : BitVec DataType.f32.width) (h : f.rnd = .rn) : fused f 0 ec a c = value f a c := by
  unfold fused value valueOf AddFloat.valueOf
  split
  · simp only [fusedSum_plain, h, Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- The result is a single-precision number. -/
theorem formatOf_f32 : formatOf .f32 = some .binary32 := rfl

/-! ### What executing it does

The value is `value f x y` for the bits of the two operands. A value that is not a NaN is
written as its single-precision encoding; that it has one is a hypothesis here. For a NaN
the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What mixed-precision `add` with a rounding modifier does, for a result that is not a
NaN.** If the sources read as `x` and `y`, the destination can be written, and the value
has the encoding `n`, the program has one behaviour: the destination is set to `n`,
nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {x : BitVec f.n.width}
    {y : BitVec DataType.f32.width} {n : Nat} (hr : f.rounded = true)
    (ha : Interp.Reads d id f.n f.a s x)
    (hc : Interp.Reads d id .f32 f.c s y) (hw : Interp.Writes d id .f32 f.dst s)
    (hv : value f x y ≠ .nan) (hn : FloatFormat.binary32.encode? (value f x y) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id .f32 f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind, hc.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [behaves_writeFloat_bind formatOf_f32 hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What mixed-precision `add` with a rounding modifier does, for a NaN.** The oracle is
asked for the bits; if its answer is a single-precision NaN, the program has one
behaviour: the destination is set to the answer, the answer is used up, and control goes
on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {x : BitVec f.n.width}
    {y bits : BitVec DataType.f32.width} (hr : f.rounded = true)
    (ha : Interp.Reads d id f.n f.a s x)
    (hc : Interp.Reads d id .f32 f.c s y) (hw : Interp.Writes d id .f32 f.dst s)
    (hv : value f x y = .nan)
    (hask : Interp.ask (.bits DataType.f32.width) s = .ok (bits, s'))
    (hnan : isNaNBits .f32 bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id .f32 f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hc.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [hv, behaves_writeFloat_nan_bind formatOf_f32 hask hnan hw]
  exact Interp.behaves_pure _ _

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {x : BitVec f.n.width}
    {y bits : BitVec DataType.f32.width} (hr : f.rounded = true)
    (ha : Interp.Reads d id f.n f.a s x)
    (hc : Interp.Reads d id .f32 f.c s y) (hv : value f x y = .nan)
    (hask : Interp.ask (.bits DataType.f32.width) s = .ok (bits, s'))
    (hnan : isNaNBits .f32 bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hc.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [hv]
  exact not_behaves_writeFloat_nan_bind formatOf_f32 hask hnan _ out

/-- **What mixed-precision `add` without a rounding modifier does, for a result that is not
a NaN.** If the sources read as `x` and `y`, `c` holds `ec` besides its bits, the
assembler's choice at the instruction is `k`, the destination can be written, and the value
`fused` gives has the encoding `n`, the program has one behaviour: the destination is set
to `n`, nothing else changes, and control goes on. -/
theorem behaves_exec_fused {s : Exec} (f : Form) {x : BitVec f.n.width}
    {y : BitVec DataType.f32.width} {ec : Option Exact} {k n : Nat} (hr : f.rounded = false)
    (ha : Interp.Reads d id f.n f.a s x) (hc : Interp.Reads d id .f32 f.c s y)
    (hec : Interp.Holds d id f.c s ec) (hk : Interp.Chooses d id s k)
    (hw : Interp.Writes d id .f32 f.dst s)
    (hv : fused f k ec x y ≠ .nan)
    (hn : FloatFormat.binary32.encode? (fused f k ec x y) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id .f32 f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind, hc.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hec.behaves_bind, hk.behaves_bind, behaves_writeFloat_bind formatOf_f32 hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What mixed-precision `add` without a rounding modifier does, for a NaN.** The oracle
is asked for the bits; if its answer is a single-precision NaN, the destination is set to
the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_fused_nan {s s' : Exec} (f : Form) {x : BitVec f.n.width}
    {y bits : BitVec DataType.f32.width} {ec : Option Exact} {k : Nat} (hr : f.rounded = false)
    (ha : Interp.Reads d id f.n f.a s x) (hc : Interp.Reads d id .f32 f.c s y)
    (hec : Interp.Holds d id f.c s ec) (hk : Interp.Chooses d id s k)
    (hw : Interp.Writes d id .f32 f.dst s) (hv : fused f k ec x y = .nan)
    (hask : Interp.ask (.bits DataType.f32.width) s = .ok (bits, s'))
    (hnan : isNaNBits .f32 bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id .f32 f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hc.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hec.behaves_bind, hk.behaves_bind, hv,
    behaves_writeFloat_nan_bind formatOf_f32 hask hnan hw]
  exact Interp.behaves_pure _ _

end Laws

/-! ## The forms on packed types (PTX 9.4) -/

/-- `add.rnd.f32x2.n.f32x2 dst, a, c` (up: `n` is `.f16x2` or `.bf16x2`, the type of `a`),
or `add.rz.n.f32x2.f32x2 dst, a, c` (down: `n` is the type of `dst`; only `.bf16x2` is
defined). `rounded` says that the instruction names its rounding mode. -/
structure Packed where
  down : Bool
  rnd : RoundingMode
  rounded : Bool
  n   : DataType
  dst : LAtom
  a   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The type of the destination. -/
def Packed.td (f : Packed) : DataType := if f.down then f.n else .f32x2

/-- The type of `a`. -/
def Packed.ta (f : Packed) : DataType := if f.down then .f32x2 else f.n

/-- The operands of the form can be read and written with its types; a conversion down is
to `.bf16x2`, rounded toward zero. -/
def Packed.typed (f : Packed) : Bool :=
  Mixed.narrowPacked.contains f.n && (f.rounded || f.rnd == .rn) &&
    (!f.down || (f.n == .bf16x2 && f.rounded && f.rnd == .rz)) &&
    Sem.canWrite f.td f.dst && Sem.canRead f.ta f.a && Sem.canRead .f32x2 f.c

/-- Which packed form an instruction is, if it is one that is defined. Up: two 16-bit
numbers in `a`, two singles in `c` and `d`. Down: two singles in `a` and in `c`, two
16-bit numbers in `d`, rounded toward zero; `.ftz` goes with `.f16x2` and has to be there,
and that form is not defined. As for the other types, a component of a vector register as
destination is defined without a guard only (`docs/deviations.md`, D1). -/
def parsePacked (i : LInstr) : Except DecodeError Packed :=
  let has (m : String) : Bool := i.mods.contains m
  if namesNone i then invalid "add: more than two types, and none of them a type of mixed precision" else
  (Mixed.modifiers "add" false i).bind fun rnds =>
    match Mixed.typeMods i, i.operands.mapM atom? with
    | [d, x, y], some [dst, a, c] =>
      match DataType.ofName? d, DataType.ofName? x, DataType.ofName? y with
      | some td, some tx, some ty =>
        let up := td == .f32x2 && Mixed.narrowPacked.contains tx && ty == .f32x2 &&
          !has "ftz" && !has "sat" && !has "satfinite"
        let down := Mixed.narrowPacked.contains td && tx == .f32x2 && ty == .f32x2 &&
          rnds == [.rz] && has "ftz" == (td == .f16x2) && !has "sat" && !has "satfinite"
        if has "sat" then invalid "add: .sat does not go with the packed types"
        else if has "satfinite" then invalid "add: .satfinite goes with the alternate formats only"
        else if !(up || down) then invalid "add: three types that do not go together"
        else if !([dst, a, c].all isRegister && Sem.canWrite td dst && Sem.canRead tx a &&
            Sem.canRead ty c) then
          invalid "add: an operand does not fit the types"
        else if down && td == .f16x2 then
          unsupported "add.rz.ftz.f16x2.f32x2.f32x2: the section does not say what .ftz \
            flushes, the single-precision inputs or also the half-precision results"
        else
          match Mixed.componentRefusal "add" i.guarded false dst with
          | some why => unsupported why
          | none =>
            match rnds with
            | [rnd] => .ok ⟨down, rnd, true, if down then td else tx, dst, a, c⟩
            | _     => .ok ⟨false, .rn, false, tx, dst, a, c⟩
      | _, _, _ => invalid "add: three types that do not go together"
    | _, _ => invalid "add: three types and three operands, each a register, are expected"

def decodePacked (i : LInstr) : Except DecodeError Packed :=
  (parsePacked i).bind (checked Packed.typed)

/-- The feature of the packed forms (PTX 9.4, `sm_107f`). -/
def packedFeature : Feature := names.packed

/-- What a packed form needs to be available: its types, and the instruction with them. -/
def packedFeatures (f : Packed) : List Feature :=
  f.n.feature?.toList ++ DataType.f32x2.feature?.toList ++ [packedFeature]

/-- The values of a packed form with a rounding modifier, for the bits of its operands,
element 0 first. Up: in each element the single-precision `add` of the scalar form,
without `.sat`. Down: in each element the exact sum of the two singles rounded once in the
mode of the instruction, `.rz`, to the format of `n`. A NaN stands for whichever NaN the
oracle chooses. -/
def packedValues (f : Packed) (a : BitVec f.ta.width) (c : BitVec DataType.f32x2.width) :
    List FVal :=
  Mixed.lanes f.ta .f32x2 2 (fun _ x y =>
    if f.down then
      match formatOf f.n with
      | some fmt => AddFloat.valueOf fmt f.rnd false false x y
      | none     => .nan
    else valueOf f.rnd false x y) a c

/-- The values of a packed form without a rounding modifier (a conversion up), for the bits
of its operands, what `c` holds besides its bits, and the assembler's choice: in each
element the sum `fusedSum` gives with the mark of `.f32x2` without `.ftz`, rounded to
nearest. The choice is one for both elements. -/
def packedFused (f : Packed) (choice : Nat) (ec : Option Exact) (a : BitVec f.ta.width)
    (c : BitVec DataType.f32x2.width) : List FVal :=
  Mixed.lanes f.ta .f32x2 2 (fun i x y =>
    roundFtz .binary32 .rn false (fusedSum .binary32 false (fusionTag .f32x2 false) choice none ec i x y))
    a c

/-- Write the results for two operands. A form with a rounding modifier writes its values;
one without asks what `c` holds and what the assembler chose. -/
def packedResult (f : Packed) (a : BitVec f.ta.width) (c : BitVec DataType.f32x2.width) :
    Prog Eff Unit :=
  if f.rounded then writeFloats f.td f.dst (packedValues f a c)
  else
    (Sem.exactAt f.c).bind fun ec => Sem.choice.bind fun k =>
      writeFloats f.td f.dst (packedFused f k ec a c)

def execPacked (f : Packed) : Prog Eff Control :=
  (Sem.read f.ta f.a).bind fun a => (Sem.read .f32x2 f.c).bind fun c =>
    (packedResult f a c).bind fun _ => Prog.pure Control.next

/-- A packed form has a value for each element. -/
theorem length_packedValues (f : Packed) (a : BitVec f.ta.width)
    (c : BitVec DataType.f32x2.width) : (packedValues f a c).length = 2 :=
  Mixed.length_lanes _ _ _ _ _ _

/-- What the decoder accepts is well typed. -/
theorem typed_of_decodePacked {i : LInstr} {f : Packed} (h : decodePacked i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end AddMixed

end Instructions

end PTX
