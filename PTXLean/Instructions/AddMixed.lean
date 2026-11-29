module

public import PTXLean.Instructions.AddFloat

/-!
# `add`, mixed precision (9.7.5.1)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `add.rnd{.sat}.f32.f16` and `add.rnd{.sat}.f32.bf16` with the four rounding modes; the 16-bit source is a register or a component of a vector register, the single-precision source also a constant | the same without a rounding modifier, which the code optimizer may treat aggressively; the forms on packed types (PTX 9.4, `sm_107f`); `add` on the alternate formats (9.7.6.1), which is an instruction of its own; a component of a vector register as destination |

`add.rnd{.sat}.f32.f16 d, a, c`: "`d = convert(a) + c`". `a` is a half-precision number, or
with `.bf16` one in the format of 5.2.3 with 8 bits of exponent and 7 of fraction; `c` and
`d` are single precision. Every number of the two 16-bit formats is a single-precision
number, so the conversion changes no value, and the instruction is the single-precision
`add` of the value of `a` and of `c`: the exact sum, rounded once in the mode the
instruction names (`AddFloat.valueOf`). With `.sat` the result is clamped to `[0, 1]`, with
`+0` for a NaN, as for `add.f32` (`Instructions/Floats.lean`). There is no `.ftz`:
"By default, subnormal numbers are supported."

The program reads the two operands, takes the value, and writes it; if the value is a NaN,
the oracle chooses which. With `.sat` there is no NaN result, and nothing is asked.

**Without a rounding modifier** the instruction "defaults to round-to-nearest-even and may
be optimized aggressively by the code optimizer", as floating-point `add`
(`Instructions/AddFloat.lean`); it is not defined here for the same reason.

**The packed forms**, `add{.rnd}.f32x2.f16x2.f32x2` and `.bf16x2`, and the two that convert
down, `add.rz.ftz.f16x2.f32x2.f32x2` and `add.rz.bf16x2.f32x2.f32x2`, are from PTX 9.4.
The `ptxas` of CUDA 13.2 does not know them, so their decoding follows the text of the
spec alone.

**The alternate formats** (9.7.6.1), `add{.rn}{.satfinite}.e5m2x4.e4m3x4` and the like,
are an instruction of their own, from PTX 9.4 and for `sm_100a` and `sm_103a`. It names
two types as well, so it is recognized here, and decodes as not defined. The `ptxas` of
CUDA 13.2 does not know it either.

Each of the two defined forms names a feature for the feature table, by the name `ptxas`
gives it: `add.f32.f16` and `add.f32.bf16` (PTX 8.6, `sm_100`).

Follows `ptxas` where it is narrower than the text of the spec: the 16-bit source is not a
constant, a `.bf16` source is a register of a bit type, a special register is not a
source, and the bit bucket is not a destination. Stricter than `ptxas`, which accepts
`.sat` twice.

A component of a vector register as destination is not defined, because writes to a
component by other instructions do not always do on the device what the spec says
(`docs/deviations.md`, D1 and D2), and this one was not compared with it.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/AddMixed.lean`); the value against an RTX 5090 on
69,520 results (`Tests/Instructions/AddMixedGpu.lean`); the program on random programs
(`lake exe instrfuzz`), where the oracle is answered as the device answers.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AddMixed

/-- `add.rnd.f32.n dst, a, c`, with `.sat` if set: `n` is the type of `a`. -/
structure Form where
  rnd : RoundingMode
  sat : Bool
  n   : DataType
  dst : LAtom
  a   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The types of the 16-bit operand. -/
def narrow : List DataType := [.f16, .bf16]

/-- An `add` is one of this file's: it names more than one type. -/
def claims (i : LInstr) : Bool := (AddFloat.typeMods i).length > 1

/-- The operands of the form can be read and written with its types. -/
def Form.typed (f : Form) : Bool :=
  narrow.contains f.n && Sem.canWrite .f32 f.dst && Sem.canRead f.n f.a && Sem.canRead .f32 f.c

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (AddFloat.roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  if AddFloat.flags.any fun m => (i.mods.filter (· == m)).length > 1 then
    invalid "add: a modifier twice"
  else if rnds.length > 1 then invalid "add: more than one rounding modifier"
  else if has "cc" then invalid "add: .cc does not go with a floating-point type"
  else
    match AddFloat.typeMods i, i.operands.mapM atom? with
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
        else if has "ftz" then invalid "add: .ftz does not go with mixed precision"
        else if !(isRegister dst && Sem.canWrite .f32 dst && isRegister a && Sem.canRead n a &&
            isValue c && Sem.canRead .f32 c) then
          invalid "add: an operand does not fit the types"
        else
          match rnds with
          | [rnd] =>
            if !Sem.guardSafe dst then
              unsupported "add: a component of a vector register as destination"
            else .ok ⟨rnd, has "sat", n, dst, a, c⟩
          | _ => unsupported "add: mixed-precision addition without a rounding modifier"
      | none => invalid "add: two types that do not go together"
    | [d, x, y], some [dst, a, c] =>
      -- The packed forms. Up: two 16-bit numbers in `a`, two singles in `c` and `d`.
      -- Down: two singles in `a` and in `c`, two 16-bit numbers in `d`, rounded toward
      -- zero; `.ftz` goes with `.f16x2` and has to be there.
      let up := d == "f32x2" && (x == "f16x2" || x == "bf16x2") && y == "f32x2" &&
        !has "ftz" && !has "sat" && !has "satfinite"
      let down := (d == "f16x2" || d == "bf16x2") && x == "f32x2" && y == "f32x2" &&
        rnds == [.rz] && has "ftz" == (d == "f16x2") && !has "sat" && !has "satfinite"
      match DataType.ofName? d, DataType.ofName? x, DataType.ofName? y with
      | some td, some tx, some ty =>
        if !(up || down) then invalid "add: three types that do not go together"
        else if !([dst, a, c].all isRegister && Sem.canWrite td dst && Sem.canRead tx a &&
            Sem.canRead ty c) then
          invalid "add: an operand does not fit the types"
        else unsupported "add: mixed precision on packed types"
      | _, _, _ => invalid "add: three types that do not go together"
    | _, _ => invalid "add: two or three types and three operands, each a register or a \
                value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of the form, by the name `ptxas` gives it: `add.f32.f16` or `add.f32.bf16`
(PTX 8.6, `sm_100`). -/
def feature (n : DataType) : Feature := ⟨if n == .bf16 then "add.f32.bf16" else "add.f32.f16"⟩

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

def exec (f : Form) : Prog Eff Control := do
  let a ← Sem.read f.n f.a
  let c ← Sem.read .f32 f.c
  writeFloat .f32 f.dst (value f a c)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- The result is a single-precision number. -/
theorem formatOf_f32 : formatOf .f32 = some .binary32 := rfl

/-! ## What executing it does

The value is `value f x y` for the bits of the two operands. A value that is not a NaN is
written as its single-precision encoding; that it has one is a hypothesis here. For a NaN
the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What mixed-precision `add` does, for a result that is not a NaN.** If the sources
read as `x` and `y`, the destination can be written, and the value has the encoding `n`,
the program has one behaviour: the destination is set to `n`, nothing else changes, and
control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {x : BitVec f.n.width}
    {y : BitVec DataType.f32.width} {n : Nat} (ha : Interp.Reads d id f.n f.a s x)
    (hc : Interp.Reads d id .f32 f.c s y) (hw : Interp.Writes d id .f32 f.dst s)
    (hv : value f x y ≠ .nan) (hn : FloatFormat.binary32.encode? (value f x y) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id .f32 f.dst (BitVec.ofNat _ n) s)) := by
  show Interp.Behaves d id ((Sem.read f.n f.a).bind fun a => (Sem.read .f32 f.c).bind fun c =>
    (writeFloat .f32 f.dst (value f a c)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hc.behaves_bind, behaves_writeFloat_bind formatOf_f32 hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What mixed-precision `add` does, for a NaN.** The oracle is asked for the bits; if
its answer is a single-precision NaN, the program has one behaviour: the destination is
set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {x : BitVec f.n.width}
    {y bits : BitVec DataType.f32.width} (ha : Interp.Reads d id f.n f.a s x)
    (hc : Interp.Reads d id .f32 f.c s y) (hw : Interp.Writes d id .f32 f.dst s)
    (hv : value f x y = .nan)
    (hask : Interp.ask (.bits DataType.f32.width) s = .ok (bits, s'))
    (hnan : isNaNBits .f32 bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id .f32 f.dst bits s')) := by
  show Interp.Behaves d id ((Sem.read f.n f.a).bind fun a => (Sem.read .f32 f.c).bind fun c =>
    (writeFloat .f32 f.dst (value f a c)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hc.behaves_bind, hv,
    behaves_writeFloat_nan_bind formatOf_f32 hask hnan hw]
  exact Interp.behaves_pure _ _

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {x : BitVec f.n.width}
    {y bits : BitVec DataType.f32.width} (ha : Interp.Reads d id f.n f.a s x)
    (hc : Interp.Reads d id .f32 f.c s y) (hv : value f x y = .nan)
    (hask : Interp.ask (.bits DataType.f32.width) s = .ok (bits, s'))
    (hnan : isNaNBits .f32 bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  show ¬ Interp.Behaves d id ((Sem.read f.n f.a).bind fun a => (Sem.read .f32 f.c).bind fun c =>
    (writeFloat .f32 f.dst (value f a c)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hc.behaves_bind, hv]
  exact not_behaves_writeFloat_nan_bind formatOf_f32 hask hnan _ out

end Laws

end AddMixed

end Instructions

end PTX
