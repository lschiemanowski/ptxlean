module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.MinMax

/-!
# What floating-point `min` and `max` share (9.7.3.11, 9.7.3.12)

```
min{.ftz}{.NaN}{.xorsign.abs}.f32  d, a, b;        max{.ftz}{.NaN}{.xorsign.abs}.f32  d, a, b;
min{.ftz}{.NaN}{.abs}.f32          d, a, b, c;     max{.ftz}{.NaN}{.abs}.f32          d, a, b, c;
min.f64                            d, a, b;        max.f64                            d, a, b;
```

The two sections have the same syntax, the same description but for "minimum" and
"maximum", the same notes of versions and targets with the opcode changed, and semantics
blocks that differ in one comparison: `z = (x < y) ? x : y` with "-0.0 < +0.0 here" for
`min`, and `z = (x > y) ? x : y` with "+0.0 > -0.0 here" for `max`. So everything of the two
instructions is here once, with the direction as a parameter (`MinMax.Dir`, which integer
`min` and `max` use too); the file of each names its direction and says what was checked of
it. Written with `max` (`Instructions/MaxFloat.lean`).

* `Form`: `.ftz`, `.NaN`, `.xorsign` and `.abs`, the type, the destination, and two sources
  or three (`c`).
* `claims`: a `min` or `max` that names `.f32` or `.f64` and no integer type. One that names
  neither is integer `min` or `max` (`MinMax.claims`) or half-precision `min` or `max`
  (9.7.4.7, 9.7.4.8), which no file defines yet.
* `parse` and `decode`: the modifiers of the syntax, each once, in its order; `.ftz`,
  `.NaN`, `.xorsign` and `.abs` with `.f32` only; with two sources `.xorsign` and `.abs`
  together or neither, with three `.abs` alone and no `.xorsign`; `.f64` with two sources.
* `valueOf`, `value`: the semantics block, on the encodings of the sources (`.xorsign`
  takes their sign bits, also of a NaN). A NaN result is `.nan`, with `.NaN` or without.
* `result`: a NaN result, with `.NaN` or without, is any NaN, the oracle's choice
  (`writeFloat`); another result is written as its encoding.
* `features`: the type; `.NaN`, `.xorsign.abs` and three sources a feature each, named with
  the opcode (`nanFeature`, `xorsignFeature`, `threeFeature`); the rows are in
  `Instructions/Features.lean`.
* the laws of the program (`behaves_exec`, `behaves_exec_nan`, `not_behaves_exec_nan`), and
  when the value is a NaN (`valueOf_isNaN`).

**What the semantics block fixes.** Nothing is rounded: the result is one of the sources,
flushed with `.ftz`, made non-negative with `.abs`, with the sign of `.xorsign`; or a NaN.
The comparison of two zeros is fixed by the block, "+0.0 > -0.0 here" for `max` and "-0.0 <
+0.0 here" for `min`, and by the Notes, "If values of both inputs are 0.0, then +0.0 >
-0.0", which both sections have. So `max` of `+0` and `-0`, in either order, is `+0`, and
`min` is `-0` (`firstF`). Two equal numbers that are not zeros have one encoding, so
which of them the result is does not show. Where the result is a NaN without `.NaN`,
the block says "NaN", and which one is open: the oracle chooses, as for every NaN of a
floating-point instruction (`Instructions/Floats.lean`).

**With `.NaN`** "the result is canonical NaN if any of the inputs is NaN". The model says
which values are NaNs exactly as the block does (`valueOf_isNaN`), and leaves the bits of
that NaN to the oracle too, as for a NaN without `.NaN`. "Canonical" would mean one NaN, the
same every time; the spec gives no encoding of it for single precision, the only type `.NaN`
goes with (it names one in double precision only, `0x7fffffff00000000`, for
`rcp.approx.ftz.f64` and `rsqrt.approx.ftz.f64`), and the general rule of 9.7.3 is that
"Single-precision instructions return an unspecified NaN" and that programs "should not rely
on the specific single-precision NaNs being generated". So the model fixes no bits: it asks
the oracle anew at each instruction, which admits more than one fixed NaN, and a statement
proved of it holds whatever that NaN is. What the device gives is an observation, in the
header of the file of each instruction; for `max` on an RTX 5090 it is `0x7fffffff`.

**`.xorsign`** takes "the sign bits of the inputs a and b", before `.abs` and before
`.ftz` flushes (which keeps the sign), and so also the sign bit of a source that is a NaN,
which `FVal` does not keep: `valueOf` takes the encodings, and the sign bit is
`FloatFormat.signField`. "The .xorsign qualifier cannot be specified for three inputs
operation", and the block sets the sign only `if (.xorsign && !isPresent(c) && !isNaN(d))`,
which `valueOf` follows as written.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MinMaxFloat

open MinMax (Dir)

/-- `op{.ftz}{.NaN}{.xorsign}{.abs}.t dst, a, b` and, with `c`, `op{.ftz}{.NaN}{.abs}.t dst,
a, b, c`. -/
structure Form where
  ftz     : Bool
  nan     : Bool
  xorsign : Bool
  abs     : Bool
  t       : DataType
  dst     : LAtom
  a       : LAtom
  b       : LAtom
  c       : Option LAtom
deriving DecidableEq, Repr

/-- The types of the instruction. -/
def types : List DataType := [.f32, .f64]

/-- The modifiers of the instruction that are not its type. -/
def flags : List String := ["ftz", "NaN", "xorsign", "abs"]

/-- The sources, in order. -/
def Form.sources (f : Form) : List LAtom := [f.a, f.b] ++ f.c.toList

/-- The instruction is floating-point `min` or `max` of direction `dir`: it has its opcode,
names `.f32` or `.f64`, and no integer type. -/
def claims (dir : Dir) (i : LInstr) : Bool :=
  i.opcode == dir.opcode && (i.mods.contains "f32" || i.mods.contains "f64") &&
    !i.mods.any MinMax.intName

/-- The operands of the form can be read and written with its type, which is one of the
instruction; the modifiers other than the type, and a third source, go with `.f32` only. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (f.t == .f32 || !(f.ftz || f.nan || f.xorsign || f.abs || f.c.isSome)) &&
    Sem.canWrite f.t f.dst && f.sources.all (Sem.canRead f.t)

/-- The place of a modifier in the syntax of the section, `op{.ftz}{.NaN}{.xorsign.abs}.f32`:
`.ftz`, `.NaN`, `.xorsign`, `.abs`, then the type. -/
def rank (m : String) : Nat :=
  if m == "ftz" then 0 else if m == "NaN" then 1 else if m == "xorsign" then 2
  else if m == "abs" then 3 else 4

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- Which form an instruction is, if it is one that is defined: each modifier once, in the
order of the syntax (`ptxas` takes some other orders, and `.NaN` twice: the marks of the
unit), one type of the instruction, and two or three sources, each a register or a
constant that has a value of the type, the destination a register.

With two sources `.xorsign` and `.abs` come together or not at all (`{.xorsign.abs}`;
"Qualifier .xorsign requires qualifier .abs to be specified", and the syntax has no `.abs`
alone with two sources). With three `.abs` may stand alone, and `.xorsign` does not ("The
.xorsign qualifier cannot be specified for three inputs operation"). `.f64` has no modifier
and two sources.

Under a guard, a component of a vector register as destination is not defined: where the
guard does not hold the device writes the first component into the others
(`docs/deviations.md`, D1). -/
def parse (dir : Dir) (i : LInstr) : Except DecodeError Form :=
  let op := dir.opcode
  let has (m : String) : Bool := i.mods.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid (op ++ ": a modifier twice")
  else if !inOrder i.mods then
    invalid (op ++ ": the modifiers are not in the order of the syntax: .ftz, .NaN, .xorsign, .abs, the type")
  else
    match i.mods.filter (!flags.contains ·), i.operands.mapM atom? with
    | [name], some (dst :: srcs) =>
      match DataType.ofName? name with
      | none   => invalid (op ++ ": not a type")
      | some t =>
        if !types.contains t then invalid (op ++ ": a type the instruction does not have")
        else if t == .f64 && flags.any has then
          invalid (op ++ ": .ftz, .NaN, .xorsign and .abs apply only to .f32")
        else
          let checkOperands (c : Option LAtom) : Except DecodeError Form :=
            if !(isRegister dst && Sem.canWrite t dst && srcs.all fun s => isValue s && Sem.canRead t s) then
              invalid (op ++ ": an operand does not fit the type")
            else if i.guarded && !Sem.guardSafe dst then
              unsupported (op ++ ": a guarded write to a component of a vector register")
            else
              match srcs with
              | a :: b :: _ => .ok ⟨has "ftz", has "NaN", has "xorsign", has "abs", t, dst, a, b, c⟩
              | _           => invalid (op ++ ": two or three sources are expected")
          match srcs with
          | [_, _] =>
            if has "xorsign" != has "abs" then
              invalid (op ++ ": with two sources .xorsign and .abs go together")
            else checkOperands none
          | [_, _, c] =>
            if t == .f64 then invalid (op ++ ": three sources apply only to .f32")
            else if has "xorsign" then invalid (op ++ ": .xorsign does not go with three sources")
            else checkOperands (some c)
          | _ => invalid (op ++ ": two or three sources are expected")
    | _, _ => invalid (op ++ ": one type and three or four operands, each a register or a value, are expected")

def decode (dir : Dir) (i : LInstr) : Except DecodeError Form := (parse dir i).bind (checked Form.typed)

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {dir : Dir} {i : LInstr} {f : Form} (h : decode dir i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## Versions and targets

"`min.NaN` introduced in PTX ISA version 7.0", "requires `sm_80` or higher";
"`min.xorsign.abs` introduced in PTX ISA version 7.2", "requires `sm_86` or higher"; "`min`
with three input arguments introduced in PTX ISA version 8.8", "requires `sm_100` or
higher"; and the same of `max`. "`min.f64` requires `sm_13` or higher" is the feature of the
type. -/

/-- The feature of `.NaN`: `min.NaN`, `max.NaN`. -/
def nanFeature (dir : Dir) : Feature := ⟨dir.opcode ++ ".NaN"⟩

/-- The feature of `.xorsign.abs`: `min.xorsign.abs`, `max.xorsign.abs`. -/
def xorsignFeature (dir : Dir) : Feature := ⟨dir.opcode ++ ".xorsign.abs"⟩

/-- The feature of three sources: `min with three input arguments`, and so for `max`. -/
def threeFeature (dir : Dir) : Feature := ⟨dir.opcode ++ " with three input arguments"⟩

/-- What the form needs to be available: its type; with `.NaN`, with `.xorsign.abs`, and
with three sources, the feature of each. -/
def features (dir : Dir) (f : Form) : List Feature :=
  f.t.feature?.toList ++ (if f.nan then [nanFeature dir] else []) ++
    (if f.xorsign then [xorsignFeature dir] else []) ++
    (if f.c.isSome then [threeFeature dir] else [])

/-! ## The value -/

/-- The comparison of the semantics block, for two values that are not NaNs: the first is
the result. For `max`, `(x > y) ? x : y` with "+0.0 > -0.0 here"; for `min`,
`(x < y) ? x : y` with "-0.0 < +0.0 here". -/
def firstF : Dir → FVal → FVal → Bool
  | .max, x, y => y.lt x || (x == .zero false && y == .zero true)
  | .min, x, y => x.lt y || (x == .zero true && y == .zero false)

/-- `max_num` (`min_num`), and with `nan` `max_nan` (`min_nan`), of two values: with `nan` a
NaN if either is one; without, of two NaNs a NaN, of a NaN and a number the number; of two
numbers the one the comparison picks. -/
def two (dir : Dir) (nan : Bool) (x y : FVal) : FVal :=
  if nan && (x.isNaN || y.isNaN) then .nan
  else
    match x, y with
    | .nan, y => y
    | x, .nan => x
    | x, y    => if firstF dir x y then x else y

/-- The value with the sign `neg` (`setSignBit`). A NaN stays a NaN. -/
def withSign (neg : Bool) : FVal → FVal
  | .nan      => .nan
  | .inf _    => .inf neg
  | .zero _   => .zero neg
  | .finite q => .finite (if neg then -q.abs else q.abs)

/-- A source as the block takes it: flushed with `ftz` ("flushes subnormal inputs ... to
sign-preserving zero"), then made non-negative with `abs` (`a = |a|`). -/
def input (fmt : FloatFormat) (ftz abs : Bool) (x : Nat) : FVal :=
  let v := fmt.decodeNat x
  let v := if ftz then flush fmt v else v
  if abs then v.abs else v

/-- **The semantics block**, for the encodings `a`, `b` and, if present, `c` of the sources:
each source flushed with `ftz` and made non-negative with `abs`; `two_inputs` of the first
two, and then of that and the third; with `xorsign`, two sources and a result that is not a
NaN, the sign of the result is the exclusive or of the sign bits of `a` and `b`. A NaN
stands for the NaN the instruction writes (`result`). -/
def valueOf (dir : Dir) (fmt : FloatFormat) (ftz nan xorsign abs : Bool) (a b : Nat)
    (c : Option Nat) : FVal :=
  let d := two dir nan (input fmt ftz abs a) (input fmt ftz abs b)
  let d := match c with
    | some c => two dir nan d (input fmt ftz abs c)
    | none   => d
  if xorsign && c.isNone && !d.isNaN then withSign (fmt.signField a != fmt.signField b) d else d

/-- The value of a form for the bits of its sources, in order. -/
def value (dir : Dir) (f : Form) (xs : List (BitVec f.t.width)) : FVal :=
  match formatOf f.t, xs with
  | some fmt, a :: b :: rest =>
    valueOf dir fmt f.ftz f.nan f.xorsign f.abs a.toNat b.toNat (rest.head?.map BitVec.toNat)
  | _, _ => .nan

/-- Write the value: a NaN, with `.NaN` or without, is the one the oracle chooses
(`writeFloat`), and another value its encoding. -/
def result (f : Form) (v : FVal) : Prog Eff Unit := writeFloat f.t f.dst v

def exec (dir : Dir) (f : Form) : Prog Eff Control :=
  (Sem.readAll f.t .exact f.sources).bind fun xs =>
    (result f (value dir f xs)).bind fun _ => Prog.pure Control.next

private theorem ite_isNaN (p : Prop) [Decidable p] (v w : FVal) :
    (if p then v else w).isNaN = if p then v.isNaN else w.isNaN := by
  split <;> rfl

/-- `two` is a NaN exactly where the block says: with `nan` where either is one, without
where both are. -/
theorem two_isNaN (dir : Dir) (nan : Bool) (x y : FVal) :
    (two dir nan x y).isNaN = if nan then x.isNaN || y.isNaN else x.isNaN && y.isNaN := by
  unfold two
  by_cases h : (nan && (x.isNaN || y.isNaN)) = true
  · rw [if_pos h]
    cases nan <;> cases x <;> cases y <;> simp_all [FVal.isNaN]
  · rw [if_neg h]
    cases nan <;> cases x <;> cases y <;> dsimp only <;> (try simp only [ite_isNaN]) <;>
      simp_all [FVal.isNaN]

/-- `.ftz` and `.abs` make no source a NaN and none not. -/
theorem input_isNaN (fmt : FloatFormat) (ftz abs : Bool) (x : Nat) :
    (input fmt ftz abs x).isNaN = (fmt.decodeNat x).isNaN := by
  have hflush (v : FVal) : (flush fmt v).isNaN = v.isNaN := by
    unfold flush
    split
    · next h => cases v <;> simp_all [isTiny, FVal.isNaN]
    · rfl
  have habs (v : FVal) : v.abs.isNaN = v.isNaN := by cases v <;> rfl
  unfold input
  cases ftz <;> cases abs <;> simp only [hflush, habs, Bool.false_eq_true, ↓reduceIte]

theorem withSign_isNaN (neg : Bool) (v : FVal) : (withSign neg v).isNaN = v.isNaN := by
  cases v <;> rfl

/-- **When the result is a NaN.** With `.NaN`, where a source is a NaN; without, where every
source is one. -/
theorem valueOf_isNaN (dir : Dir) (fmt : FloatFormat) (ftz nan xorsign abs : Bool) (a b : Nat)
    (c : Option Nat) :
    (valueOf dir fmt ftz nan xorsign abs a b c).isNaN =
      let n (x : Nat) : Bool := (fmt.decodeNat x).isNaN
      if nan then n a || n b || c.any n else n a && n b && c.all n := by
  have hif (p : Bool) (v w : FVal) (h : w.isNaN = v.isNaN) :
      (if p = true then w else v).isNaN = v.isNaN := by
    cases p <;> simp [h]
  unfold valueOf
  cases c with
  | none =>
    simp only
    rw [hif _ _ _ (withSign_isNaN _ _), two_isNaN, input_isNaN, input_isNaN]
    cases nan <;> simp
  | some c =>
    simp only
    rw [hif _ _ _ (withSign_isNaN _ _), two_isNaN, two_isNaN, input_isNaN, input_isNaN,
      input_isNaN]
    cases nan <;> simp [Bool.or_assoc, Bool.and_assoc]

/-! ## What executing it does

The value is `value dir f xs` for the bits `xs` of the sources. A value that is not a NaN is
written as its encoding; that it has one is a hypothesis here (it has: it is a source, or
one with its sign changed). For a NaN, with `.NaN` or without, the bits are the answer of
the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What the instruction does, for a result that is not a NaN.** If the sources read as
`xs`, the destination can be written, and the value has the encoding `n`, the program has
one behaviour: the destination is set to `n`, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (dir : Dir) (f : Form) {fmt : FloatFormat}
    {xs : List (BitVec f.t.width)} {n : Nat} (hf : formatOf f.t = some fmt)
    (hr : Interp.ReadsAll d id f.t s .exact f.sources xs) (hw : Interp.Writes d id f.t f.dst s)
    (hv : value dir f xs ≠ .nan) (hn : fmt.encode? (value dir f xs) = some n) :
    Interp.Behaves d id (exec dir f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [Interp.behaves_readAll_bind hr]
  unfold result
  rw [behaves_writeFloat_bind hf hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What the instruction does, for a NaN**, with `.NaN` or without. The oracle is asked for
the bits; if its answer is a NaN of the type, the destination is set to the answer, the
answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (dir : Dir) (f : Form) {fmt : FloatFormat}
    {xs : List (BitVec f.t.width)} {bits : BitVec f.t.width}
    (hf : formatOf f.t = some fmt) (hr : Interp.ReadsAll d id f.t s .exact f.sources xs)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value dir f xs = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hbits : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec dir f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [Interp.behaves_readAll_bind hr]
  unfold result
  rw [hv, behaves_writeFloat_nan_bind hf hask hbits hw]
  exact Interp.behaves_pure _ _

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (dir : Dir) (f : Form) {fmt : FloatFormat}
    {xs : List (BitVec f.t.width)} {bits : BitVec f.t.width}
    (hf : formatOf f.t = some fmt) (hr : Interp.ReadsAll d id f.t s .exact f.sources xs)
    (hv : value dir f xs = .nan) (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hbits : isNaNBits f.t bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec dir f) s out := by
  unfold exec
  rw [Interp.behaves_readAll_bind hr]
  unfold result
  rw [hv]
  exact not_behaves_writeFloat_nan_bind hf hask hbits _ out

end Laws

end MinMaxFloat

end Instructions

end PTX
