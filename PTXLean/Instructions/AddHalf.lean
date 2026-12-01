module

public import PTXLean.Instructions.AddFloat

/-!
# `add`, half precision (9.7.4.1)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `add{.rn}{.ftz}{.sat}.f16`, `add{.rn}{.ftz}{.sat}.f16x2`, `add{.rn}.bf16` and `add{.rn}.bf16x2`, with `.rn` or without; sources are registers or components of a vector register | a component of a vector register as destination |

"Performs addition and writes the resulting value into a destination register. For
`.f16x2` and `.bf16x2` instruction type, forms input vectors by half word values from
source operands. Half-word operands are then added in parallel to produce `.f16x2` or
`.bf16x2` result in destination."

**One element** is the addition of `Instructions/AddFloat.lean` in the format of the
element, binary16 for `.f16` and the 16-bit format with 8 exponent bits for `.bf16`: the
exact sum of the two values, rounded once to nearest, with `.ftz` the inputs and the
result flushed and with `.sat` the result clamped to `[0, 1]` (`AddFloat.valueOf`).

**A packed type** has two elements, element 0 in the low 16 bits (`a[0:15]` in the spec).
The instruction takes its operands apart (`DataType.lane`), adds element by element, and
writes the results as one value (`values`, `writeFloats`). An element does not depend on
the other one. The scalar types go the same way, with one element.

**A NaN** in an element is asked of the oracle, once for the instruction: its answer is
the whole value, in which that element is some NaN and the other one, if it is not a NaN,
is the encoding of its sum (`fitsValues`). "Half-precision instructions return an
unspecified NaN" (9.7.4). With `.sat` there is no NaN, and nothing is asked. On an
RTX 5090 the NaN is `0x7fff`, in both formats.

**Without `.rn`** the instruction "may be optimized aggressively by the code optimizer",
as the single-precision one: the assembler has a choice at the instruction, and where it
chose to fuse and the operand holds the exact products a
multiplication of the same type left there, each element rounds its product plus the
other operand (`fused`, `fusedSum`). The choice is one for both elements, which is what
`ptxas` does (`scripts/probes/fusion-packed.py`). The launch lists the choices the
assembler may make at the instruction; where it lists several, the oracle says which
each time the instruction runs (`behaves_exec_asked`), as for the single-precision `add`. The
products are those of a half-precision `mul` without `.rn` (`Instructions/MulHalf.lean`);
an operand that holds the product of a `mul.f32`, or of a `mul` of the other
half-precision format, is not fused: the mark of a product names its type (`fusionTag`).
Without the optimizer nothing is fused (`fused_zero`).

**Registers.** "For `.f16` instruction type, operands `d`, `a` and `b` have `.f16` or
`.b16` type. For `.f16x2` instruction type, operands `d`, `a` and `b` have `.b32` type.
For `.bf16` instruction type, operands `d`, `a`, `b` have `.b16` type. For `.bf16x2`
instruction type, operands `d`, `a`, `b` have `.b32` type." An `.f16x2` register is
accepted for `.f16x2` too: 9.7.4 says the instructions "operate on `.f16` and `.f16x2`
register operands", the core's rule for a fundamental type gives it, and `ptxas` takes it.

**Version and target.** The `.f16` and `.f16x2` forms are older than PTX 7.0 and require
"`sm_53` or higher". That is more than their type needs, which a register can have on any
target, so the forms name a feature for it, the one `ptxas` has for half-precision
arithmetic (`halfFeature`). "`add{.rnd}.bf16` and `add{.rnd}.bf16x2` introduced in PTX ISA
version 7.8" and require "`sm_90` or higher"; those forms name the features `add.bf16` and
`add.bf16x2`, as `ptxas` calls them.

Follows `ptxas` where it is narrower than the text of the spec: a special register is not
a source, the bit bucket is not a destination, and a constant is not a source. Stricter
than `ptxas`, which accepts `.sat` twice.

A component of a vector register as destination is not defined, because writes to a
component by other instructions do not always do on the device what the spec says
(`docs/deviations.md`, D1 and D2), and this one was not compared with it.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/AddHalf.lean`); the values of the four types, with
`.ftz` and `.sat`, against an RTX 5090 with the module assembled by `ptxas -O0`
(`Tests/Instructions/AddHalfGpu.lean`); the program on random programs
(`lake exe instrfuzz`), where the oracle is answered as the device answers.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AddHalf

/-- `add.t dst, a, b`, with `.ftz` and `.sat` if set. `rounded` says that the instruction
names its rounding mode, which is `.rn`; without it the mode is to nearest too, and the
assembler may fuse the addition with a multiplication. -/
structure Form where
  rounded : Bool
  ftz : Bool
  sat : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The types of half-precision `add`. -/
def types : List DataType := [.f16, .f16x2, .bf16, .bf16x2]

def typeNames : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- The types of the 16-bit format with 8 exponent bits. They have no `.ftz` and no
`.sat`, and are from PTX 7.8. -/
def brain (t : DataType) : Bool := t == .bf16 || t == .bf16x2

/-- An `add` is one of this file's: it names one type, and that is a half-precision
one. -/
def claims (i : LInstr) : Bool :=
  match AddFloat.typeMods i with
  | [name] => typeNames.contains name
  | _      => false

/-- The operands of the form can be read and written with its type, which is one of the
four, and `.ftz` and `.sat` go with it. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && !(brain f.t && (f.ftz || f.sat)) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (AddFloat.roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  if AddFloat.flags.any fun m => (i.mods.filter (· == m)).length > 1 then
    invalid "add: a modifier twice"
  else if rnds.length > 1 then invalid "add: more than one rounding modifier"
  else if has "cc" then invalid "add: .cc does not go with a floating-point type"
  else if has "satfinite" then invalid "add: .satfinite goes with the alternate formats only"
  else if rnds.any (· != .rn) then invalid "add: .rn is the only rounding mode in half precision"
  else
    match AddFloat.typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "add: not a type"
      | some t =>
        if !types.contains t then invalid "add: a type the instruction does not have"
        else if brain t && (has "ftz" || has "sat") then
          invalid "add: .ftz and .sat do not go with .bf16 and .bf16x2"
        else if !([dst, a, b].all isRegister && Sem.canWrite t dst && Sem.canRead t a &&
            Sem.canRead t b) then
          invalid "add: an operand does not fit the type"
        else if !Sem.guardSafe dst then
          unsupported "add: a component of a vector register as destination"
        else .ok ⟨!rnds.isEmpty, has "ftz", has "sat", t, dst, a, b⟩
    | _, _ => invalid "add: one type and three operands, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `add.bf16` (PTX 7.8, `sm_90`). -/
def bf16Feature : Feature := ⟨"add.bf16"⟩

/-- The feature of `add.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16x2Feature : Feature := ⟨"add.bf16x2"⟩

/-- What the form needs to be available: its type, and the instruction with that type.
For `.f16` and `.f16x2` that is half-precision arithmetic (`halfFeature`, `sm_53`); for
the `.bf16` types the form has a feature of its own. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .bf16 then [bf16Feature] else if f.t == .bf16x2 then [bf16x2Feature]
     else [halfFeature])

/-- The values of a form for the bits of its two operands, one for each element, element
0 first: the sum of the two elements, rounded to nearest; with `ftz` the inputs and the
result flushed, with `sat` the result clamped. A NaN stands for whichever NaN the oracle
chooses. -/
def values (f : Form) (a b : BitVec f.t.width) : List FVal :=
  match formatOf f.t with
  | some fmt =>
    (List.range f.t.count).map fun i =>
      AddFloat.valueOf fmt .rn f.ftz f.sat (fmt.decode (f.t.lane a i)) (fmt.decode (f.t.lane b i))
  | none => []

/-- The values of a form without `.rn`, for the bits of its operands, what they hold
besides their bits, and the assembler's choice: for each element the sum `fusedSum`
gives, rounded to nearest; with `ftz` the result flushed, with `sat` clamped. -/
def fused (f : Form) (choice : Nat) (ea eb : Option Exact) (a b : BitVec f.t.width) :
    List FVal :=
  match formatOf f.t with
  | some fmt =>
    (List.range f.t.count).map fun i =>
      let r := roundFtz fmt .rn f.ftz
        (fusedSum fmt f.ftz (fusionTag f.t f.ftz) choice ea eb i (fmt.decode (f.t.lane a i))
          (fmt.decode (f.t.lane b i)))
      if f.sat then saturate r else r
  | none => []

/-- Write the results for two operands. A form with `.rn` writes its values. One without
asks what its operands hold and what the assembler chose, and writes the values that
gives. -/
def result (f : Form) (a b : BitVec f.t.width) : Prog Eff Unit :=
  if f.rounded then writeFloats f.t f.dst (values f a b)
  else
    (Sem.exactAt f.a).bind fun ea => (Sem.exactAt f.b).bind fun eb =>
      Sem.choice.bind fun k => writeFloats f.t f.dst (fused f k ea eb a b)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (result f a b).bind fun _ => Prog.pure Control.next

/-- Where the assembler chose no fusion, a form without `.rn` has the values of the
addition rounded to nearest. -/
theorem fused_zero (f : Form) (ea eb : Option Exact) (a b : BitVec f.t.width) :
    fused f 0 ea eb a b = values f a b := by
  unfold fused values AddFloat.valueOf
  split
  · simp only [fusedSum_plain]; rfl
  · rfl

/-- A form has a value for each element of its type. -/
theorem length_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) : (values f a b).length = f.t.count := by
  simp [values, hf]

/-- So has a form without `.rn`, under every choice. -/
theorem length_fused (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (k : Nat) (ea eb : Option Exact) (a b : BitVec f.t.width) :
    (fused f k ea eb a b).length = f.t.count := by
  simp [fused, hf]

/-- The value of element `i`. -/
theorem getElem?_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) {i : Nat} (hi : i < f.t.count) :
    (values f a b)[i]? =
      some (AddFloat.valueOf fmt .rn f.ftz f.sat (fmt.decode (f.t.lane a i))
        (fmt.decode (f.t.lane b i))) := by
  simp [values, hf, hi]

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

The values are `values f x y` for the bits of the two operands. If none of them is a NaN
they are written as their encodings side by side (`packed`); that they have encodings is
a hypothesis here. If one is a NaN the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `add.rn` does, for results none of which is a NaN.** If the sources read as `x`
and `y`, the destination can be written, and the values have the encodings `ns`, the
program has one behaviour: the destination is set to the encodings side by side, nothing
else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ns : List Nat} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (values f x y).any (·.isNaN) = false)
    (hn : (values f x y).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [behaves_writeFloats_bind hf (length_values f hf x y) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `add.rn` does, with a NaN among the results.** The oracle is asked for the
bits; if in its answer every element is a result for its value, the program has one
behaviour: the destination is set to the answer, the answer is used up, and control goes
on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) (hv : (values f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x y) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [behaves_writeFloats_nan_bind hf (length_values f hf x y) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-- With a NaN among the results, an answer of the oracle in which an element is not a
result for its value is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hv : (values f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x y) bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  exact not_behaves_writeFloats_nan_bind hf (length_values f hf x y) hv hask hfit _ out

/-- **What `add` without `.rn` does, for results none of which is a NaN.** If the sources
read as `x` and `y` and hold `ea` and `eb` besides their bits, the assembler's choice at
the instruction is `k`, the destination can be written, and the values `fused` gives have
the encodings `ns`, the program has one behaviour: the destination is set to the encodings
side by side, nothing else changes, and control goes on. -/
theorem behaves_exec_fused {s : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ea eb : Option Exact} {k : Nat} {ns : List Nat} (hr : f.rounded = false)
    (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hk : Interp.Chooses d id s k) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (fused f k ea eb x y).any (·.isNaN) = false)
    (hn : (fused f k ea eb x y).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hk.behaves_bind,
    behaves_writeFloats_bind hf (length_fused f hf k ea eb x y) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `add` without `.rn` does, with a NaN among the results.** The oracle is asked
for the bits; if in its answer every element is a result for its value, the destination
is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_fused_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} {ea eb : Option Exact} {k : Nat} (hr : f.rounded = false)
    (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hk : Interp.Chooses d id s k) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (fused f k ea eb x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (fused f k ea eb x y) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hk.behaves_bind,
    behaves_writeFloats_nan_bind hf (length_fused f hf k ea eb x y) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-! ### Where the assembler has several choices

As for the single-precision `add`: the oracle says which of the choices the launch lists
the assembler made, each time the instruction runs, one choice for both elements. That
answer comes before the one for a NaN. -/

/-- **What `add` without `.rn` does where the launch lists several choices, for results
none of which is a NaN.** If the next answer of the oracle is the place `i` in the list,
the choice `k` is the one at that place: the destination is set to the encodings of the
values `fused` gives for `k`, the answer is used up, and control goes on. -/
theorem behaves_exec_asked {s s' : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ea eb : Option Exact} {cs : List Nat} {i : (Code.below cs.length).type} {k : Nat}
    {ns : List Nat} (hr : f.rounded = false) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hc : Interp.Allows d id s cs) (h2 : 2 ≤ cs.length)
    (hask : Interp.ask (.below cs.length) s = .ok (i, s'))
    (hk : k = cs.getD ((Code.below cs.length).toNat i) 0)
    (hw : Interp.Writes d id f.t f.dst s)
    (hv : (fused f k ea eb x y).any (·.isNaN) = false)
    (hn : (fused f k ea eb x y).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s')) := by
  subst hk
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hc.behaves_choice_bind h2 hask,
    behaves_writeFloats_bind hf (length_fused f hf _ ea eb x y) hv hn (hw.of_ask hask)]
  exact Interp.behaves_pure _ _

/-- **The same with a NaN among the results.** The oracle is asked twice: for the choice,
and then for the bits; if in the second answer every element is a result for its value,
the destination is set to it. -/
theorem behaves_exec_asked_nan {s s' s'' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} {ea eb : Option Exact} {cs : List Nat}
    {i : (Code.below cs.length).type} {k : Nat}
    (hr : f.rounded = false) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hc : Interp.Allows d id s cs) (h2 : 2 ≤ cs.length)
    (hask : Interp.ask (.below cs.length) s = .ok (i, s'))
    (hk : k = cs.getD ((Code.below cs.length).toNat i) 0)
    (hw : Interp.Writes d id f.t f.dst s)
    (hv : (fused f k ea eb x y).any (·.isNaN) = true)
    (hask' : Interp.ask (.bits f.t.width) s' = .ok (bits, s''))
    (hfit : fitsValues f.t fmt (fused f k ea eb x y) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s'')) := by
  subst hk
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hc.behaves_choice_bind h2 hask,
    behaves_writeFloats_nan_bind hf (length_fused f hf _ ea eb x y) hv hask' hfit
      (hw.of_ask hask)]
  exact Interp.behaves_pure _ _

end Laws

/-! ## The scalar types

A scalar type has one element, which is the whole value: what is written is the encoding
of the one result, and what is read is the operand. -/

/-- One encoding, written as a value of 16 bits, is that encoding. -/
theorem packed_f16 (n : Nat) : packed DataType.f16 [n] = BitVec.ofNat 16 n := by
  show Bits.pack 16 16 (fun i => BitVec.ofNat 16 ([n].getD i 0)) = BitVec.ofNat 16 n
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Bits.getLsbD_pack]
  simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, hj]

theorem packed_bf16 (n : Nat) : packed DataType.bf16 [n] = BitVec.ofNat 16 n := by
  show Bits.pack 16 16 (fun i => BitVec.ofNat 16 ([n].getD i 0)) = BitVec.ofNat 16 n
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Bits.getLsbD_pack]
  simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, hj]

/-- The one element of a 16-bit value is the value. -/
theorem lane_f16 (v : BitVec DataType.f16.width) : DataType.f16.lane v 0 = v := by
  show Bits.lane 16 16 (v : BitVec 16) 0 = v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Bits.getLsbD_lane]
  simp [hj]
  rfl

theorem lane_bf16 (v : BitVec DataType.bf16.width) : DataType.bf16.lane v 0 = v := by
  show Bits.lane 16 16 (v : BitVec 16) 0 = v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Bits.getLsbD_lane]
  simp [hj]
  rfl

end AddHalf

end Instructions

end PTX
