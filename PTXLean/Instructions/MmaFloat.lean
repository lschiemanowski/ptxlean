module

public import PTXLean.Instructions.Mma
public import PTXLean.Instructions.Floats

/-!
# `mma.sync` with half-precision elements (PTX ISA 9.7.16.5)

```
mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 d, a, b, c;
```

`D = A B + C` for a 16x16 matrix `A` and a 16x8 matrix `B` of `.f16` elements and 16x8
matrices `C` and `D` of `.f32` elements, by the 32 threads of a warp. It is a form of
`mma` with a file of its own, as the floating-point `add` has: its fragments and its
result are other than those of the integer form (`Mma.lean`). Who takes part is the same:
the form is aligned (`Step.alignedAt`).

## The fragments (9.7.16.5.8)

For a thread at lane `l`, with `g = l / 4` and `t = l % 4`:

* `a` is four registers of 32 bits with two elements each, the first in the low half:
  `a_i` is `A[g + (8 if i is 2, 3, 6 or 7)][2 t + i % 2 + (8 if i >= 4)]`;
* `b` is two such registers: `b_i` is `B[2 t + i % 2 + (8 if i >= 2)][g]`;
* `c` and `d` are four registers of 32 bits with one `.f32` element each, laid out as in
  the integer form.

So `A[r][k]` is with lane `4 (r % 8) + (k % 8) / 2`, in register `r / 8 + 2 (k / 8)`, half
`k % 2`, and `B[k][j]` is with lane `4 j + (k % 8) / 2`, in register `k / 8`, half `k % 2`.

## The result

"Element-wise multiplication of matrix A and B is performed with at least single
precision. When `.ctype` or `.dtype` is `.f32`, accumulation of the intermediate values is
performed with at least single precision. [...] The accumulation order, rounding and
handling of subnormal inputs are unspecified." That fixes no number, and gives no rule
for the error of one addition from which a bound could be had. So each element of `D` is
32 bits the oracle chooses, and what the oracle is held to is what the launch lists about
the device (`Launch.accuracy`, under the name `contract`; `docs/design.md`, 8.6):

* nothing listed: any 32 bits. This is the reading from the spec alone;
* a bound `β` listed, and an element whose sixteen products and accumulator are all
  numbers that are not subnormal, with a sum of magnitudes `S` so small that `S (1 + β)`
  is a number of the format: a number `d` with `|d - (the exact sum)| <= β S`;
* otherwise any 32 bits: with a NaN, an infinity or a subnormal number among the inputs,
  or a sum that could leave the format, the bound says nothing.

The scale is the sum of the magnitudes and not the result: on the device a small term is
lost when large ones cancel (`2^30 - 2^30 + 1` gives 0).

## Operands

As `ptxas` of CUDA 13.2 has them: `a` and `b` are `.b32` or `.f16x2` registers,
whole or components of vector registers; `d` is `.f32` or `.b32` registers; `c` is such
registers. Not defined: a constant among `c` (one written as `0f...`; `ptxas` takes no
other), the bit bucket or a component of a vector register in `d`, and a whole vector
register in place of a list. A destination twice is undefined behaviour (6.4.3).

## Evidence

From the spec. The forms are compared with `ptxas` (`scripts/probes/instructions.sh`,
section `mma`, the probes `mmaf-*`). On an RTX 5090 (`scripts/probes/mma.py`): the layout,
by matrices with one element each whose product is exact; and that the results lie within
`2^-21` of the sum of the magnitudes, for matrices of several kinds. That number is
measured and not derived (the largest seen is `2^-22.2`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MmaFloat

/-- `mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 d, a, b, c`. -/
structure Form where
  /-- Four destinations. -/
  d : List LAtom
  /-- Four registers with two elements of A each. -/
  a : List LAtom
  /-- Two registers with two elements of B each. -/
  b : List LAtom
  /-- Four accumulators. -/
  c : List LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written, and there are as many as the shape
has. -/
def Form.typed (f : Form) : Bool :=
  f.d.length == 4 && f.a.length == 4 && f.b.length == 2 && f.c.length == 4 &&
    f.d.all (Sem.canWrite .b32 ·) && (f.a ++ f.b ++ f.c).all (Sem.canRead .b32 ·)

/-- The instruction is this form of `mma`: the shape `.m16n8k16` with the types
`.f32.f16.f16.f32`. -/
def claims (i : LInstr) : Bool :=
  i.mods.filter (Mma.typeMods.contains ·) == ["f32", "f16", "f16", "f32"] &&
    i.mods.filter (Mma.shapes.contains ·) == ["m16n8k16"]

/-- A register of the type of the elements, `.b32` or `.f16x2`, whole or a component. -/
def isElements : LAtom → Bool
  | .reg r _ => r.type.base == .b32 || r.type.base == .f16x2
  | _        => false

/-- A register of the type of the accumulators, `.f32` or `.b32`, whole or a component. -/
def isAccumulator : LAtom → Bool
  | .reg r _ => r.type.base == .f32 || r.type.base == .b32
  | _        => false

/-- A whole vector register where a list in braces is expected, and whether its elements
have a type the list could have. -/
def vectorOf (ok : LAtom → Bool) : LOperand → Option Bool
  | .atom a => if isVector a then some (ok a) else none
  | _       => none

/-- A constant written as the encoding of a single-precision number (`0f...`). -/
def isSingleConstant : LAtom → Bool
  | .imm (.f32 _) => true
  | _             => false

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  (Mma.header i).bind fun _ =>
    if i.mods.filter (fun m => m == "row" || m == "col") != ["row", "col"] then
      invalid "mma: the layouts of this shape are .row.col"
    else
      match i.operands with
      | [d, a, b, c] =>
        let vectors := [vectorOf isAccumulator d, vectorOf isElements a, vectorOf isElements b,
          vectorOf isAccumulator c]
        if vectors.any (· == some false) then
          invalid "mma: a vector register whose elements do not have the type of the operand"
        else if vectors.any (· == some true) then
          unsupported "mma: a whole vector register in place of a list of registers"
        else
          match d, a, b, c with
          | .braces ds, .braces as, .braces bs, .braces cs =>
            if ds.length != 4 || as.length != 4 || bs.length != 2 || cs.length != 4 then
              invalid "mma: four destinations, four registers of A, two of B and four accumulators are expected"
            else if !ds.all fun x => x == .bucket || (isAccumulator x && Sem.canWrite .b32 x) then
              invalid "mma: a destination is not a register of type .f32 or .b32"
            else if !(as ++ bs).all fun x => isElements x && Sem.canRead .b32 x then
              invalid "mma: the elements are in registers of type .b32 or .f16x2"
            else if !cs.all fun x => isSingleConstant x || (isAccumulator x && Sem.canRead .b32 x) then
              invalid "mma: an accumulator is not a register of type .f32 or .b32"
            else if cs.any isSingleConstant then
              unsupported "mma: a constant as an accumulator"
            else if ds.any (· == .bucket) then
              unsupported "mma: the bit bucket as a destination"
            else if !ds.all Sem.guardSafe then
              unsupported "mma: a component of a vector register as destination"
            else .ok ⟨ds, as, bs, cs⟩
          | _, _, _, _ => invalid "mma: lists of registers in braces are expected"
      | _ => invalid "mma: a destination and three sources are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- `mma` with `.f16` elements and the shape `.m16n8k16`: PTX ISA 7.0, `sm_80`. -/
def feature : Feature := ⟨"mma.sync with .f16 elements and shape .m16n8k16"⟩

def features (_ : Form) : List Feature := [feature]

/-! ## The matrices, from what the lanes brought

A thread brings its ten registers, as numbers: four of A, two of B, four of C. -/

/-- Element `i` of the two a register of 32 bits holds, the first in the low half. -/
def half (w i : Nat) : Nat := w / 65536 ^ i % 65536

/-- The bits of `A[r][k]`: with lane `4 (r % 8) + (k % 8) / 2`, in register
`r / 8 + 2 (k / 8)`, half `k % 2`. -/
def bitsA (table : Nat → Option (List Nat)) (r k : Nat) : Nat :=
  half (Mma.at_ table (4 * (r % 8) + k % 8 / 2) (r / 8 + 2 * (k / 8))) (k % 2)

/-- The bits of `B[k][j]`: with lane `4 j + (k % 8) / 2`, in register `k / 8` of B, which is
place `4 + k / 8` of the ten, half `k % 2`. -/
def bitsB (table : Nat → Option (List Nat)) (k j : Nat) : Nat :=
  half (Mma.at_ table (4 * j + k % 8 / 2) (4 + k / 8)) (k % 2)

/-- The number an input stands for, if the bound speaks of it: a zero, or a number that is
not subnormal. Not a NaN, an infinity or a subnormal number. -/
def regular (fmt : FloatFormat) (c : Nat) : Option Rat :=
  match fmt.decodeNat c with
  | .zero _   => some 0
  | .finite q => if q.abs < pow2 fmt.emin then none else some q
  | _         => none

/-- **The terms of the `i`-th element of D of the thread at `lane`**: the sixteen products
of its row of A and its column of B, and its own element of C (place `6 + i` of what it
brought), as numbers; nothing if one of the inputs is not `regular`. -/
def terms? (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat)) (i : Nat) :
    Option (List Rat) :=
  ((List.range 16).mapM fun k =>
      (regular .binary16 (bitsA table (Mma.rowOf lane i) k)).bind fun a =>
        (regular .binary16 (bitsB table k (Mma.colOf lane i))).map fun b => a * b).bind fun ps =>
    (regular .binary32 (own.getD (6 + i) 0)).map fun c => ps ++ [c]

/-- The 32 bits `v` are a result that the bound `β` allows for these terms: with `S` the
sum of their magnitudes, a number at most `β S` from their sum. If `S (1 + β)` is beyond
the format the bound says nothing. -/
def within (β : Rat) (ts : List Rat) (v : Nat) : Bool :=
  let exact := ts.foldl (· + ·) 0
  let S := ts.foldl (fun acc t => acc + t.abs) 0
  if S * (1 + β) ≤ FloatFormat.binary32.maxFinite then
    match (FloatFormat.binary32.decodeNat v).toRat? with
    | some d => decide ((d - exact).abs ≤ β * S)
    | none   => false
  else true

/-- **What the oracle is held to for an element**: to the bound, if the launch lists one
and the terms are numbers it speaks of; else to nothing. -/
def allowed (bound : Option Rat) (ts : Option (List Rat)) (v : Nat) : Bool :=
  match bound, ts with
  | some β, some ts => within β ts v
  | _, _            => true

/-- The name under which a launch lists the bound for this form (`Launch.accuracy`). -/
def contract : String := "mma.sync.f32.f16.f16.f32"

/-! ## The three programs -/

/-- The qualifiers as numbers. All threads are at the same instruction, so they agree. -/
def key : List Nat := [16, 8, 16, 32, 16, 16, 32]

/-- On what terms a thread meets the others: the whole warp. -/
def meets (_ : Form) : Prog Eff Meet := .pure { key := key, mask := 0xffffffff }

/-- What a thread brings: its registers of A, of B, and of C. -/
def offer (f : Form) : Prog Eff (List Nat) :=
  (Sem.readAll .b32 .exact (f.a ++ f.b ++ f.c)).bind fun vs => .pure (vs.map (·.toNat))

/-- The oracle chooses the elements with these numbers, one after the other, each as the
bound allows. -/
def results (bound : Option Rat) (lane : Nat) (own : List Nat)
    (table : Nat → Option (List Nat)) : List Nat → Prog Eff (List (BitVec 32))
  | []      => .pure []
  | i :: is =>
    (Sem.choose (.bits 32) fun v => allowed bound (terms? lane own table i) v.toNat = true).bind
      fun v => (results bound lane own table is).bind fun vs => .pure (v :: vs)

/-- The values `vs` are results the bound allows for the elements with the numbers `is`,
one for one. -/
def AllAllowed (bound : Option Rat) (lane : Nat) (own : List Nat)
    (table : Nat → Option (List Nat)) : List Nat → List (BitVec 32) → Prop
  | [], []           => True
  | i :: is, v :: vs =>
    allowed bound (terms? lane own table i) v.toNat = true ∧ AllAllowed bound lane own table is vs
  | _, _             => False

/-- What a thread does when the warp has met: it asks what the launch lists about the
device, the oracle chooses its four elements of D, and it writes them. The same
destination twice is undefined behaviour (6.4.3). -/
def accept (f : Form) (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat)) :
    Prog Eff Control :=
  if unique f.d then
    (Sem.accuracy contract).bind fun bound =>
      (results bound lane own table (List.range 4)).bind fun vs =>
        (Sem.writeAll .b32 .exact f.d vs).bind fun _ => Prog.pure Control.next
  else Sem.undefined (.violated "a vector destination with the same register twice")

/-- The form as the threads of the warp execute it together. -/
def collective (f : Form) : Collective :=
  { aligned := true, meets := meets f, offer := offer f, accept := accept f }

/-- The form is not executed by one thread. -/
def exec (_ : Form) : Prog Eff Control :=
  Sem.unsupported "mma.sync: the threads of the warp execute it together"

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What the three programs do

For the law of a step of the warp (`Instructions/Steps.lean`). -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- The terms of a form: its qualifiers, and the whole warp. -/
theorem run_meets (f : Form) (s : Exec) :
    Interp.run d id (meets f) s = .ok (⟨key, 0xffffffff⟩, s) := rfl

/-- What a form offers whose sources read as `xs`: those, as numbers. -/
theorem run_offer {s : Exec} (f : Form) {xs : List (BitVec DataType.b32.width)}
    (h : Interp.ReadsAll d id .b32 s .exact (f.a ++ f.b ++ f.c) xs) :
    Interp.run d id (offer f) s = .ok (xs.map (·.toNat), s) := by
  unfold offer
  rw [Interp.run_bind_of_ok _ _ (Interp.run_readAll h)]
  rfl

/-- Thirty-two bits, as a number, are an answer the oracle can give for them. -/
theorem ofNat?_bits (v : BitVec 32) : (Code.bits 32).ofNat? v.toNat = some v := by
  show (if v.toNat < 2 ^ 32 then some (BitVec.ofNat 32 v.toNat) else none) = some v
  rw [if_pos v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The oracle chooses the elements**: if the oracle begins with the values `vs`, each a
result the bound allows for its element, what follows behaves as it does with `vs`, from
the state with those answers used up. -/
theorem behaves_results_bind {γ : Type} {bound : Option Rat} {lane : Nat} {own : List Nat}
    {table : Nat → Option (List Nat)} :
    ∀ (is : List Nat) (vs : List (BitVec 32)) {s : Exec} {o : List Nat},
      AllAllowed bound lane own table is vs → s.oracle = vs.map (·.toNat) ++ o →
      ∀ (f : List (BitVec 32) → Prog Eff γ) (out : Except Failure (γ × Exec)),
        Interp.Behaves d id ((results bound lane own table is).bind f) s out ↔
          Interp.Behaves d id (f vs) { s with oracle := o } out
  | [], [], s, o, _, ho, f, out => by
    have e : ({ s with oracle := o } : Exec) = s := by
      have : s.oracle = o := ho
      rw [← this]
    rw [e]
    rfl
  | i :: is, v :: vs, s, o, h, ho, f, out => by
    have hq := Interp.ask_cons (c := .bits 32) (s := s) (n := v.toNat)
      (rest := vs.map (·.toNat) ++ o) ho (ofNat?_bits v)
    refine Iff.trans ?_ (behaves_results_bind is vs
      (s := { s with oracle := vs.map (·.toNat) ++ o }) (o := o) h.2 rfl (fun ws => f (v :: ws)) out)
    have e : (results bound lane own table (i :: is)).bind f =
        (Sem.choose (.bits 32) fun (w : BitVec 32) =>
            allowed bound (terms? lane own table i) w.toNat = true).bind
          fun w => (results bound lane own table is).bind fun ws => f (w :: ws) :=
      (Prog.bind_assoc _ _ f).trans (congrArg _ (funext fun w => Prog.bind_assoc _ _ f))
    exact (iff_of_eq (congrArg (fun p => Interp.Behaves d id p s out) e)).trans
      (Interp.behaves_choose_bind hq h.1 _ out)
  | [], _ :: _, _, _, h, _, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _, _ => h.elim

/-- A number the oracle gave for thirty-two bits is those bits. -/
theorem toNat_of_ofNat?_bits {n : Nat} {v : BitVec 32} (h : (Code.bits 32).ofNat? n = some v) :
    v.toNat = n := by
  have h' : (if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none) = some v := h
  split at h'
  · next hlt =>
    cases h'
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  · cases h'

/-- **The elements were chosen within the bound**: where the choice of the elements and
what follows it behave at all, the oracle began with a value for each element that the
bound allows. This is the converse of `behaves_results_bind`: the oracle is held to the
question (`Interp.Behaves`), so nothing has to be assumed about its answers. -/
theorem behaves_results_inv {γ : Type} {bound : Option Rat} {lane : Nat} {own : List Nat}
    {table : Nat → Option (List Nat)} :
    ∀ (is : List Nat) {s : Exec} (f : List (BitVec 32) → Prog Eff γ)
      {out : Except Failure (γ × Exec)},
      Interp.Behaves d id ((results bound lane own table is).bind f) s out →
      ∃ (vs : List (BitVec 32)) (o : List Nat),
        AllAllowed bound lane own table is vs ∧ s.oracle = vs.map (·.toNat) ++ o
  | [], s, _, _, _ => ⟨[], s.oracle, trivial, rfl⟩
  | i :: is, s, f, out, h => by
    have e : (results bound lane own table (i :: is)).bind f =
        (Sem.choose (.bits 32) fun (w : BitVec 32) =>
            allowed bound (terms? lane own table i) w.toNat = true).bind
          fun w => (results bound lane own table is).bind fun ws => f (w :: ws) :=
      (Prog.bind_assoc _ _ f).trans (congrArg _ (funext fun w => Prog.bind_assoc _ _ f))
    rw [e] at h
    obtain ⟨v, s1, hask, hok, h1⟩ := Interp.behaves_choose_bind_inv _ h
    obtain ⟨n, rest, ho, hx, rfl⟩ := Interp.ask_inv hask
    obtain ⟨vs, o, hall, ho1⟩ := behaves_results_inv is (fun ws => f (v :: ws)) h1
    have ho1' : rest = vs.map (·.toNat) ++ o := ho1
    have hn : BitVec.toNat (v : BitVec 32) = n := toNat_of_ofNat?_bits hx
    refine ⟨(v : BitVec 32) :: vs, o, ⟨hok, hall⟩, ?_⟩
    rw [ho, ho1', ← hn]
    rfl

/-- **What the accept was given.** Where the accept behaves at all, the oracle began with
four values that the bound the launch lists allows for the four elements. -/
theorem behaves_accept_inv {s : Exec} (f : Form) (lane : Nat) (own : List Nat)
    (table : Nat → Option (List Nat)) {out : Except Failure (Control × Exec)}
    (hu : unique f.d = true) (h : Interp.Behaves d id (accept f lane own table) s out) :
    ∃ (vs : List (BitVec 32)) (o : List Nat),
      AllAllowed (s.machine.launch.accuracy.lookup contract) lane own table (List.range 4) vs ∧
        s.oracle = vs.map (·.toNat) ++ o := by
  unfold accept at h
  rw [if_pos hu, Interp.behaves_accuracy_bind] at h
  exact behaves_results_inv _ _ h

/-- **What the accept does.** If no destination is there twice, the launch lists `bound`
for the form, and the oracle begins with four values that the bound allows for the four
elements: the destinations are set to them, those answers are used up, and control goes
on. -/
theorem behaves_accept {s : Exec} (f : Form) (lane : Nat) (own : List Nat)
    (table : Nat → Option (List Nat)) {bound : Option Rat} {vs : List (BitVec 32)}
    {o : List Nat} (hu : unique f.d = true)
    (hb : s.machine.launch.accuracy.lookup contract = bound)
    (hok : AllAllowed bound lane own table (List.range 4) vs)
    (ho : s.oracle = vs.map (·.toNat) ++ o)
    (hw : ∀ a ∈ f.d, Interp.Writes d id .b32 a { s with oracle := o }) :
    Interp.Behaves d id (accept f lane own table) s
      (.ok (.next, Interp.setDests id .b32 f.d vs { s with oracle := o })) := by
  unfold accept
  rw [if_pos hu, Interp.behaves_accuracy_bind, hb]
  refine (behaves_results_bind _ _ hok ho _ _).mpr ?_
  exact (Interp.behaves_writeAll_bind (t := .b32) f.d vs hw _ _).mpr (Interp.behaves_pure _ _)

end Laws

/-! ## The bound, with the numbers

What `allowed` says of a result, in exact arithmetic: for the numbers the inputs stand
for. `PTXLean/Reals/Mma.lean` says the same over the reals. -/

/-- The sum of the terms, and the sum of their magnitudes. -/
def total (ts : List Rat) : Rat := ts.foldl (· + ·) 0
def magnitude (ts : List Rat) : Rat := ts.foldl (fun acc t => acc + t.abs) 0

/-- **A result within the bound is a number close to the sum**: if the sum of the
magnitudes `S` is so small that `S (1 + β)` is within the format, a result that `within`
allows is a number `d` with `|d - (the sum)| <= β S`. -/
theorem within_bound {β : Rat} {ts : List Rat} {v : Nat} (h : within β ts v = true)
    (hS : magnitude ts * (1 + β) ≤ FloatFormat.binary32.maxFinite) :
    ∃ d : Rat, (FloatFormat.binary32.decodeNat v).toRat? = some d ∧
      (d - total ts).abs ≤ β * magnitude ts := by
  unfold within at h
  have hS' : ts.foldl (fun acc t => acc + t.abs) 0 * (1 + β) ≤ FloatFormat.binary32.maxFinite := hS
  simp only [hS', ↓reduceIte] at h
  cases hd : (FloatFormat.binary32.decodeNat v).toRat? with
  | none => rw [hd] at h; cases h
  | some q =>
    rw [hd] at h
    exact ⟨q, rfl, of_decide_eq_true h⟩

/-- A function that has a value at every element of a list has one at the list. -/
theorem mapM_some {α β : Type} (g : α → Option β) (h : α → β) :
    ∀ l : List α, (∀ a ∈ l, g a = some (h a)) → l.mapM g = some (l.map h)
  | [], _ => rfl
  | a :: l, hl => by
    rw [List.mapM_cons, hl a List.mem_cons_self,
      mapM_some g h l fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    rfl

/-- **The terms of an element, when its inputs are numbers**: if the sixteen elements of
its row of A stand for the numbers `a k`, those of its column of B for `b k`, and its
accumulator for `c`, the terms are the products `a k * b k` and `c`. -/
theorem terms?_eq {lane : Nat} {own : List Nat} {table : Nat → Option (List Nat)} {i : Nat}
    {a b : Nat → Rat} {c : Rat}
    (ha : ∀ k < 16, regular .binary16 (bitsA table (Mma.rowOf lane i) k) = some (a k))
    (hb : ∀ k < 16, regular .binary16 (bitsB table k (Mma.colOf lane i)) = some (b k))
    (hc : regular .binary32 (own.getD (6 + i) 0) = some c) :
    terms? lane own table i = some ((List.range 16).map (fun k => a k * b k) ++ [c]) := by
  unfold terms?
  rw [mapM_some _ (fun k => a k * b k) _ (fun k hk => by
    have hk' := List.mem_range.mp hk
    rw [ha k hk', hb k hk']
    rfl), hc]
  rfl

/-- **The bound for an element of D.** If the launch lists the bound `β`, the inputs of
the element stand for the numbers `a k`, `b k` and `c`, and the sum of the magnitudes of
its terms is small enough: a result the oracle is allowed is a number `d` with
`|d - (a 0 b 0 + ... + a 15 b 15 + c)| <= β (|a 0 b 0| + ... + |a 15 b 15| + |c|)`. -/
theorem allowed_bound {β : Rat} {lane : Nat} {own : List Nat} {table : Nat → Option (List Nat)}
    {i v : Nat} {a b : Nat → Rat} {c : Rat}
    (ha : ∀ k < 16, regular .binary16 (bitsA table (Mma.rowOf lane i) k) = some (a k))
    (hb : ∀ k < 16, regular .binary16 (bitsB table k (Mma.colOf lane i)) = some (b k))
    (hc : regular .binary32 (own.getD (6 + i) 0) = some c)
    (h : allowed (some β) (terms? lane own table i) v = true)
    (hS : magnitude ((List.range 16).map (fun k => a k * b k) ++ [c]) * (1 + β) ≤
      FloatFormat.binary32.maxFinite) :
    ∃ d : Rat, (FloatFormat.binary32.decodeNat v).toRat? = some d ∧
      (d - total ((List.range 16).map (fun k => a k * b k) ++ [c])).abs ≤
        β * magnitude ((List.range 16).map (fun k => a k * b k) ++ [c]) := by
  rw [terms?_eq ha hb hc] at h
  exact within_bound h hS

end MmaFloat

end Instructions

end PTX
