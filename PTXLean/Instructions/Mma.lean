module

public import PTXLean.Instructions.Common

/-!
# `mma.sync`: matrix multiply and accumulate, by a warp (PTX ISA 9.7.16.5)

"Perform a MxNxK matrix multiply and accumulate operation, D = A*B+C, where the A matrix
is MxK, the B matrix is KxN, and the C and D matrices are MxN." The matrices are spread
over the registers of the 32 threads of a warp: each thread holds a fragment of each.

## What is here

One shape with integer elements:

```
mma.sync.aligned.m16n8k16.row.col{.satfinite}.s32.atype.btype.s32 d, a, b, c;
  .atype, .btype = {.u8, .s8}
```

`d` and `c` are lists in braces of four registers, `a` of two and `b` of one. Every other
shape and type of `mma`, the sparse form (`mma.sp`) and the forms with a `.kind` are not
defined here. The form with half-precision elements, `.f32.f16.f16.f32`, has a file of its
own (`MmaFloat.lean`): the spec leaves its result open ("the accumulation order, rounding
and handling of subnormal inputs are unspecified"), and the integer form is exact. What
every form of `mma` is held to before its shape and types are looked at is `header`.

## The fragments (9.7.16.5.9)

For a thread at lane `l`, with `g = l / 4` and `t = l % 4`:

* `a` holds eight elements of A, four in each register from the low byte up: `a_i` is
  `A[g + (8 if i >= 4)][4 t + i % 4]`;
* `b` holds four elements of B: `b_i` is `B[4 t + i][g]`;
* `c` and `d` hold four elements of C and D: `c_i` is `C[g + (8 if i >= 2)][2 t + i % 2]`.

So the element `A[r][k]` is with lane `4 (r % 8) + k / 4`, in register `r / 8`, byte
`k % 4`, and `B[k][j]` is with lane `4 j + k / 4`, byte `k % 4`. A thread computes its four
elements of D from what the others brought (`element`).

## The result

"The integer `mma` operation is performed with `.s32` accumulators. The `.satfinite`
qualifier indicates that on overflow, the accumulated value is limited to the range
MIN_INT32 .. MAX_INT32 [...]. If `.satfinite` is not specified, the accumulated value is
wrapped instead." The sum is taken exactly and then wrapped or limited: on the device a
sum whose parts overflow and cancel is not limited (`scripts/probes/mma.py`).

## Who takes part

"The mandatory `.aligned` qualifier indicates that all threads in the warp must execute
the same `mma` instruction. In conditionally executed code, a `mma` instruction should
only be used if it is known that all threads in the warp evaluate the condition
identically, otherwise behavior is undefined. The behavior of `mma` instruction is
undefined if all threads in the same warp do not use the same qualifiers, or if any
thread in the warp has exited."

The form is an aligned collective form (`Collective.aligned`, `Step.alignedAt`): the 32
lanes of the warp meet at this instruction, and a warp of fewer threads has no meaning
here.

## Operands

As `ptxas` of CUDA 13.2 has them, where the spec says "a vector expression" of `.b32`
registers: `a` and `b` are registers of 32 bits of any type; `d` is registers of 32 bits
that are not floating point; `c` is such registers or integer constants. A modifier twice
is refused here and accepted by `ptxas` (stricter, with the spec's syntax). Not defined:
the bit bucket or a component of a vector register in `d`, and a whole vector register in
place of a list.

## Evidence

From the spec. The forms are compared with `ptxas` (`scripts/probes/instructions.sh`,
section `mma`), and what a warp computes with an RTX 5090 (`scripts/probes/mma.py`):
the layout by matrices with one element each, the four pairs of types, wrapping and
`.satfinite`, and an accumulator that is its own destination.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Mma

/-- `mma.sync.aligned.m16n8k16.row.col{.satfinite}.s32.atype.btype.s32 d, a, b, c`. -/
structure Form where
  /-- `.satfinite`. -/
  sat     : Bool
  /-- The elements of A are `.s8`, not `.u8`. -/
  aSigned : Bool
  /-- The elements of B are `.s8`, not `.u8`. -/
  bSigned : Bool
  /-- Four destinations. -/
  d : List LAtom
  /-- Two registers with the elements of A. -/
  a : List LAtom
  /-- The register with the elements of B. -/
  b : LAtom
  /-- Four accumulators. -/
  c : List LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written, and there are as many as the shape
has. -/
def Form.typed (f : Form) : Bool :=
  f.d.length == 4 && f.a.length == 2 && f.c.length == 4 &&
    f.d.all (Sem.canWrite .b32 ·) && f.a.all (Sem.canRead .b32 ·) && Sem.canRead .b32 f.b &&
    f.c.all (Sem.canRead .b32 ·)

def shapes : List String :=
  ["m8n8k4", "m8n8k16", "m8n8k32", "m8n8k128", "m16n8k4", "m16n8k8", "m16n8k16", "m16n8k32",
   "m16n8k64", "m16n8k128", "m16n8k256"]

/-- The types an `mma` names: of D, A, B and C, in that order. -/
def typeMods : List String :=
  ["s32", "u8", "s8", "u4", "s4", "b1", "f16", "f32", "f64", "bf16", "tf32", "e4m3", "e5m2",
   "e3m2", "e2m3", "e2m1"]

/-- The modifiers of the forms that are not defined here: rounding, the operations on
single bits, the sparse form, and block scaling. -/
def otherMods : List String :=
  ["rn", "rz", "rm", "rp", "xor", "and", "popc", "sp", "sp::ordered_metadata", "kind::f8f6f4",
   "kind::mxf4", "kind::mxf4nvf4", "kind::mxf8f6f4", "block_scale", "scale_vec::1X",
   "scale_vec::2X", "scale_vec::4X", "ue8m0", "ue4m3"]

/-- A register of 32 bits that is not floating point, whole or a component. -/
def isIntRegister : LAtom → Bool
  | .reg r _ => !r.type.base.elem.isFloat
  | _        => false

/-- A whole vector register where a list in braces is expected. -/
def wholeVector : LOperand → Bool
  | .atom a => isVector a
  | _       => false

/-- What every form of `mma` is held to before its shape and its types are looked at: its
modifiers are ones `mma` has, `.sync` and `.aligned` are there, once, and there is one
shape. A form with a rounding modifier (for `.f64` only), an operation on bits, the
sparse form or block scaling is not defined. The answer is the shape and the types named,
in order. -/
def header (i : LInstr) : Except DecodeError (String × List String) :=
  let count (m : String) : Nat := (i.mods.filter (· == m)).length
  let known := ["sync", "aligned", "row", "col", "satfinite"] ++ shapes ++ typeMods ++ otherMods
  let types := i.mods.filter (typeMods.contains ·)
  if i.mods.any fun m => !known.contains m then
    invalid "mma: a modifier or a type the instruction does not have"
  else if count "sync" = 0 then invalid "mma: .sync is expected"
  else if count "aligned" = 0 then invalid "mma: .aligned is expected"
  else if count "sync" > 1 || count "aligned" > 1 || count "satfinite" > 1 then
    invalid "mma: a modifier twice"
  else
    match i.mods.filter (shapes.contains ·) with
    | []          => invalid "mma: a shape is expected"
    | _ :: _ :: _ => invalid "mma: more than one shape"
    | [shape]     =>
      if i.mods.any (["rn", "rz", "rm", "rp"].contains ·) && types != ["f64", "f64", "f64", "f64"] then
        invalid "mma: a rounding modifier with a type that is not .f64"
      else if i.mods.any (otherMods.contains ·) then
        unsupported "mma: a rounding modifier, an operation on bits, the sparse form or block scaling"
      else if types.any (fun t => !["s32", "u8", "s8", "u4", "s4", "b1"].contains t) &&
          count "satfinite" > 0 then
        invalid "mma: .satfinite with a type that is not an integer"
      else .ok (shape, types)

/-- Which form an instruction is, if it is one that is defined.

A form of another shape or type is not looked at further: it is called not defined when
its modifiers are ones `mma` has, whether or not they fit together. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let count (m : String) : Nat := (i.mods.filter (· == m)).length
  (header i).bind fun (shape, types) =>
    if shape != "m16n8k16" then unsupported "mma: a shape other than .m16n8k16"
    else if types.length != 4 then invalid "mma: four types are expected"
    else if types.any fun t => !["s32", "u8", "s8"].contains t then
      unsupported "mma: elements that are not .u8 or .s8"
    else if !(types[0]? == some "s32" && types[3]? == some "s32" &&
        types[1]? != some "s32" && types[2]? != some "s32") then
      invalid "mma: the types are .s32.atype.btype.s32, with .u8 or .s8"
    else if i.mods.filter (fun m => m == "row" || m == "col") != ["row", "col"] then
      invalid "mma: the layouts of this shape are .row.col"
    else
      match i.operands with
      | [d, a, b, c] =>
        if [d, a, c].any wholeVector then
          unsupported "mma: a whole vector register in place of a list of registers"
        else
          match d, a, b, c with
          | .braces ds, .braces as, .braces [b], .braces cs =>
            if ds.length != 4 || as.length != 2 || cs.length != 4 then
              invalid "mma: four destinations, two registers of A, one of B and four accumulators are expected"
            else if !ds.all fun x => x == .bucket || (isIntRegister x && Sem.canWrite .b32 x) then
              invalid "mma: a destination is not an integer register of 32 bits"
            else if !((b :: as).all fun x => isRegister x && Sem.canRead .b32 x) then
              invalid "mma: an element register is not a register of 32 bits"
            else if !cs.all fun x => (isIntRegister x || isConstant x) && Sem.canRead .b32 x then
              invalid "mma: an accumulator is not an integer register of 32 bits or a constant"
            else if ds.any (· == .bucket) then
              unsupported "mma: the bit bucket as a destination"
            else if !ds.all Sem.guardSafe then
              unsupported "mma: a component of a vector register as destination"
            else
              .ok ⟨count "satfinite" > 0, types[1]? == some "s8", types[2]? == some "s8",
                ds, as, b, cs⟩
          | _, _, _, _ => invalid "mma: lists of registers in braces are expected"
      | _ => invalid "mma: a destination and three sources are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- `mma` with `.u8` or `.s8` elements and the shape `.m16n8k16`: PTX ISA 7.0, `sm_80`. -/
def feature : Feature := ⟨"mma.sync with .u8/.s8 elements and shape .m16n8k16"⟩

def features (_ : Form) : List Feature := [feature]

/-! ## The matrices, from what the lanes brought

A thread brings its seven registers, as numbers: two of A, one of B, four of C. -/

/-- Element `i` of the four a register of 32 bits holds, from the low byte up, as `.s8` or
`.u8`. -/
def byte (signed : Bool) (w i : Nat) : Int :=
  let b := w / 256 ^ i % 256
  if signed && 128 ≤ b then (b : Int) - 256 else (b : Int)

/-- What the lane brought at place `k` of its seven; 0 for a lane that brought nothing,
which there is not when the warp has met. -/
def at_ (table : Nat → Option (List Nat)) (lane k : Nat) : Nat := ((table lane).getD []).getD k 0

/-- `A[r][k]`: with lane `4 (r % 8) + k / 4`, in register `r / 8`, byte `k % 4`. -/
def elemA (f : Form) (table : Nat → Option (List Nat)) (r k : Nat) : Int :=
  byte f.aSigned (at_ table (4 * (r % 8) + k / 4) (r / 8)) (k % 4)

/-- `B[k][j]`: with lane `4 j + k / 4`, byte `k % 4`. -/
def elemB (f : Form) (table : Nat → Option (List Nat)) (k j : Nat) : Int :=
  byte f.bSigned (at_ table (4 * j + k / 4) 2) (k % 4)

/-- `A[r][0] B[0][j] + ... + A[r][15] B[15][j]`, as an integer. -/
def dot (f : Form) (table : Nat → Option (List Nat)) (r j : Nat) : Int :=
  (List.range 16).foldl (fun acc k => acc + elemA f table r k * elemB f table k j) 0

/-- The sum as the `.s32` accumulator holds it: wrapped, or with `.satfinite` limited to
the range of 32 signed bits. -/
def accumulated (sat : Bool) (x : Int) : BitVec 32 :=
  if sat then BitVec.ofInt 32 (max (-(2 ^ 31)) (min (2 ^ 31 - 1) x)) else BitVec.ofInt 32 x

/-- The row and the column of the `i`-th element of C and D a thread at `lane` holds. -/
def rowOf (lane i : Nat) : Nat := lane / 4 + (if 2 ≤ i then 8 else 0)
def colOf (lane i : Nat) : Nat := 2 * (lane % 4) + i % 2

/-- **The `i`-th element of D of the thread at `lane`**: the row of A times the column of
B, plus its own element of C (place `3 + i` of what it brought). -/
def element (f : Form) (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat))
    (i : Nat) : BitVec 32 :=
  accumulated f.sat (dot f table (rowOf lane i) (colOf lane i) +
    (BitVec.ofNat 32 (own.getD (3 + i) 0)).toInt)

/-! ## The three programs -/

/-- The qualifiers as numbers. All threads are at the same instruction, so they agree. -/
def key (f : Form) : List Nat := [16, 8, 16, f.sat.toNat, f.aSigned.toNat, f.bSigned.toNat]

/-- On what terms a thread meets the others: the whole warp, with these qualifiers. -/
def meets (f : Form) : Prog Eff Meet := .pure { key := key f, mask := 0xffffffff }

/-- What a thread brings: its registers of A, of B, and of C. -/
def offer (f : Form) : Prog Eff (List Nat) :=
  (Sem.readAll .b32 .exact (f.a ++ [f.b] ++ f.c)).bind fun vs => .pure (vs.map (·.toNat))

/-- What a thread does when the warp has met: it writes its four elements of D. Every
register was read before, so an accumulator that is also a destination is the old one.
The same destination twice is undefined behaviour (6.4.3). -/
def accept (f : Form) (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat)) :
    Prog Eff Control :=
  if unique f.d then
    (Sem.writeAll .b32 .exact f.d ((List.range 4).map (element f lane own table))).bind fun _ =>
      Prog.pure Control.next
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

For the laws of a step of the warp (`Instructions/Steps.lean`). -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- The terms of a form: its qualifiers, and the whole warp. -/
theorem run_meets (f : Form) (s : Exec) :
    Interp.run d id (meets f) s = .ok (⟨key f, 0xffffffff⟩, s) := rfl

/-- What a form offers whose sources read as `xs`: those, as numbers. -/
theorem run_offer {s : Exec} (f : Form) {xs : List (BitVec DataType.b32.width)}
    (h : Interp.ReadsAll d id .b32 s .exact (f.a ++ [f.b] ++ f.c) xs) :
    Interp.run d id (offer f) s = .ok (xs.map (·.toNat), s) := by
  unfold offer
  rw [Interp.run_bind_of_ok _ _ (Interp.run_readAll h)]
  rfl

/-- **What the accept does, if no destination is there twice**: the four destinations are
set to the four elements, and control goes on. -/
theorem behaves_accept {s : Exec} (f : Form) (lane : Nat) (own : List Nat)
    (table : Nat → Option (List Nat)) (hu : unique f.d = true)
    (hw : ∀ a ∈ f.d, Interp.Writes d id .b32 a s) :
    Interp.Behaves d id (accept f lane own table) s
      (.ok (.next, Interp.setDests id .b32 f.d
        ((List.range 4).map (element f lane own table)) s)) := by
  unfold accept
  rw [if_pos hu, Interp.behaves_writeAll_bind _ _ hw]
  exact Interp.behaves_pure _ _

/-- **With the same destination twice the accept is undefined behaviour.** -/
theorem behaves_accept_twice {s : Exec} (f : Form) (lane : Nat) (own : List Nat)
    (table : Nat → Option (List Nat)) (hu : unique f.d = false) :
    Interp.Behaves d id (accept f lane own table) s
      (.error (.undefined (.violated "a vector destination with the same register twice"))) := by
  unfold accept
  simp only [hu, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Interp.admitted_fail _ _, Interp.run_fail _ _⟩

end Laws

/-! ## The matrices

What a thread computes, said with the matrices A and B of which the lanes hold the
fragments. -/

/-- What the 32 lanes brought, as the table a thread is given: lane `l` brought `x l`. -/
def tableOf (x : Nat → List Nat) : Nat → Option (List Nat) :=
  fun l => if l < warpSize then some (x l) else none

/-- **The lanes hold the fragments of `A` and `B`** (9.7.16.5.9): element `i` of the eight
of A that lane `l` holds, in its first two registers, is `A[l / 4 + (8 if i >= 4)][4 (l %
4) + i % 4]`, and element `i` of the four of B, in its third, is `B[4 (l % 4) + i][l /
4]`. -/
structure Holds (f : Form) (x : Nat → List Nat) (A B : Nat → Nat → Int) : Prop where
  a : ∀ l < 32, ∀ i < 8, byte f.aSigned ((x l).getD (i / 4) 0) (i % 4) =
    A (l / 4 + (if 4 ≤ i then 8 else 0)) (4 * (l % 4) + i % 4)
  b : ∀ l < 32, ∀ i < 4, byte f.bSigned ((x l).getD 2 0) i = B (4 * (l % 4) + i) (l / 4)

theorem elemA_of_holds {f : Form} {x : Nat → List Nat} {A B : Nat → Nat → Int}
    (h : Holds f x A B) {r k : Nat} (hr : r < 16) (hk : k < 16) :
    elemA f (tableOf x) r k = A r k := by
  have hl : 4 * (r % 8) + k / 4 < warpSize := by simp only [warpSize]; omega
  have := h.a (4 * (r % 8) + k / 4) (by omega) (4 * (r / 8) + k % 4) (by omega)
  have e1 : (4 * (r / 8) + k % 4) / 4 = r / 8 := by omega
  have e2 : (4 * (r / 8) + k % 4) % 4 = k % 4 := by omega
  have e3 : (4 * (r % 8) + k / 4) / 4 = r % 8 := by omega
  have e4 : (4 * (r % 8) + k / 4) % 4 = k / 4 := by omega
  have e5 : r % 8 + (if 4 ≤ 4 * (r / 8) + k % 4 then 8 else 0) = r := by split <;> omega
  have e6 : 4 * (k / 4) + k % 4 = k := by omega
  rw [e1, e2, e3, e4, e5, e6] at this
  unfold elemA at_ tableOf
  rw [if_pos hl]
  exact this

theorem elemB_of_holds {f : Form} {x : Nat → List Nat} {A B : Nat → Nat → Int}
    (h : Holds f x A B) {k j : Nat} (hk : k < 16) (hj : j < 8) :
    elemB f (tableOf x) k j = B k j := by
  have hl : 4 * j + k / 4 < warpSize := by simp only [warpSize]; omega
  have := h.b (4 * j + k / 4) (by omega) (k % 4) (by omega)
  have e1 : (4 * j + k / 4) % 4 = k / 4 := by omega
  have e2 : (4 * j + k / 4) / 4 = j := by omega
  have e3 : 4 * (k / 4) + k % 4 = k := by omega
  rw [e1, e2, e3] at this
  unfold elemB at_ tableOf
  rw [if_pos hl]
  exact this

theorem foldl_range_congr {g h : Nat → Int} :
    ∀ (n : Nat) (a : Int), (∀ k < n, g k = h k) →
      (List.range n).foldl (fun acc k => acc + g k) a =
        (List.range n).foldl (fun acc k => acc + h k) a
  | 0, _, _ => rfl
  | n + 1, a, hgh => by
    rw [List.range_succ, List.foldl_append, List.foldl_append,
      foldl_range_congr n a fun k hk => hgh k (by omega)]
    simp [hgh n (by omega)]

/-- **An element of D, with the matrices**: `A[r][0] B[0][j] + ... + A[r][15] B[15][j]`
plus the thread's own element of C, wrapped or limited. -/
theorem element_of_holds {f : Form} {x : Nat → List Nat} {A B : Nat → Nat → Int}
    (h : Holds f x A B) {lane i : Nat} (hl : lane < 32) (hi : i < 4) (own : List Nat) :
    element f lane own (tableOf x) i =
      accumulated f.sat
        ((List.range 16).foldl (fun acc k => acc + A (rowOf lane i) k * B k (colOf lane i)) 0 +
          (BitVec.ofNat 32 (own.getD (3 + i) 0)).toInt) := by
  have hr : rowOf lane i < 16 := by unfold rowOf; split <;> omega
  have hc : colOf lane i < 8 := by unfold colOf; omega
  unfold element dot
  rw [foldl_range_congr 16 0 fun k hk => by
    rw [elemA_of_holds h hr hk, elemB_of_holds h hk hc]]

end Mma

end Instructions

end PTX
