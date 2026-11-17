module

/-!
# Views of raw bits: definitions

Registers and memory hold untyped bits; an instruction chooses how to read them. Lean's
`BitVec` already provides the unsigned view (`BitVec.toNat`), the signed view
(`BitVec.toInt`) and the arithmetic. This file adds the three things PTX needs on top:

* `resize`: change the width of a value, chopping or extending (spec 9.4.1);
* `lane` and `pack`: the elements of a value that holds several smaller values side by side,
  as packed types, vector registers and multi-byte memory accesses do;
* `Padded`: the unused bits between such elements are zero.

Nothing here mentions PTX types; `PTXLean.Core.Types` connects the two.

Lane 0 occupies the least significant bits. With little-endian memory this makes lane `i` of
a loaded value the element at the `i`-th lowest address.
-/

@[expose] public section

namespace PTX.Bits

/-- The bit vector of width `n` whose bit `i` is `f i`. -/
def ofFn : (n : Nat) → (Nat → Bool) → BitVec n
  | 0,     _ => BitVec.nil
  | n + 1, f => BitVec.cons (f n) (ofFn n f)

/-- Change the width of `v` to `m` bits. A narrower result keeps the low bits ("chop"); a
wider one is sign-extended if `signed` is set and zero-extended otherwise. -/
def resize (signed : Bool) (m : Nat) {n : Nat} (v : BitVec n) : BitVec m :=
  if signed then v.signExtend m else v.setWidth m

/-- Lane `i` of `v`: the `w` bits starting at bit `i * stride`. Each lane owns `stride` bits
of the container, of which the low `w` carry the element. -/
def lane (stride w : Nat) {n : Nat} (v : BitVec n) (i : Nat) : BitVec w :=
  v.extractLsb' (i * stride) w

/-- The `n`-bit value whose lane `i` is `f i`, with zeros in the padding between elements.
Only the `f i` with `i * stride < n` matter. -/
def pack (n stride : Nat) {w : Nat} (f : Nat → BitVec w) : BitVec n :=
  ofFn n fun j => (f (j / stride)).getLsbD (j % stride)

/-- Replace lane `i` of a value without padding (element width equal to the stride). -/
def setLane (w : Nat) {n : Nat} (v : BitVec n) (i : Nat) (x : BitVec w) : BitVec n :=
  pack n w fun k => if k = i then x else lane w w v k

/-- The bits of `v` outside the `w`-bit elements are zero: repacking the lanes of `v` gives
`v` back. -/
def Padded (stride w : Nat) {n : Nat} (v : BitVec n) : Prop :=
  pack n stride (lane stride w v) = v

instance (stride w : Nat) {n : Nat} (v : BitVec n) : Decidable (Padded stride w v) :=
  inferInstanceAs (Decidable (_ = _))

end PTX.Bits
