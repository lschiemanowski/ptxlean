module

public import PTXLean.Instructions.LogicShift

/-!
# What the integer dot products share (`dp4a`, 9.7.1.24, and `dp2a`, 9.7.1.25)

Written with `dp4a` (`Instructions/Dp4a.lean`), for it and for `dp2a`, whose section comes
after it. Both take packed integers out of 32-bit sources, extend each to a number by the
type of its source, and add the products to a 32-bit accumulator `c`:

* `types`: `.atype = .btype = { .u32, .s32 }`, the types of the sources of both.
* `accType`: the type of `c` (and of `d`). "Operand c has type .u32 if both .atype and
  .btype are .u32 else operand c has type .s32" (the same sentence in both sections). The
  sections give no type for `d`; its program begins `d = c;`, so `d` is written with the type
  of `c`. Every register of 32 bits of an integer or the bit-size type goes with both
  (5.2.1), so the choice changes no form that is accepted.
* `lane` and `lanes`: `extractAndSignOrZeroExt_n(x, type)`, the `n` lanes of `w` bits of a
  source, lane 0 the lowest, each a number: zero-extended for `.u32`, sign-extended for
  `.s32` ("Extract 4 bytes from a 32bit input and sign or zero extend based on input type").
  `dp4a` takes four lanes of 8 bits of `a` and of `b`; `dp2a` takes two of 16 bits of `a` and
  four of 8 bits of `b`, of which its mode picks two.
* `accumulate`: `d = c; for (...) d += Va[i] * Vb[i];` as the block is written, `d` a
  register of the width of `c`: each `+=` leaves it modulo `2^width`. Neither section speaks
  of an overflow; `dp4a` is "accumulated in 32-bit result", and its device wraps
  (`scripts/probes/dp4a.py`, the cases "the wrap of the sum"). `accumulate_eq` says the
  result is the whole sum modulo `2^width`.
* `operands`: the rule for `d, a, b, c`: `d` a register of `accType`, `a` a register or a
  constant of `.atype`, `b` of `.btype`, `c` of `accType`; and the rule for a guarded write
  to a component of a vector register (`LogicShift.guardedDst`, D1).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace DotProduct

/-- `.atype = .btype = { .u32, .s32 }`. -/
def types : List DataType := [.u32, .s32]

/-- The type of `c`, and of `d`: "Operand c has type .u32 if both .atype and .btype are .u32
else operand c has type .s32." -/
def accType (ta tb : DataType) : DataType :=
  if ta == .u32 && tb == .u32 then .u32 else .s32

/-- Lane `i` of `w` bits of `x` (its bits `w*i + w - 1 .. w*i`), as a number: sign-extended
for a signed type, zero-extended otherwise. -/
def lane (t : DataType) (w : Nat) {n : Nat} (x : BitVec n) (i : Nat) : Int :=
  let v := x.extractLsb' (w * i) w
  if t.elem.isSignedInt then v.toInt else (v.toNat : Int)

/-- `extractAndSignOrZeroExt_k(x, t)`: the `k` lanes of `w` bits of `x`, lane 0 first. -/
def lanes (t : DataType) (w k : Nat) {n : Nat} (x : BitVec n) : List Int :=
  (List.range k).map (lane t w x)

/-- `d = c; for (i ...) d += Va[i] * Vb[i];`, `d` of the width of `c`: each `+=` modulo
`2^width`. Lanes beyond the shorter list are not there (`List.zip`). -/
def accumulate {n : Nat} (c : BitVec n) (va vb : List Int) : BitVec n :=
  (va.zip vb).foldl (fun d (p : Int × Int) => d + BitVec.ofInt n (p.1 * p.2)) c

/-- The sum of the products of the lanes, as a number. -/
def dot (va vb : List Int) : Int :=
  (va.zip vb).foldl (fun s (p : Int × Int) => s + p.1 * p.2) 0

private theorem foldl_acc {n : Nat} (l : List (Int × Int)) (c : BitVec n) (s : Int)
    (h : c = BitVec.ofInt n s) :
    l.foldl (fun d (p : Int × Int) => d + BitVec.ofInt n (p.1 * p.2)) c =
      BitVec.ofInt n (l.foldl (fun s (p : Int × Int) => s + p.1 * p.2) s) := by
  induction l generalizing c s with
  | nil => simpa using h
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [h, BitVec.ofInt_add]

/-- **The loop wraps once**: adding the products one by one to a register of `n` bits gives
`c` plus the whole sum, modulo `2^n`. -/
theorem accumulate_eq {n : Nat} (c : BitVec n) (va vb : List Int) :
    accumulate c va vb = c + BitVec.ofInt n (dot va vb) := by
  unfold accumulate dot
  have h0 : c = BitVec.ofInt n (c.toInt + 0) := by simp
  rw [foldl_acc _ c (c.toInt + 0) h0]
  have : ∀ (l : List (Int × Int)) (a : Int),
      l.foldl (fun s (p : Int × Int) => s + p.1 * p.2) a =
        a + l.foldl (fun s (p : Int × Int) => s + p.1 * p.2) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih (a + _), ih (0 + _)]
      omega
  rw [this, BitVec.ofInt_add]
  simp

/-- The operands `d, a, b, c` of a dot product of types `ta` and `tb`: `d` a register that
can be written with `accType ta tb`; `a` a register or a constant of `ta`, `b` of `tb`, `c`
of `accType ta tb`; and no guarded write to a component of a vector register. -/
def operands (opcode : String) (ta tb : DataType) (guarded : Bool)
    (dst a b c : LAtom) : Except DecodeError Unit :=
  if !(isRegister dst && Sem.canWrite (accType ta tb) dst) then
    invalid (opcode ++ ": the destination is a register of 32 bits of an integer or bit-size type")
  else if !(isValue a && Sem.canRead ta a) then
    invalid (opcode ++ ": a is a register of 32 bits of an integer or bit-size type, or a constant")
  else if !(isValue b && Sem.canRead tb b) then
    invalid (opcode ++ ": b is a register of 32 bits of an integer or bit-size type, or a constant")
  else if !(isValue c && Sem.canRead (accType ta tb) c) then
    invalid (opcode ++ ": c is a register of 32 bits of an integer or bit-size type, or a constant")
  else LogicShift.guardedDst opcode guarded dst

end DotProduct

end Instructions

end PTX
