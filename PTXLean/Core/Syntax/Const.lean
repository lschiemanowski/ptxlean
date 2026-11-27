module

public import PTXLean.Core.Types

/-!
# Constants and constant expressions: definitions

PTX lets a constant operand or initializer be an expression (spec 4.5). The syntax keeps the
expression as written (`ConstExpr`); `ConstExpr.eval` computes its value, a `Const`; and
`Const.toBits?` converts that value to the type of the instruction or variable using it.

Constant expressions are folded by the assembler, so the assembler is the reference here.
The rules below agree with `ptxas` on every expression they evaluate (checked in
`Tests/Core/Syntax.lean`), and are stricter in a few places where the spec is silent or
contradicts itself; an expression that fails to evaluate makes the module invalid.

* Integers are 64 bits wide, signed or unsigned. Binary operators convert both operands to
  unsigned if either is ("the usual arithmetic conversions").
* Bitwise `&`, `|`, `^` follow those conversions (the text of 4.5.5; Table 5 says the result
  is always unsigned, and `ptxas` follows the text).
* `%` works on unsigned values and gives an unsigned result (`ptxas`; Table 5 says signed).
* A shift count of 64 or more is rejected (the spec does not define it; `ptxas` reduces the
  count modulo 64).
* `c ? a : b` with one signed and one unsigned branch is rejected (the spec converts both to
  unsigned; `ptxas` keeps the type of the chosen branch).
* Division or remainder by zero, an integer literal of 2^64 or more, and a floating-point
  result that is infinite or NaN are rejected.
* A decimal floating-point literal is the nearest double. It is rejected when the conversion
  is out of range, as `ptxas` does: when the nearest double is infinite, and when the number
  is too small for a normal double and is not a double itself. So a subnormal number is
  accepted only if it is written exactly.
-/

@[expose] public section

namespace PTX

/-- The value of a constant expression. -/
inductive Const where
  | s64 (v : BitVec 64)
  | u64 (v : BitVec 64)
  /-- A double, as its encoding. -/
  | f64 (v : BitVec 64)
  /-- An exact single-precision encoding, written `0f...`. It cannot take part in an
  expression. -/
  | f32 (v : BitVec 32)
deriving DecidableEq, Repr

inductive UnOp where
  | plus | neg
  /-- logical negation `!` -/
  | lnot
  /-- bitwise complement `~` -/
  | compl
  /-- the cast `(.s64)` -/
  | toS64
  /-- the cast `(.u64)` -/
  | toU64
deriving DecidableEq, Repr

inductive BinOp where
  | mul | div | rem | add | sub | shl | shr
  | lt | gt | le | ge | eq | ne
  /-- bitwise `&`, `^`, `|` -/
  | band | bxor | bor
  /-- logical `&&`, `||` -/
  | land | lor
deriving DecidableEq, Repr

/-- A constant expression as written. Operator precedence is already resolved: this is the
tree. -/
inductive ConstExpr where
  /-- An integer literal, with or without the `U` suffix. -/
  | int (n : Nat) (unsignedSuffix : Bool := false)
  /-- A decimal floating-point literal, as the exact number written. -/
  | float (q : Rat)
  /-- `0f` followed by eight hex digits. -/
  | f32Bits (v : BitVec 32)
  /-- `0d` followed by sixteen hex digits. -/
  | f64Bits (v : BitVec 64)
  /-- The predefined constant `WARP_SZ`. -/
  | warpSize
  | un (op : UnOp) (e : ConstExpr)
  | bin (op : BinOp) (a b : ConstExpr)
  /-- `c ? a : b` -/
  | cond (c a b : ConstExpr)
deriving DecidableEq, Repr

namespace Const

def ofBool (b : Bool) : Const := .s64 (if b then 1 else 0)

/-- An integer constant as its bits and whether it is signed. -/
def int? : Const → Option (BitVec 64 × Bool)
  | s64 v => some (v, true)
  | u64 v => some (v, false)
  | _     => none

/-- An integer with the given signedness. -/
def ofInt (v : BitVec 64) (signed : Bool) : Const := if signed then s64 v else u64 v

end Const

namespace ConstExpr

/-- The value of an integer literal: signed unless it has the `U` suffix or does not fit. -/
def evalInt (n : Nat) (unsignedSuffix : Bool) : Option Const :=
  if 2 ^ 64 ≤ n then none
  else if unsignedSuffix || decide (2 ^ 63 ≤ n) then some (.u64 (BitVec.ofNat 64 n))
  else some (.s64 (BitVec.ofNat 64 n))

/-- The value of a decimal floating-point literal: the nearest double. There is none when
that is infinite, or when the literal is tiny and not a double itself. Tiny means that it
would round to less than the smallest normal number even with no lower limit on the
exponent: it is below the midpoint between that number and its neighbour below at full
precision. This is when the C library reports a conversion as out of range. -/
def evalFloat (q : Rat) : Option Const :=
  let f := FloatFormat.binary64
  if q = 0 then some (.f64 0) else
  match f.roundRat .rn q with
  | .finite r =>
    let tiny := q.abs < pow2 f.emin - pow2 (f.emin - (f.manBits + 2))
    if tiny && r != q then none
    else (f.encode? (.finite r)).map fun c => .f64 (BitVec.ofNat 64 c)
  | _ => none

/-- A double-precision operation; an infinite or NaN result is rejected. -/
def floatOp (g : FVal → FVal → FVal) (a b : BitVec 64) : Option Const :=
  let f := FloatFormat.binary64
  match g (f.decode a) (f.decode b) with
  | .nan   => none
  | .inf _ => none
  | r      => (f.encode? r).map fun c => .f64 (BitVec.ofNat 64 c)

def evalUn (op : UnOp) (x : Const) : Option Const :=
  match op, x with
  | .plus,  .s64 v => some (.s64 v)
  | .plus,  .u64 v => some (.u64 v)
  | .plus,  .f64 v => some (.f64 v)
  | .neg,   .s64 v => some (.s64 (-v))
  | .neg,   .u64 v => some (.u64 (-v))
  | .neg,   .f64 v => some (.f64 (v ^^^ BitVec.twoPow 64 63))
  | .lnot,  .s64 v => some (Const.ofBool (v == 0))
  | .lnot,  .u64 v => some (Const.ofBool (v == 0))
  | .compl, .s64 v => some (.u64 (~~~v))
  | .compl, .u64 v => some (.u64 (~~~v))
  | .toS64, .s64 v => some (.s64 v)
  | .toS64, .u64 v => some (.s64 v)
  | .toU64, .s64 v => some (.u64 v)
  | .toU64, .u64 v => some (.u64 v)
  | _, _ => none

/-- A binary operation on integers; `sa` and `sb` say whether the operands are signed. -/
def evalIntBin (op : BinOp) (a : BitVec 64) (sa : Bool) (b : BitVec 64) (sb : Bool) :
    Option Const :=
  let s := sa && sb            -- signedness after the usual arithmetic conversions
  match op with
  | .add  => some (Const.ofInt (a + b) s)
  | .sub  => some (Const.ofInt (a - b) s)
  | .mul  => some (Const.ofInt (a * b) s)
  | .div  => if b = 0 then none else some (Const.ofInt (if s then a.sdiv b else a / b) s)
  | .rem  => if b = 0 then none else some (.u64 (a % b))
  | .shl  => if 64 ≤ b.toNat then none else some (Const.ofInt (a <<< b.toNat) sa)
  | .shr  =>
    if 64 ≤ b.toNat then none
    else some (Const.ofInt (if sa then a.sshiftRight b.toNat else a >>> b.toNat) sa)
  | .lt   => some (Const.ofBool (if s then a.slt b else a.ult b))
  | .gt   => some (Const.ofBool (if s then b.slt a else b.ult a))
  | .le   => some (Const.ofBool (if s then a.sle b else a.ule b))
  | .ge   => some (Const.ofBool (if s then b.sle a else b.ule a))
  | .eq   => some (Const.ofBool (a == b))
  | .ne   => some (Const.ofBool (a != b))
  | .band => some (Const.ofInt (a &&& b) s)
  | .bxor => some (Const.ofInt (a ^^^ b) s)
  | .bor  => some (Const.ofInt (a ||| b) s)
  | .land => some (Const.ofBool (a != 0 && b != 0))
  | .lor  => some (Const.ofBool (a != 0 || b != 0))

/-- A binary operation on doubles. -/
def evalFloatBin (op : BinOp) (a b : BitVec 64) : Option Const :=
  let f := FloatFormat.binary64
  let x := f.decode a
  let y := f.decode b
  match op with
  | .add => floatOp (f.add .rn) a b
  | .sub => floatOp (f.sub .rn) a b
  | .mul => floatOp (f.mul .rn) a b
  | .div => floatOp (f.div .rn) a b
  | .lt  => some (Const.ofBool (x.lt y))
  | .gt  => some (Const.ofBool (y.lt x))
  | .le  => some (Const.ofBool (x.le y))
  | .ge  => some (Const.ofBool (y.le x))
  | .eq  => some (Const.ofBool (x.eq y))
  | .ne  => some (Const.ofBool (!x.eq y))
  | _    => none

/-- A binary operation. Integers and doubles do not mix. -/
def evalBin (op : BinOp) (x y : Const) : Option Const :=
  match x, y with
  | .f64 a, .f64 b => evalFloatBin op a b
  | x, y =>
    match x.int?, y.int? with
    | some (a, sa), some (b, sb) => evalIntBin op a sa b sb
    | _, _ => none

/-- `c ? a : b`, with all three already evaluated. -/
def evalCond (c a b : Const) : Option Const :=
  match c.int? with
  | none => none
  | some (cv, _) =>
    match a, b with
    | .f64 _, .f64 _ => some (if cv != 0 then a else b)
    | .s64 _, .s64 _ => some (if cv != 0 then a else b)
    | .u64 _, .u64 _ => some (if cv != 0 then a else b)
    | _, _ => none

/-- The value of a constant expression, if it has one. -/
def eval : ConstExpr → Option Const
  | int n u     => evalInt n u
  | float q     => evalFloat q
  | f32Bits v   => some (.f32 v)
  | f64Bits v   => some (.f64 v)
  | warpSize    => some (.s64 32)
  | un op e     => (eval e).bind (evalUn op)
  | bin op a b  => (eval a).bind fun x => (eval b).bind fun y => evalBin op x y
  | cond c a b  =>
    (eval c).bind fun x => (eval a).bind fun y => (eval b).bind fun z => evalCond x y z

end ConstExpr

/-- A double NaN as a single: the sign, the upper 23 bits of the payload, and the quiet
bit set. -/
def Const.nanToSingle (v : BitVec 64) : BitVec 32 :=
  ((v >>> 63).setWidth 32 <<< 31) ||| 0x7fc00000#32 ||| ((v >>> 29).setWidth 32 &&& 0x007fffff#32)

/-- The constant is a double NaN. -/
def Const.isNaN : Const → Bool
  | .f64 v => (FloatFormat.binary64.decode v).isNaN
  | _      => false

/-- The bits a constant stands for where a value of type `t` is expected (4.5.1, 4.5.2), if
the constant may be used there.

* An integer goes with predicate, integer and bit types: a predicate is true for a nonzero
  value, a type of up to 64 bits takes the low bits. For `.b128` the 64 bits of the
  constant are the low half and the high half is zero, also for a negative constant. The
  spec does not say how a 64-bit constant becomes 128 bits; this is what `ptxas` and an
  RTX 5090 do (`scripts/probes/operands.ptx`).
* A double goes with `.f64` and `.b64` as its bits, and with `.f32` after rounding to
  nearest. A NaN keeps its sign and the upper 23 bits of its payload, and becomes quiet
  (`Const.nanToSingle`). The spec says only that a constant "is converted to the
  appropriate floating-point size" (4.5.2); this is what `ptxas` and an RTX 5090 do for
  an operand of an instruction (`scripts/probes/nan-const.ptx`).
* An exact single-precision constant goes with `.f32` and `.b32`.

Everything else is rejected. This is what `ptxas` accepts for `mov`, except that `ptxas` also
takes an exact single-precision constant where `.f64` is expected and zero-extends its bits.

An initializer converts its constants with this function too, but takes none for `.b128`,
and no double NaN for `.f32`: there `ptxas` stores the default NaN whatever the payload
(`Init.elem?`). -/
def Const.toBits? (c : Const) (t : DataType) : Option (BitVec t.width) :=
  let intLike : Bool := t.isScalar && (t.elem.isBits || t.elem.isInt)
  match c with
  | .s64 v | .u64 v =>
    if t = .pred then some (BitVec.ofNat _ (if v = 0 then 0 else 1))
    else if intLike then some (v.setWidth _)
    else none
  | .f64 v =>
    if t = .f64 || t = .b64 then some (v.setWidth _)
    else if t = .f32 then
      let f := FloatFormat.binary32
      let x := FloatFormat.binary64.decode v
      if x.isNaN then some ((Const.nanToSingle v).setWidth _)
      else (f.encode? (f.convert .rn x)).map fun n => BitVec.ofNat _ n
    else none
  | .f32 v =>
    if t = .f32 || t = .b32 then some (v.setWidth _) else none

end PTX
