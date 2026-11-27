module

public import PTXLean.Core.Syntax.Module

/-!
# Array shapes and initializers: definitions

What a declaration says about the size and the initial contents of a variable (spec 5.4.3,
5.4.4), read without resolving names:

* `VarDecl.shape?`: the array dimensions, complete. The first dimension may be left open
  and is then the number of elements the initializer lists.
* `VarDecl.size?`: the number of bytes the variable occupies.
* `VarDecl.elems?`: the elements of the initializer in order, each converted to the base
  type of the variable. The elements after them are zero.

The spec says little about what an initializer may look like, so `ptxas` is the reference,
as for the rules on names (`scripts/probes/linking.sh`). The core is stricter in a few
places, where `ptxas` accepts a declaration the spec gives no meaning or stores something
else than the spec says:

* **A dimension of zero** is rejected. `ptxas` treats `a[0]` like `a[]`.
* **An inner list that is not complete and is followed by something.** The spec fills as C
  does, so `{ {1}, {3} }` for `a[2][2]` puts 3 in `a[1][0]`. `ptxas` writes the values one
  after the other and puts it in `a[0][1]`. The core accepts an initializer only if both
  readings agree: a list may be incomplete only if nothing follows it, at every level.
* **Constants** convert as they do in an instruction (`Const.toBits?`). `ptxas` also takes a
  decimal floating-point constant for the `.b` types of every width, an `0f` constant for
  `.f64`, `.b64` and the narrow `.b` types, and a NaN for `.f32`.
* **`.b128`** takes no values: `ptxas` writes the low 64 bits and leaves the rest unset
  (`scripts/probes/operands.ptx`). In an instruction a constant of this type has a value.
* **`.f16` and `.f16x2`** take no initializer at all (5.4.4); `ptxas` accepts an empty `{}`.
  This rule is in `Check`.
-/

@[expose] public section

namespace PTX

/-- One element of an initializer, converted to the element type, with names unresolved. -/
inductive InitElem where
  /-- The low bits of `v`, as many as the element has. -/
  | bits (v : BitVec 64)
  /-- The address of the variable or function `name` plus `offset`: its offset in its state
  space, or its generic address. With `byte`, only that byte of the address, counted from
  the least significant (the `mask()` operator). -/
  | addr (name : String) (offset : BitVec 64) (generic : Bool) (byte : Option Nat)
deriving DecidableEq, Repr

namespace Init

/-- Which byte a mask of the `mask()` operator selects: `0xFF` is byte 0, `0xFF00` byte 1,
up to byte 7. No other mask is allowed (5.4.4). -/
def maskByte? (mask : Nat) : Option Nat :=
  (List.range 8).find? fun i => mask == 0xFF <<< (8 * i)

/-- The types a variable holding an address can have: `.u32` and `.u64`, and with the
`mask()` operator also `.u8` (5.4.4). -/
def holdsAddress (t : DataType) (masked : Bool) : Bool :=
  t == .u32 || t == .u64 || (masked && t == .u8)

/-- Convert one value of an initializer to the element type `t`. An element of more than
64 bits takes no value, and an `.f32` element takes no double NaN: `ptxas` stores the
default NaN there, whatever the payload, and in an instruction it keeps the payload
(`Const.toBits?`; `scripts/probes/variables.sh`, `nan-for-f32`). -/
def elem? (t : DataType) (v : InitValue) (mask : Option Nat) : Option InitElem :=
  if 64 < t.width then none else
  match mask with
  | none =>
    match v with
    | .const e =>
      (e.eval.bind fun c => if t == .f32 && c.isNaN then none else c.toBits? t).map fun bits =>
        .bits (bits.setWidth 64)
    | .addr name off generic =>
      match off.eval.bind (·.int?) with
      | some (o, _) => if holdsAddress t false then some (.addr name o generic none) else none
      | none        => none
  | some m =>
    match maskByte? m with
    | none => none
    | some byte =>
      match v with
      | .const e =>
        -- One byte of an integer is an integer, and goes where an integer goes.
        (e.eval.bind (·.int?)).bind fun (x, _) =>
          ((Const.u64 ((x >>> (8 * byte)) &&& 0xFF)).toBits? t).map fun bits =>
            .bits (bits.setWidth 64)
      | .addr name off generic =>
        if !holdsAddress t true then none else
        (off.eval.bind (·.int?)).map fun (o, _) => .addr name o generic (some byte)

/-- A brace level while an initializer is read. -/
structure Level where
  /-- How many items it may hold; `none` for an open dimension. -/
  extent   : Option Nat
  /-- It must hold exactly that many: the elements of a vector. -/
  exact    : Bool
  count    : Nat := 0
  /-- The last item it holds is complete. -/
  lastFull : Bool := true

/-- Another item fits: there is room, and the item before it is complete. -/
def Level.accepts (l : Level) : Bool :=
  l.lastFull &&
    match l.extent with
    | some n => l.count < n
    | none   => true

def Level.add (l : Level) (full : Bool) : Level :=
  { l with count := l.count + 1, lastFull := full }

/-- The level holds everything it can. -/
def Level.full (l : Level) : Bool := l.extent == some l.count && l.lastFull

/-- Read the items of an initializer against the brace levels of the variable, outermost
first. `stack` holds the levels that are open, innermost first, and `acc` the values so
far, the last one first. The result is the values in order and the number of items of the
outermost level. -/
def read (levels : List (Option Nat × Bool)) :
    List InitItem → (stack : List Level) → (acc : List (InitValue × Option Nat)) →
      Option (List (InitValue × Option Nat) × Nat)
  | [], _, _ => none
  | .value v m :: rest, stack, acc =>
    if stack.length != levels.length then none else
    match stack with
    | [] => if rest.isEmpty then some ([(v, m)], 1) else none
    | l :: outer =>
      if l.accepts then read levels rest (l.add true :: outer) ((v, m) :: acc) else none
  | .open :: rest, stack, acc =>
    match levels[stack.length]? with
    | none => none
    | some (extent, exact) =>
      match stack with
      | [] => read levels rest [{ extent, exact }] acc
      | l :: _ => if l.accepts then read levels rest ({ extent, exact } :: stack) acc else none
  | .close :: rest, stack, acc =>
    match stack with
    | [] => none
    | l :: outer =>
      if l.exact && l.extent != some l.count then none else
      match outer with
      | [] => if rest.isEmpty then some (acc.reverse, l.count) else none
      | p :: more => read levels rest (p.add l.full :: more) acc

end Init

namespace VarDecl

/-- The number of elements of a vector type, 1 for anything else. -/
def vecLen (d : VarDecl) : Nat :=
  match d.type with
  | .data t => t.len
  | _       => 1

/-- The dimensions are written legally: none is zero, and only the first may be open. -/
def dimsOk (d : VarDecl) : Bool :=
  match d.dims with
  | [] => true
  | first :: rest => first != some 0 && rest.all fun n => n.isSome && n != some 0

/-- The brace levels of an initializer for this declaration: one per array dimension, and
one for the elements of a vector, which must all be given. -/
def levels (d : VarDecl) : List (Option Nat × Bool) :=
  d.dims.map (fun n => (n, false)) ++ (if d.vecLen = 1 then [] else [(some d.vecLen, true)])

/-- The initializer as read against the shape: its values in order, and the number of items
of its outermost level. -/
def readInit? (d : VarDecl) : Option (List (InitValue × Option Nat) × Nat) :=
  Init.read d.levels d.init [] []

/-- The array dimensions with the first one filled in from the initializer where it is left
open and there is one. A dimension that stays open is `none`. -/
def knownDims (d : VarDecl) : List (Option Nat) :=
  match d.dims with
  | none :: rest =>
    (if d.init.isEmpty then none
     else (d.readInit?.map (·.2)).bind fun n => if n = 0 then none else some n) :: rest
  | dims => dims

/-- The array dimensions, complete: the empty list for a variable that is not an array.
`none` if they are not legal or the first one stays open. -/
def shape? (d : VarDecl) : Option (List Nat) :=
  if d.dimsOk then d.knownDims.mapM id else none

/-- The number of bytes of one array element; 0 for the opaque types. -/
def elemBytes (d : VarDecl) : Nat :=
  match d.type with
  | .data t => t.width / 8
  | _       => 0

/-- The number of bytes of the variable, if its shape is complete. -/
def size? (d : VarDecl) : Option Nat :=
  d.shape?.map fun dims => dims.foldl (· * ·) d.elemBytes

/-- The elements of the initializer in order, each converted to the base type; the empty
list without an initializer. `none` if the initializer does not fit the declaration. -/
def elems? (d : VarDecl) : Option (List InitElem) :=
  if d.init.isEmpty then some [] else
  match d.type, d.shape?, d.readInit? with
  | .data t, some _, some (values, _) => values.mapM fun (v, m) => Init.elem? t.base v m
  | _, _, _ => none

end VarDecl

end PTX
