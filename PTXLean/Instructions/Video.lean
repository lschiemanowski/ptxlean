module

public import PTXLean.Instructions.Common

/-!
# What the scalar video instructions share (9.7.20.1)

Written with `vadd`, `vsub`, `vabsdiff`, `vmin` and `vmax` (9.7.20.1.1,
`Instructions/Vadd.lean`), for them and for the scalar video instructions of the sections
after it (`vshl`, `vshr`, `vmad`, `vset`). The introduction of 9.7.20.1 gives the stages
they share:

```
// 32-bit scalar operation, with optional secondary operation
vop.dtype.atype.btype{.sat}        d, a{.asel}, b{.bsel};
vop.dtype.atype.btype{.sat}.secop  d, a{.asel}, b{.bsel}, c;

// 32-bit scalar operation, with optional data merge
vop.dtype.atype.btype{.sat}   d.dsel, a{.asel}, b{.bsel}, c;

.dtype = .atype = .btype = { .u32, .s32 };
.dsel  = .asel  = .bsel  = { .b0, .b1, .b2, .b3, .h0, .h1 };
.secop = { .add, .min, .max };
```

"Extract and sign- or zero-extend byte, half-word, or word values from its source operands,
to produce signed 33-bit input values. Perform a scalar arithmetic operation to produce a
signed 34-bit result. Optionally clamp the result to the range of the destination type.
Optionally perform one of the following: apply a second operation to the intermediate result
and a third operand, or truncate the intermediate result to a byte or half-word value and
merge into a specified position in the third operand to produce the final result." "The
lower 32-bits are then written to the destination operand."

* `types`: `.dtype = .atype = .btype = { .u32, .s32 }`; "all combinations of dtype, atype,
  and btype are valid".
* `mods`: the modifiers in the order of the syntax, the three types, then `.sat`, then the
  secondary operation; anything else is not the syntax (`ptxas` takes `.sat` and the
  secondary operation in any place, and `.sat` twice: the decoders follow the spec, and
  those spellings are probes marked `STRICTER`).
* `ext`: `partSelectSignExtend(x, type, sel)` without a selector: the whole word, as a
  number, sign-extended for `.s32` and zero-extended for `.u32` ("extracted and sign- or
  zero-extended internally to .s33 values").
* `saturate`: `optSaturate(tmp, sat, isSigned(dtype), dsel)` without `dsel`: with `.sat`,
  `CLAMP(tmp, S32_MAX, S32_MIN)` for `.s32` and `CLAMP(tmp, U32_MAX, U32_MIN)` for `.u32`;
  without it, `tmp`.
* `SecOp` and `secondary`: `optSecOp(secop, tmp, c)`: `tmp + c`, `MIN(tmp, c)`,
  `MAX(tmp, c)`, or `tmp` without a secondary operation. "The sign of the third operand is
  based on dtype": `c` is extended by `.dtype` (`ext`).
* `result`: "The lower 32-bits are then written to the destination operand."
* `operands`: "The source and destination operands are all 32-bit registers" (9.7.20.1),
  and "All video instructions operate on 32-bit register operands" (9.7.20).
* `feature`: "Introduced in PTX ISA version 2.0", and each of the sections of 9.7.20.1
  requires `sm_20` or higher (`Instructions/Features.lean`).
* `openWidth`: where the text gives no value for `.min` and `.max` (below), and
  `openReason`, why a program stops there.
* `deviceSaturate`: what the device does instead of `saturate` (below, and
  `docs/deviations.md`, D39), for the decoders that refuse where the two differ.

**What is outside this version.** The byte and half-word selectors (`.asel`, `.bsel`,
`.dsel`, and with them the data merge `optMerge`): they cannot be written in the model's
syntax, which has no place for a selector on an operand (`docs/coverage.md`, 5a;
`docs/design.md`, 11), so no instruction with one reaches a decoder. Without a selector
`partSelectSignExtend` takes the whole word, `optSaturate` clamps to the 32-bit range (its
`default`), and `optMerge` returns `tmp` (its `default`). Four operands and no secondary
operation, without a selector on `d`, are not in the syntax (the section has four operands
without `.op2` only as `d.dsel, a, b, c`): `ptxas` takes that spelling, and the decoders say
invalid (`mergeInvalid`; `STRICTER`).

**The widths of the intermediate results.** The pseudocode gives `tmp` as `.s34`,
`optSaturate` as returning `.s33` (which, without `.sat`, would keep 33 of the 34 bits),
and `optSecOp` as taking and returning `.s33`; the text says nothing of a value that does
not fit. Here `tmp` and the result of the secondary operation are numbers (`Int`). Only the
low 32 bits are written, so with no secondary operation and with `.add` a `tmp` taken whole
and one cut to 33 bits give one result; with `.sat` the clamp makes `tmp` fit. With `.min`
and `.max` and without `.sat`, where `tmp` is outside the 33 bits, below `-2^32` or above
`2^32 - 1`, the section passes a 34-bit value through a 33-bit type without saying how, so it
gives no value (also where two readings happen to agree), and the model has none either, whatever the device gives
(`openWidth`; the program stops as `unsupported` with `openReason`). `vabsdiff.s32.u32.s32.min`
of `0xffffffff`, `0x80000000` and `0x7ffffff0` (`tmp` = `0x17fffffff`) is such a case: the
whole number gives `0x7ffffff0`, 33 bits give `-0x80000001` and `0x7fffffff`. Within the 33
bits the value is the section's.

**The device and the saturation** (`deviceSaturate`): with CUDA 13.2 on an RTX 5090, `.sat` with
`.dtype = .u32` clamps a negative `tmp` to 0 as the section says, and does not clamp a
`tmp` above `U32_MAX`: the low 32 bits are written (`vadd.u32.u32.u32.sat` of `0xffffffff`
and `0xffffffff` gives `0xfffffffe`, where the section gives `0xffffffff`). With `.s32`
both bounds are as the section says. Seen for the five instructions of 9.7.20.1.1, with and
without a secondary operation (`scripts/probes/vadd.py`); the units after it ask their own
probes.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Video

/-- `.dtype = .atype = .btype = { .u32, .s32 }`. -/
def types : List DataType := [.u32, .s32]

/-- The secondary operations, `.secop = { .add, .min, .max }`. -/
inductive SecOp where
  | add
  | min
  | max
deriving DecidableEq, Repr

/-- A secondary operation by its name. -/
def SecOp.ofName? : String → Option SecOp
  | "add" => some .add
  | "min" => some .min
  | "max" => some .max
  | _     => none

/-- The modifiers of a scalar video instruction: `.dtype.atype.btype{.sat}{.secop}`, in
this order. The three types, whether there is `.sat`, and the secondary operation. -/
def mods (opcode : String) (ms : List String) :
    Except DecodeError (DataType × DataType × DataType × Bool × Option SecOp) :=
  match ms with
  | dn :: an :: bn :: rest =>
    match DataType.ofName? dn, DataType.ofName? an, DataType.ofName? bn with
    | some dt, some ta, some tb =>
      if !(types.contains dt && types.contains ta && types.contains tb) then
        invalid (opcode ++ ": .dtype, .atype and .btype are each .u32 or .s32")
      else
        match rest with
        | []            => .ok (dt, ta, tb, false, none)
        | ["sat"]       => .ok (dt, ta, tb, true, none)
        | [s]           =>
          match SecOp.ofName? s with
          | some op => .ok (dt, ta, tb, false, some op)
          | none    => invalid (opcode ++ ": after the types, .sat and then .add, .min or .max")
        | ["sat", s]    =>
          match SecOp.ofName? s with
          | some op => .ok (dt, ta, tb, true, some op)
          | none    => invalid (opcode ++ ": after the types, .sat and then .add, .min or .max")
        | _             => invalid (opcode ++ ": after the types, .sat and then .add, .min or .max")
    | _, _, _ => invalid (opcode ++ ": three types, .dtype, .atype and .btype, come first")
  | _ => invalid (opcode ++ ": three types, .dtype, .atype and .btype, come first")

/-- `partSelectSignExtend(x, t, sel)` without a selector: the whole word, as a number,
sign-extended for `.s32` and zero-extended for `.u32`. -/
def ext (t : DataType) {n : Nat} (x : BitVec n) : Int :=
  if t.elem.isSignedInt then x.toInt else (x.toNat : Int)

/-- The smallest number of the type: `S32_MIN` or `U32_MIN`. -/
def low (t : DataType) : Int := if t.elem.isSignedInt then -(2 ^ (t.width - 1) : Nat) else 0

/-- The largest number of the type: `S32_MAX` or `U32_MAX`. -/
def high (t : DataType) : Int :=
  if t.elem.isSignedInt then ((2 ^ (t.width - 1) - 1 : Nat) : Int) else ((2 ^ t.width - 1 : Nat) : Int)

/-- `CLAMP(v, MAX, MIN)` for the type. -/
def clamp (t : DataType) (v : Int) : Int := max (low t) (min (high t) v)

/-- The number is one of the type. -/
def inRange (t : DataType) (v : Int) : Bool := decide (low t ≤ v) && decide (v ≤ high t)

/-- `optSaturate(tmp, sat, isSigned(dtype), dsel)` without `dsel`. -/
def saturate (sat : Bool) (t : DataType) (tmp : Int) : Int := if sat then clamp t tmp else tmp

/-- `optSecOp(secop, tmp, c)`; without a secondary operation, `tmp`. -/
def secondary : Option SecOp → Int → Int → Int
  | some .add, t, c => t + c
  | some .min, t, c => Min.min t c
  | some .max, t, c => Max.max t c
  | none,      t, _ => t

/-- "The lower 32-bits are then written to the destination operand." -/
def result (t : DataType) (v : Int) : BitVec t.width := BitVec.ofInt t.width v

/-- With `.min` or `.max` and without `.sat`, a `tmp` outside the 33 bits of `.s33`, below
`-2^32` or above `2^32 - 1`: the section passes it through `.s33 optSaturate(.s34 tmp, ...)`
and `optSecOp(.., .s33 tmp, .s33 c)` without saying how, so it gives no value there. -/
def openWidth (sat : Bool) (sec : Option SecOp) (tmp : Int) : Bool :=
  !sat && (sec == some .min || sec == some .max) &&
    !(decide (-(2 ^ 32 : Int) ≤ tmp) && decide (tmp ≤ (2 ^ 32 : Int) - 1))

/-- Why a program stops where `openWidth` holds. -/
def openReason : String :=
  "a scalar video instruction with .min or .max and without .sat, where tmp is outside 33 " ++
    "bits: the section passes a 34-bit value through a 33-bit type without saying how " ++
    "(9.7.20.1, optSaturate and optSecOp)"

/-- What the device does for `optSaturate` (`docs/deviations.md`, D39): with `.s32` the
clamp of the section; with `.u32` a negative `tmp` set to 0 and no upper bound, so that a
`tmp` above `U32_MAX` keeps its low 32 bits. Seen in the code `ptxas -O0` makes (only the
upper word of `tmp` is tested, for its sign) and on the device, for the instructions of
9.7.20.1.1. -/
def deviceSaturate (sat : Bool) (t : DataType) (tmp : Int) : Int :=
  if !sat then tmp else if t.elem.isSignedInt then clamp t tmp else Max.max 0 tmp

/-- A register of the instruction, not a component of a vector register: `ptxas` takes no
component in these instructions, as a destination or as a source ("Arguments mismatch for
instruction 'mov'"), where the section speaks of 32-bit registers; the decoders follow
`ptxas`. -/
def wholeRegister : LAtom → Bool
  | .reg _ none => true
  | _           => false

/-- The operands: the destination a register that can be written with `.dtype`, `a` a
register of `.atype`, `b` of `.btype`, and `c`, where there is one, of `.dtype` ("The sign
of the third operand is based on dtype"). Every register of 32 bits of an integer or the
bit-size type goes with `.u32` and with `.s32` (5.2.1). No constant: "The source and
destination operands are all 32-bit registers". -/
def operands (opcode : String) (dt ta tb : DataType) (dst a b : LAtom) (c : Option LAtom) :
    Except DecodeError Unit :=
  if !(wholeRegister dst && Sem.canWrite dt dst) then
    invalid (opcode ++ ": the destination is a 32-bit register of an integer or bit-size type")
  else if !(wholeRegister a && Sem.canRead ta a) then
    invalid (opcode ++ ": a is a 32-bit register of an integer or bit-size type")
  else if !(wholeRegister b && Sem.canRead tb b) then
    invalid (opcode ++ ": b is a 32-bit register of an integer or bit-size type")
  else if !(c.all fun c => wholeRegister c && Sem.canRead dt c) then
    invalid (opcode ++ ": c is a 32-bit register of an integer or bit-size type")
  else .ok ()

/-- Four operands and no secondary operation: the section has that only as the data merge
`d.dsel, a, b, c`, with a selector on `d`; without one it is not in the syntax (`ptxas` takes
it: `STRICTER`). -/
def mergeInvalid {α : Type} (opcode : String) : Except DecodeError α :=
  invalid (opcode ++ ": four operands without .add, .min or .max are the data merge, " ++
    "d.dsel, a, b, c, which needs a selector on d")

/-- The scalar video instructions: "Introduced in PTX ISA version 2.0", "require sm_20 or
higher" (`Instructions/Features.lean`). -/
def feature : Feature := ⟨"video.scalar"⟩

end Video

/-! ## The comparisons of `vset`, `vset2` and `vset4`

Written with `vset` (9.7.20.1.4, `Instructions/Vset.lean`); `vset2` (9.7.20.2.2) and `vset4`
(9.7.20.2.4) have the same list. `.cmp = { .eq, .ne, .lt, .le, .gt, .ge }`, and
`tmp = compare( ta, tb, cmp ) ? 1 : 0` of the sources extended by their types: a comparison
of the numbers, not of the bits. -/

namespace Video

/-- The comparisons, `.cmp = { .eq, .ne, .lt, .le, .gt, .ge }`. -/
inductive Cmp where
  | eq | ne | lt | le | gt | ge
deriving DecidableEq, Repr

/-- A comparison by its name; no other name (`.lo`, `.hs`, `.ltu` and the like are not in
the list). -/
def Cmp.ofName? : String → Option Cmp
  | "eq" => some .eq
  | "ne" => some .ne
  | "lt" => some .lt
  | "le" => some .le
  | "gt" => some .gt
  | "ge" => some .ge
  | _    => none

/-- `compare( ta, tb, cmp )` of two numbers. -/
def Cmp.holds : Cmp → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

end Video

end Instructions

end PTX
