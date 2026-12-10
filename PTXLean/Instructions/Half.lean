module

public import PTXLean.Instructions.Floats

/-!
# What the half-precision instructions share (9.7.4)

Written by the unit of half-precision `add` (9.7.4.1), the first of its group, for the
others: `sub`, `mul`, `fma`, `neg`, `abs`, `min`, `max`, `tanh` and `ex2` in half precision
(9.7.4.2 to 9.7.4.10), and the half-precision comparisons (9.7.8). `add` uses all of it; a
later unit takes what fits its section and may add to this file (`docs/protocol.md`,
section 2: the gate lists the change, and the merger and the reviewer read it).

* **The types.** "Half precision floating-point instructions operate on `.f16` and
  `.f16x2` register operands" (9.7.4); most sections add `.bf16` and `.bf16x2` (`types`).
  The `.bf16` types have no `.ftz` and no `.sat` in any section of the group (`brain`).
* **Taking a packed value apart.** "`fA[0] = a[0:15]; fA[1] = a[16:31]`": element 0 is in
  the low 16 bits (`DataType.lane`, the core's). An instruction computes one value for each
  element, from the same element of each source (`lanes`, `lanes1`, `lanes3`); a scalar
  type has one element, the whole value. An element does not depend on the other one.
* **The results**, one value for each element, are written together by `writeFloats`
  (`Instructions/Floats.lean`): with no NaN among them their encodings side by side, and
  otherwise one answer of the oracle for the whole value, in which an element that is a
  NaN is some NaN and every other element is the encoding of its value (`fitsValues`).
  "Half-precision instructions return an unspecified NaN" (9.7.4). On an RTX 5090 the NaN
  is `0x7fff` in both formats, in each element (`scripts/probes/add-half.py`,
  `add-half-exhaustive.c`).
* **The modifiers**, in the order of the syntax line of the section (`inOrder`, with the
  groups of modifiers of that line, such as `roundFtzSat` for `{.rnd}{.ftz}{.sat}.type`);
  `ptxas` takes other orders as well, which the units mark `STRICTER`. `.rn` is the only
  rounding modifier of the group's arithmetic (`modifiers`).
* **The operands** are registers of the types the section names (`operandTypes`,
  `registersFit`): "For `.f16` instruction type, operands `d`, `a` and `b` have `.f16` or
  `.b16` type. For `.f16x2` instruction type, operands `d`, `a` and `b` have `.b32` type. For
  `.bf16` instruction type, operands `d`, `a`, `b` have `.b16` type. For `.bf16x2` instruction
  type, operands `d`, `a`, `b` have `.b32` type" (9.7.4.1), or components of vector registers
  of those types. That list is narrower than what the core's rule for a fundamental type
  would take: `ptxas` also takes an `.f16x2` register (and a component of a `.v2 .f16x2` one)
  for `.f16x2`, which is not in the list and is refused, `STRICTER` (review round 1 of
  9.7.4.1). There is no `.bf16` or `.bf16x2` register type: `ptxas` rejects the
  declaration. `ptxas` takes no constant for any of the four types (`add` and `mul`; the
  unit of `cvt` found the same of an `.f16` source there). A later unit whose section has
  another list adds it beside `operandTypes`.
* **A component of a vector register as destination** (`componentRefusal`): under a guard
  it is refused, the first component with the others (`docs/deviations.md`, D1); with
  `.sat` and no guard it is refused where the device does not clamp there (D2: so for
  `add.sat.f16` and `add.sat.f16x2`; a later unit probes its own instruction and says so
  in its header); otherwise it is defined.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Half

/-- The types of the half-precision arithmetic. -/
def types : List DataType := [.f16, .f16x2, .bf16, .bf16x2]

def typeNames : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- The types of the 16-bit format with 8 exponent bits. They have no `.ftz` and no `.sat`,
and are from PTX 7.8. -/
def brain (t : DataType) : Bool := t == .bf16 || t == .bf16x2

/-- The place of a modifier in a syntax line, given as the groups of modifiers it has
before the type, in their order: the index of the first group that has it, and after them
all anything else (the type). -/
def rank (groups : List (List String)) (m : String) : Nat :=
  (groups.findIdx? (·.contains m)).getD groups.length

/-- The modifiers are in the order of the syntax line. -/
def inOrder (groups : List (List String)) (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank groups a ≤ rank groups b

/-- The syntax `{.rnd}{.ftz}{.sat}.type`, with `.rnd = { .rn }`. -/
def roundFtzSat : List (List String) := [["rn"], ["ftz"], ["sat"]]

/-- The rounding modifiers of PTX other than `.rn`: of these, an instruction of the group
has none. -/
def otherRoundings : List String := ["rz", "rm", "rp"]

/-- What an instruction of the group with the syntax `{.rnd}{.ftz}{.sat}.type` asks of its
modifiers besides the type and what is its own: each of `.rn`, `.ftz` and `.sat` once, no
other rounding modifier, and the order of the syntax. Gives whether `.rn` is there. -/
def modifiers (op : String) (mods : List String) : Except DecodeError Bool :=
  if ["rn", "ftz", "sat"].any fun m => (mods.filter (· == m)).length > 1 then
    invalid s!"{op}: a modifier twice"
  else if mods.any otherRoundings.contains then
    invalid s!"{op}: .rn is the only rounding mode in half precision"
  else if !inOrder roundFtzSat mods then
    invalid s!"{op}: the modifiers are not in the order of the syntax: .rnd, .ftz, .sat, the type"
  else .ok (mods.contains "rn")

/-- The types a register operand of an instruction of type `t` may be declared with, as
9.7.4.1 (and the sections of `sub`, `mul` and `fma` in half precision) list them. -/
def operandTypes (t : DataType) : List DataType :=
  if t == .f16 then [.f16, .b16]
  else if t == .bf16 then [.b16]
  else if t == .f16x2 || t == .bf16x2 then [.b32]
  else []

/-- A register, or a component of one, declared with one of these types. -/
def declaredIn (ts : List DataType) : LAtom → Bool
  | .reg r _ => ts.contains r.type.base
  | _        => false

/-- The operands are registers, or components of vector registers, declared with a type of
`operandTypes t`, that an instruction of type `t` can write (`dst`) and read (`srcs`). -/
def registersFit (t : DataType) (dst : LAtom) (srcs : List LAtom) : Bool :=
  (dst :: srcs).all (declaredIn (operandTypes t)) && Sem.canWrite t dst &&
    srcs.all (Sem.canRead t)

/-! ### Sections with another list of operand types

Added by the unit of half-precision `abs` (9.7.4.6), whose section lists `.f16x2` beside
`.b32` for the `.f16x2` form: "For `.f16x2` instruction type, operands `d` and `a` have
`.f16x2` or `.b32` type". What `add` and the others use above is unchanged. -/

/-- The types a register operand of `abs` (9.7.4.6) of type `t` may be declared with: those
of `operandTypes`, and `.f16x2` for `.f16x2`. Half-precision `ex2` (9.7.4.10) lists the same
types, in the same words, and uses this list too. -/
def operandTypesAbs (t : DataType) : List DataType :=
  if t == .f16x2 then [.f16x2, .b32] else operandTypes t

/-- `registersFit` with the list of operand types a section gives (`operandTypes` or
`operandTypesAbs`). -/
def registersFitIn (types : DataType → List DataType) (t : DataType) (dst : LAtom)
    (srcs : List LAtom) : Bool :=
  (dst :: srcs).all (declaredIn (types t)) && Sem.canWrite t dst && srcs.all (Sem.canRead t)

/-- Why a destination is refused, if it is: a component of a vector register under a guard
(D1), or with `.sat` where the device does not clamp a result written to a component (D2,
for the instructions whose unit found it). -/
def componentRefusal (op : String) (guarded satRefused : Bool) (dst : LAtom) : Option String :=
  if Sem.guardSafe dst then none
  else if guarded then some s!"{op}: a guarded write to a component of a vector register"
  else if satRefused then some s!"{op}.sat: a component of a vector register as destination"
  else none

/-- The values of an instruction of type `t` with two sources, one for each element,
element 0 first: `op i x y` for element `i` of the sources, decoded in the format. -/
def lanes (t : DataType) (fmt : FloatFormat) (op : Nat → FVal → FVal → FVal)
    (a b : BitVec t.width) : List FVal :=
  (List.range t.count).map fun i => op i (fmt.decode (t.lane a i)) (fmt.decode (t.lane b i))

/-- The same with one source. -/
def lanes1 (t : DataType) (fmt : FloatFormat) (op : Nat → FVal → FVal) (a : BitVec t.width) :
    List FVal :=
  (List.range t.count).map fun i => op i (fmt.decode (t.lane a i))

/-- The same with three sources. -/
def lanes3 (t : DataType) (fmt : FloatFormat) (op : Nat → FVal → FVal → FVal → FVal)
    (a b c : BitVec t.width) : List FVal :=
  (List.range t.count).map fun i =>
    op i (fmt.decode (t.lane a i)) (fmt.decode (t.lane b i)) (fmt.decode (t.lane c i))

theorem length_lanes (t : DataType) (fmt : FloatFormat) (op : Nat → FVal → FVal → FVal)
    (a b : BitVec t.width) : (lanes t fmt op a b).length = t.count := by
  simp [lanes]

theorem getElem?_lanes (t : DataType) (fmt : FloatFormat) (op : Nat → FVal → FVal → FVal)
    (a b : BitVec t.width) {i : Nat} (hi : i < t.count) :
    (lanes t fmt op a b)[i]? = some (op i (fmt.decode (t.lane a i)) (fmt.decode (t.lane b i))) := by
  simp [lanes, hi]

theorem length_lanes1 (t : DataType) (fmt : FloatFormat) (op : Nat → FVal → FVal)
    (a : BitVec t.width) : (lanes1 t fmt op a).length = t.count := by
  simp [lanes1]

theorem length_lanes3 (t : DataType) (fmt : FloatFormat) (op : Nat → FVal → FVal → FVal → FVal)
    (a b c : BitVec t.width) : (lanes3 t fmt op a b c).length = t.count := by
  simp [lanes3]

/-- Two element functions that agree on every element give the same values. -/
theorem lanes_congr (t : DataType) (fmt : FloatFormat) {op op' : Nat → FVal → FVal → FVal}
    (a b : BitVec t.width) (h : ∀ i x y, op i x y = op' i x y) :
    lanes t fmt op a b = lanes t fmt op' a b := by
  simp [lanes, h]

end Half

end Instructions

end PTX
