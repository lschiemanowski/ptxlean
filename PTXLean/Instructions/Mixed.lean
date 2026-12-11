module

public import PTXLean.Instructions.Floats

/-!
# What the mixed-precision instructions share (9.7.5)

Written by the unit of mixed-precision `add` (9.7.5.1), the first of its group, for the
others: `sub`, `fma` and `mul` (9.7.5.2 to 9.7.5.4). A later unit takes what fits its
section and may add to this file (`docs/protocol.md`, section 2: the gate lists the change,
and the merger and the reviewer read it).

"Mixed precision floating-point instructions operate on data with varied floating point
precision. Before executing the specified operation, operands with different precision
needs to be converted such that all the instruction operands can be represented with a
consistent floating-point precision" (9.7.5).

* **The types of a form.** A form names two types or more after its modifiers, each one
  the type of an operand: `add.f32.f16 d, a, c` has `d` and `c` of `.f32` and `a` of
  `.f16`; `add.f32x2.f16x2.f32x2 d, a, c` names the type of `d`, of `a` and of `c` in that
  order. The 16-bit types are `.f16` and `.bf16` (`narrow`), packed in pairs `.f16x2` and
  `.bf16x2` (`narrowPacked`); the wide ones `.f32` and `.f32x2`. `typeMods` takes them
  from the modifiers; which lists of types a section has is its own.
* **Widening a source exactly.** Every number of `.f16` (5 bits of exponent, 10 of
  fraction) and of `.bf16` (8 and 7, 5.2.3) is a number of `.f32` (8 and 23), with the
  same value: the conversion to `.f32` changes no value, and the operation computes on
  the values of the sources as they are (`element`: the value of element `i` of a source,
  decoded in the format of its type; for a scalar type element 0 is the whole). A
  conversion down is a rounding, which the section of each instruction gives.
* **The modifiers** (`modifiers`): a rounding modifier of the four, `.ftz` and `.sat` each
  at most once, before the types, in the order `{.rnd}{.ftz}{.sat}` of the syntax lines of
  the group; `ptxas` takes other orders as well, which the units mark `STRICTER`. A unit
  whose section shows `.sat` after the types in an example says so (`satLast`).
* **The features** (`Features`): the forms on `.f32` with `.f16` and with `.bf16` are from
  PTX 8.6 and require `sm_100` (each a feature of its own, by the name `ptxas` gives it);
  those on packed types are from PTX 9.4 and are "supported on following family-specific
  architectures: `sm_107f` or higher in the same family". `add`, `sub` and `fma` have both
  notes in these words: `scalarSince` and `packedSince`, the rows of the feature table.
* **A component of a vector register as destination under a guard** is refused, the first
  component with the others (`docs/deviations.md`, D1), as for every instruction.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Mixed

/-- The 16-bit types of the group. -/
def narrow : List DataType := [.f16, .bf16]

/-- The packed 16-bit types of the group. -/
def narrowPacked : List DataType := [.f16x2, .bf16x2]

/-- The rounding modifiers. -/
def roundings : List (String × RoundingMode) :=
  [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

/-- The modifiers that are not a rounding modifier or a type. `.cc` and `.satfinite` are
here so that a form with them is refused by name: `.cc` goes with the integer types, and
`.satfinite` with the alternate formats (9.7.6). -/
def flags : List String := ["ftz", "sat", "cc", "satfinite"]

/-- The modifiers of an instruction that are neither a rounding modifier nor a flag: its
types, in the order it names them. -/
def typeMods (i : LInstr) : List String :=
  i.mods.filter fun m => (roundings.lookup m).isNone && !flags.contains m

/-- The place of a modifier in the syntax lines of the group: the rounding modifier,
`.ftz`, `.sat`, then the types. -/
def rank (m : String) : Nat :=
  if (roundings.lookup m).isSome then 0 else if m == "ftz" then 1 else if m == "sat" then 2
  else 3

/-- The modifiers are in the order of the syntax. With `satLast`, `.sat` may also stand
after the types, as the last modifier. -/
def inOrder (satLast : Bool) (mods : List String) : Bool :=
  let ms := if satLast && mods.getLast? == some "sat" then mods.dropLast else mods
  (ms.zip ms.tail).all fun (a, b) => rank a ≤ rank b

/-- What every form of the group asks of its modifiers besides its types: each flag once,
one rounding modifier at most, no `.cc`, and the order of the syntax. `.satfinite` and
`.ftz` are left to the unit, whose section says where they go. Gives the rounding modifiers
there are. -/
def modifiers (op : String) (satLast : Bool) (i : LInstr) : Except DecodeError (List RoundingMode) :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid s!"{op}: a modifier twice"
  else if rnds.length > 1 then invalid s!"{op}: more than one rounding modifier"
  else if i.mods.contains "cc" then invalid s!"{op}: .cc does not go with a floating-point type"
  else if !inOrder satLast i.mods then
    invalid s!"{op}: the modifiers are not in the order of the syntax: .rnd, .ftz, .sat, the types"
  else .ok rnds

/-- The value of element `i` of a source of type `t`, decoded in the format of its
elements: for `.f16` and `.bf16` a number of `.f32` with the same value. A scalar type has
element 0, the whole value. -/
def element (t : DataType) (x : BitVec t.width) (i : Nat) : FVal :=
  match formatOf t with
  | some fmt => fmt.decode (t.lane x i)
  | none     => .nan

/-- The values of an instruction with two sources of types `ta` and `tc`, one for each
element of a result with `n` elements, element 0 first: `op i x y` for element `i` of the
two sources. -/
def lanes (ta tc : DataType) (n : Nat) (op : Nat → FVal → FVal → FVal) (a : BitVec ta.width)
    (c : BitVec tc.width) : List FVal :=
  (List.range n).map fun i => op i (element ta a i) (element tc c i)

theorem length_lanes (ta tc : DataType) (n : Nat) (op : Nat → FVal → FVal → FVal)
    (a : BitVec ta.width) (c : BitVec tc.width) : (lanes ta tc n op a c).length = n := by
  simp [lanes]

theorem getElem?_lanes (ta tc : DataType) (n : Nat) (op : Nat → FVal → FVal → FVal)
    (a : BitVec ta.width) (c : BitVec tc.width) {i : Nat} (hi : i < n) :
    (lanes ta tc n op a c)[i]? = some (op i (element ta a i) (element tc c i)) := by
  simp [lanes, hi]

/-- Why a destination is refused, if it is: a component of a vector register under a guard
(D1), or with `.sat` where the device does not clamp a result written to a component (D2,
for the instructions whose unit found it). -/
def componentRefusal (op : String) (guarded satRefused : Bool) (dst : LAtom) : Option String :=
  if Sem.guardSafe dst then none
  else if guarded then some s!"{op}: a guarded write to a component of a vector register"
  else if satRefused then some s!"{op}.sat: a component of a vector register as destination"
  else none

/-- The features of one instruction of the group, by the names `ptxas` gives them where it
knows them: the forms on `.f32` with `.f16` and with `.bf16`, and the forms on packed
types. -/
structure Features where
  f16    : Feature
  bf16   : Feature
  packed : Feature

/-- The feature of a form on `.f32` with the 16-bit type `n`. -/
def Features.scalar (fs : Features) (n : DataType) : Feature :=
  if n == .bf16 then fs.bf16 else fs.f16

/-- When the forms on `.f32` with `.f16` or `.bf16` are there: "`.f32.{f16/bf16}`
introduced in PTX ISA version 8.6", "requires `sm_100` or higher". -/
def scalarSince : Availability := [{ since := ⟨8, 6⟩, rule := .atLeast 100 }]

/-- When the forms on packed types are there: "with `.f16x2`/`.bf16x2`/`.f32x2` types
introduced in PTX ISA version 9.4", "supported on following family-specific architectures:
`sm_107f` or higher in the same family". -/
def packedSince : Availability := [{ since := ⟨9, 4⟩, rule := .family 107 }]

end Mixed

end Instructions

end PTX
