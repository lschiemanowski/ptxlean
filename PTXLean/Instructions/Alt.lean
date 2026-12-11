module

public import PTXLean.Instructions.Floats

/-!
# What the instructions on the alternate formats share (9.7.6)

Written by the unit of `add` on the alternate formats (9.7.6.1), the first of its group, for
the others: `sub`, `mul` and `fma` (9.7.6.2 to 9.7.6.4). A later unit takes what fits its
section and may add to this file (`docs/protocol.md`, section 2: the gate lists the change,
and the merger and the reviewer read it).

* **The formats** are the core's (`FloatKind.format?`, `Core/Types/Float.lean`), from the
  alternate floating-point data formats of the spec (5.2.3) with what decoding every
  encoding on a GPU settled: `.e5m2` with infinities and NaNs as in IEEE 754, `.e4m3`
  with the two NaNs `0x7f` and `0xff` and no infinity, `.e3m2`, `.e2m3` and `.e2m1` with
  neither, `.ue8m0` with no sign, no zero and the one NaN `0xff`. Nothing is added here.
* **The types of a form** (`sources`, `results`): a form names the type of `d` and `c`
  (`.cdtype`: `.e5m2x4` or `.e4m3x4`) and then that of `a` (`.atype`: those two,
  `.e3m2x4`, `.e2m3x4`, `.e2m1x4`, `.e2m1p4x4`, `.ue8m0x4`). Each is a packed type of four
  elements (5.2.5); an operand of it is a `.b32` register, or a `.b16` register for
  `.e2m1x4` ("Operands `d` and `c` must be of type `.b32`. When `.atype` is `.e2m1x4`,
  operand `a` must be of type `.b16`; otherwise operand `a` must be of type `.b32`"), which
  is what `Sem.canRead` and `Sem.canWrite` say for these types. A constant is not an
  operand of them: the core converts no constant to a packed type (`Const.toBits?`, 4.5).
* **The four elements** (`element`): element `i` of an operand is the lane `i` of its type
  (`DataType.lane`), decoded in the format of the type's elements. The lanes are the bits
  the semantics of the sections give: `a[8i : 8i+7]` for the 8-bit formats and `.ue8m0`,
  `a[8i : 8i+5]` for the 6-bit ones, `a[8i : 8i+3]` for `.e2m1p4x4` and `a[4i : 4i+3]` for
  `.e2m1x4`. The bits of a byte above its element are not read.
* **The rounding to the destination** (`round`): the exact result, rounded to nearest with
  ties to even in the format of `.cdtype`, the only rounding modifier the group has
  (`.rn`, "the default value of rounding modifier is `.rn`"). A result is beyond the
  format when the rounding, done as though the exponent had no upper bound, gives a number
  above its largest (`FloatFormat.roundRat`; an infinity is beyond it too). Then:
  - with `.satfinite` it is the largest number of the format with the sign of the result:
    "If the absolute value of output (ignoring sign) is greater than MAX_NORM of the
    specified destination format, then the result is sign-preserved MAX_NORM";
  - without it, for `.e4m3` it is a NaN: "In absence of `.satfinite` for `.e4m3x4`
    destination format, results beyond the largest representable in the destination format
    are converted to NaN";
  - without it, for `.e5m2` it is the infinity of its sign: the sections have no sentence
    like the one for `.e4m3`, and this is IEEE 754's rounding to nearest in a format that
    has infinities, read from "rounded to the destination type"; the sections say nothing
    more of it.
  A NaN stays a NaN, with `.satfinite` too: its absolute value is not greater than
  anything. Which NaN is not said for either format (5.2.3 names two for `.e4m3` and
  chooses none); the oracle chooses one (`writeFloats`).
* **What is open, and the model has no value for** (`unsaid`, `write`): for `.e4m3`
  without `.satfinite`, the sentence does not say whether "results" are the exact ones or
  the rounded ones. The two readings differ where the exact result is above 448 in
  magnitude and rounds to 448, which is up to 464 (a tie, which goes to the even 448): read
  as exact it is a NaN, read as rounded it is 448 of its sign. The device that would settle
  it is not at hand, so there the instruction stops as `unsupported` at run time, with a
  reason that names the sentence (`unsaidWhy`), if any of its elements is such a result.
  Up to 448 the result is the rounded value, where rounding leaves the format it is a NaN,
  and with `.satfinite` it is 448 of its sign in the whole band: there the readings agree.
  `round` gives the value of the second reading, and `write` does not write it.
* **The modifiers** (`modifiers`): `.rn` and `.satfinite` each at most once, before the
  types in the order `{.rnd}{.satfinite}` of the syntax lines of the group, or
  `.satfinite` after the types as the last modifier, as the example of 9.7.6.1 writes it
  (`add.rn.e5m2x4.e4m3x4.satfinite`). Every other modifier is refused, by name where it is
  one of PTX's rounding modifiers.
* **Fusion** (`mark`): without a rounding modifier an `add` "may be optimized
  aggressively by the code optimizer. In particular, mul/add sequences with no rounding
  modifiers may be optimized to use fused-multiply-add instructions", the note of every
  section of the group. The exact product a `mul` of the group leaves carries the mark of
  its `.cdtype` (`fusionTag` without `.ftz`); an addition uses a product with the mark of
  its own `.cdtype`, in `c`, or in `a` where `a` has the same type.
* **A component of a vector register as destination under a guard** is refused, the first
  component with the others (`docs/deviations.md`, D1), as for every instruction.
* **The features** (`since`): the forms are from PTX 9.4 and are supported on `sm_100a`
  and `sm_103a`, the words of the four sections.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Alt

/-- The types of `a` (`.atype`). -/
def sources : List DataType :=
  [.e5m2x4, .e4m3x4, .e3m2x4, .e2m3x4, .e2m1x4, .e2m1p4x4, .ue8m0x4]

/-- The types of `d` and `c` (`.cdtype`). -/
def results : List DataType := [.e5m2x4, .e4m3x4]

/-- The names of the types agree with those of `Floats.lean`. -/
theorem names_sources : sources.map DataType.name? = altTypes.map some := by decide

theorem names_results : results.map DataType.name? = altResults.map some := by decide

/-- PTX's rounding modifiers of floating-point results; of them the group has `.rn`. -/
def roundings : List String := ["rn", "rna", "rz", "rm", "rp", "rs"]

/-- The modifiers of an instruction that are neither a rounding modifier nor `.satfinite`:
its types, in the order it names them. -/
def typeMods (i : LInstr) : List String :=
  i.mods.filter fun m => !roundings.contains m && m != "satfinite"

/-- The instruction names a type of the group. -/
def namesAlt (i : LInstr) : Bool := i.mods.any altTypes.contains

/-- The place of a modifier in the syntax lines of the group: `.rn`, `.satfinite`, then the
types. -/
def rank (m : String) : Nat :=
  if roundings.contains m then 0 else if m == "satfinite" then 1 else 2

/-- The modifiers are in the order of the syntax, or `.satfinite` is the last of them. -/
def inOrder (mods : List String) : Bool :=
  let ms := if mods.getLast? == some "satfinite" then mods.dropLast else mods
  (ms.zip ms.tail).all fun (a, b) => rank a ≤ rank b

/-- What every form of the group asks of its modifiers besides its types: each of `.rn` and
`.satfinite` at most once, no other rounding modifier, nothing that is not a type, and the
order of the syntax. Gives whether the instruction names `.rn` and whether it has
`.satfinite`. -/
def modifiers (op : String) (i : LInstr) : Except DecodeError (Bool × Bool) :=
  let count (m : String) : Nat := (i.mods.filter (· == m)).length
  if i.mods.any fun m => roundings.contains m && m != "rn" then
    invalid s!"{op}: .rn is the only rounding modifier of the alternate formats"
  else if count "rn" > 1 || count "satfinite" > 1 then invalid s!"{op}: a modifier twice"
  else if (typeMods i).any fun m => (DataType.ofName? m).isNone then
    invalid s!"{op}: a modifier that does not go with the alternate formats"
  else if !inOrder i.mods then
    invalid s!"{op}: the modifiers are not in the order of the syntax: .rnd, .satfinite, the types"
  else .ok (i.mods.contains "rn", i.mods.contains "satfinite")

/-- The value of element `i` of an operand of type `t`, decoded in the format of its
elements; `i` is 0 to 3. -/
def element (t : DataType) (x : BitVec t.width) (i : Nat) : FVal :=
  match formatOf t with
  | some fmt => fmt.decode (t.lane x i)
  | none     => .nan

/-- The values of an instruction with two sources of types `ta` and `tc`, one for each of
the four elements of the result, element 0 first: `op i x y` for element `i` of the
two sources. -/
def lanes (ta tc : DataType) (op : Nat → FVal → FVal → FVal) (a : BitVec ta.width)
    (c : BitVec tc.width) : List FVal :=
  (List.range 4).map fun i => op i (element ta a i) (element tc c i)

theorem length_lanes (ta tc : DataType) (op : Nat → FVal → FVal → FVal)
    (a : BitVec ta.width) (c : BitVec tc.width) : (lanes ta tc op a c).length = 4 := by
  simp [lanes]

/-- An exact result rounded to nearest in the format of the destination type `t`, with
`.satfinite` if `sat`. A result beyond the format is the largest number of its sign with
`.satfinite`, and otherwise the infinity of its sign where the format has one and a NaN where
it has none. -/
def round (t : DataType) (sat : Bool) (exact : FVal) : FVal :=
  match formatOf t with
  | some fmt =>
    match fmt.round .rn exact with
    | .inf neg =>
      if sat then .finite (if neg then -fmt.maxFinite else fmt.maxFinite)
      else if fmt.specials == .ieee then .inf neg
      else .nan
    | v => v
  | none => .nan

/-- The exact result is one the section gives no value for: the destination is `.e4m3x4`,
without `.satfinite`, the magnitude of the result is above MAX_NORM (448), and rounding to
nearest gives MAX_NORM, which is where it is at most 464. "Results beyond the largest
representable in the destination format are converted to NaN" does not say whether the
results are the exact ones or the rounded ones; read the first way such a result is a NaN,
read the second way it is 448 of its sign. Both readings agree everywhere else, and
`.satfinite` gives 448 of the sign in the whole band. -/
def unsaid (t : DataType) (sat : Bool) (exact : FVal) : Bool :=
  t == .e4m3x4 && !sat &&
    match formatOf t, exact with
    | some fmt, .finite q =>
      (decide (fmt.maxFinite < q) || decide (q < -fmt.maxFinite)) &&
        match fmt.round .rn exact with
        | .finite _ => true
        | _ => false
    | _, _ => false

/-- Why a result the section gives no value for stops the program (`unsaid`). -/
def unsaidWhy : String :=
  "a result of .e4m3x4 without .satfinite above 448 that rounds to 448: \"results beyond the " ++
    "largest representable in the destination format are converted to NaN\" does not say " ++
    "whether before or after rounding"

/-- Write the exact results `exacts`, one for each element, rounded to the destination type
`t` with `.satfinite` if `sat` (`round`); where one of them is a result the section gives no
value for (`unsaid`), the program stops as `unsupported`. -/
def write (t : DataType) (sat : Bool) (dst : LAtom) (exacts : List FVal) : Prog Eff Unit :=
  if exacts.any (unsaid t sat) then Sem.unsupported unsaidWhy
  else writeFloats t dst (exacts.map (round t sat))

/-- The mark of an exact product a multiplication of the group leaves, and that an addition
of the type `t` uses. -/
def mark (t : DataType) : Nat := fusionTag t false

/-- Why a destination is refused, if it is: a component of a vector register under a guard
(D1). -/
def componentRefusal (op : String) (guarded : Bool) (dst : LAtom) : Option String :=
  if Sem.guardSafe dst then none
  else if guarded then some s!"{op}: a guarded write to a component of a vector register"
  else none

/-- When the forms are there: "introduced in PTX ISA version 9.4", "supported on the
following architectures: `sm_100a`, `sm_103a`". -/
def since : Availability :=
  [{ since := ⟨9, 4⟩, rule := .exact 100 }, { since := ⟨9, 4⟩, rule := .exact 103 }]

end Alt

end Instructions

end PTX
