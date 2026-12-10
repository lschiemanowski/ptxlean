module

public import PTXLean.Instructions.Selp
public import PTXLean.Instructions.Setp

/-!
# `slct` (9.7.7.4)

```
slct.dtype.s32        d, a, b, c;
slct{.ftz}.dtype.f32  d, a, b, c;

.dtype = { .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64 };
```

"Select one source operand, based on the sign of the third operand." "Conditional
selection. If c >= 0, a is stored in d, otherwise b is stored in d. Operands d, a, and b
are treated as a bitsize type of the same width as the first instruction type; operand c
must match the second instruction type (.s32 or .f32). The selected input is copied to the
output without modification": `d = (c >= 0) ? a : b`.

| Form | | Checked |
|---|---|---|
| `slct.dtype.s32`, each of the eleven `.dtype` | defined: the bits of `a` where `c`, a signed 32-bit integer, is not negative, those of `b` where it is | the device: random programs, and the probe |
| `slct.dtype.f32`, each `.dtype` | defined: the bits of `a` where `c >= 0` (also `c` = -0, "negative zero equals zero", and a negative subnormal number is less than zero), those of `b` where `c` is negative or a NaN ("the comparison is ordered and operand b is selected") | the device: random programs, and the probe with every NaN kind, both zeros, both infinities, the smallest and the largest subnormal and the smallest normal number of either sign |
| `slct.ftz.dtype.f32`, each `.dtype` | defined: the same, with a subnormal `c` flushed to a zero of its sign first, so that `a` is selected | the same |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`): a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `slct`: where the guard is false, the second component of a `.v2` register gets the value of the first. The first component keeps its value, as the spec says, and is refused with the others | the probe records the first and the second component of a `.v2` register, for the eleven types with the three kinds of `c` |

The form is the selection of the group (`CompareSelect.Select`) with `c` read with the
second type, and `.ftz`; this file gives the decoder and the value. Nothing else of the
section is refused: the device did what the section says in every other case the probe
ran.

**What the result is.** "The selected input is copied to the output without
modification": nothing is computed from `a` or `b`, and the result has the bits of the
source chosen, whatever `.dtype` is. With `.f32` and `.f64` as `.dtype` that is so for every
encoding: a NaN keeps its payload and its sign, a zero its sign. `.dtype` gives `d`, `a` and
`b` a width and nothing more.

**`c >= 0`** is the comparison `ge` of `setp` (`Setp.holds`) of `c` and zero with the second
type: for `.s32` of the signed value; for `.f32` of the values the bits stand for, ordered,
so that a NaN of any kind and either sign selects `b`, a zero of either sign selects `a`,
and with `.ftz` a subnormal `c` is a zero of its sign ("flushes subnormal values of operand
c to sign-preserving zero, and operand a is selected"). Without `.ftz` a negative subnormal
`c` is less than zero and selects `b` ("By default, subnormal numbers are supported"). So
`slct.dtype.ct d, a, b, c` gives what `setp.ge{.ftz}.ct p, c, 0; selp.dtype d, a, b, p`
gives (`value_eq_selp`, proved). The sentence on `sm_1x`, where `slct.dtype.f32` flushes
without `.ftz`, is outside the range of the project, which is PTX 7.0 and later on `sm_70`
and later: none of those targets is `sm_1x`.

**The operands.** "Operands d, a, and b are treated as a bitsize type of the same width as
the first instruction type": the form reads and writes them with the bit-size type of that
width (`bitType`; `.b16`, `.b32` or `.b64`), so that a register of any type of the width
could be one. `ptxas` takes fewer, and the decoder follows it where it is narrower. Asked
for each `.dtype` with every register type of its width as `d`, as `a` and as `b`, it takes
the types compatible with `.dtype` by 5.2.1 (with a bit-size `.dtype` every type of its
width; with an integer type the integer types of its width and the bit-size one; with
`.f32` and `.f64` the bit-size one) and, beyond 5.2.1, an `.f16x2` register with `.u32` and
`.s32` (`halfPair`), which the decoder takes too; and it refuses ("Arguments mismatch") an
`.f32` register with `.u32` and `.s32`, a `.u32` or `.s32` one with `.f32`, an `.f16` one
with `.u16` and `.s16`, an `.f64` one with `.u64` and `.s64`, an `.f16x2` one with `.f32`,
and a `.bf16` or `.bf16x2` one with every type. A register wider or narrower than `.dtype`
is no operand, and in particular no destination (`slct.u32.s32` with a `.u64` destination,
`slct.u16.s32` with a `.u32` one: "Arguments mismatch"); a destination is exactly as wide
as `.dtype`, and the model writes all of it. A component of a vector register of such a
type is an operand, and as `a` or `b` a constant that has a value of `.dtype`
(`Const.toBits?`): an integer with the integer and bit-size types, its low bits (4.5.1); a
floating-point constant with `.f32` and `.f64`, rounded to single precision with `.f32`,
and as its bits with `.b32` (`0f`) and `.b64` (`0d` and decimal ones). The form keeps such a
constant as its value of `.dtype` (`asBits`). "operand c must match the second instruction
type": a register of a type compatible with `.s32` (`.s32`, `.u32`, `.b32`) or with `.f32`
(`.f32`, `.b32`), a component of one, or a constant that has a value of the type: with
`.s32` an integer, its low 32 bits; with `.f32` a `0f`, `0d` or decimal constant, a double
rounded to the nearest single. Not an integer with `.f32`, nor a floating-point constant
with `.s32`, nor a predicate (`ptxas`: "Arguments mismatch").

**The modifiers** stand in the order of the syntax: `.ftz`, `.dtype`, the second type. The
second type is `.s32` or `.f32`, and `ptxas` refuses every other one the probes tried
(`.u32`, `.b32`, `.s64`, `.f64`, `.s16`, `.f16`); `.ftz` only with `.f32` ("Modifier .ftz applies only to .f32 comparisons"; `ptxas`:
"Illegal modifier '.ftz'"). No other modifier.

**Where this follows the spec, and `ptxas` takes more** (`STRICTER`, each a probe of
`scripts/probes/instructions.sh`, and those the sweep tries marks of it in
`units/9.7.7.4.marks`): `.ftz` after `.dtype` or after the second type
(`slct.u32.ftz.f32`, `slct.u32.f32.ftz`); a single-precision constant (`0f`) as `a` or `b`
of `slct.f64`; the address of a variable with an offset (`g+4`) and the name of a device
function or of the kernel as `a`, `b` or `c`, which the spec gives to `mov` (6.4.1,
9.7.10.3). `ptxas` accepts these; what it makes of them, and what the device does with them,
was not looked at.

**Where this follows `ptxas`, which is narrower than the text**: the registers of `d`, `a`
and `b` (above: `.dtype` and 5.2.1, and `.f16x2` with `.u32` and `.s32`); the bit bucket is not a destination ("Result discard mode is not allowed
for instruction 'slct'"). A special register is not a source, which the spec says itself:
special registers are "accessed through mov or cvt instructions" (chapter 10).

**What the probe ran.** `scripts/probes/slct.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the model.
For each of the eleven `.dtype` with `.s32`, `.f32` and `.ftz .f32`: the grid of `c` (ten
values for `.s32`, among them 0, -1, `2^31 - 1` and `-2^31`; twenty-two for `.f32`: both
zeros, 1 and -1, the smallest and the largest subnormal, the smallest normal and the
largest finite number of either sign, both infinities, four quiet and four signalling
NaNs with payloads and of either sign); the grid of the sources (every value of the list of
`.dtype`, NaNs with payloads, signed zeros, subnormal numbers and infinities for `.f32` and
`.f64` and as bits for `.b32` and `.b64`, as `a` and as `b`, from registers and as
constants); constants as `c` (with `.s32` integers with bits above 32 and `WARP_SZ`; with
`.f32` `0f`, `0d` and decimal ones, among them doubles that round to the smallest negative
subnormal single and to a negative zero); `c` moved into its register from a constant;
registers of each type `.dtype` and the second type take, components as `a`, `b` and `c`;
sources written by an instruction of another kind; every guard (`@p`, `@q`, `@!p`, `@!q`,
two that hold and two that do not) with `c` not negative and negative (and with `.f32` a
NaN and a negative subnormal number) over the values before `0x5a5a5a5a`, `0x80000000`,
`0x8000`, `0x3f800000`, `0x5a5a5a5a5a5a5a5a` and `0x8000000000000000` cut to the type (six
distinct ones for 64 bits, five for 32, three for 16);
components of a `.v2` register as destination with and without a guard; the destination as
`a`, `b` and `c`; and the two examples of the section: 8,983 cases.

**The guard.** `slct` does not share D27 of `set`. The grid of the guard is 2,120 cases:
each of the eleven `.dtype` with `.s32`, `.f32` and `.ftz .f32`, under each of the four
guards, with each `c` above, over each value before; 1,060 of them under a guard that does
not hold, where the destination kept its value in every case, also with `.f32` as `.dtype`
and with the 16-bit types, and 1,060 under one that holds, where it got the section's value;
the same at `-O0` and at `-O3`. Beside it 264 cases with constants as `a` and `b` under the
four guards. The reason is in the disassembly (`slct.py --sass`, each form at `-O0` and
`-O3`): where `set` converts the destination after the guarded select with instructions
that carry no guard, the code of `slct` ends in the select that the guard decides (`-O0`:
`SEL d, new, old, P`; `-O3`: loads of `a` or `b` into the destination predicated on the
comparison and on the guard), and nothing after it writes the destination.

`scripts/probes/slct-vectors.py` writes what the device gives into
`Tests/Instructions/SlctVectors.lean` for the cases of the probe in which the instruction
is executed and whose form the model defines, where the model's result is checked against
every row. `Tests/Instructions/Slct.lean` has examples chosen by hand, and one for each case
of `slct` in `scripts/probes/instructions.sh`.

**With the optimizer.** What this file defines holds for modules assembled with `ptxas
-O0`, which the model is of (`docs/design.md`, 9.1). With `ptxas -O3` the device gives the
same in every case of the probe, except for `slct.s32.s32` with a constant `c`, or one moved
into a register from a constant, whose low 32 bits are `0x7f800001`, `0x7fc00000`,
`0x7ffffffe`, `0x7fffffff` or `0x80000000` (thirteen cases): the assembler decides the
selection as if `c` were a single, and selects `b` for `2^31 - 1` and `a` for `-2^31`;
`0x7f800000` and `0x80000001` on either side give the section's result. That is what the
optimizer changes, D30 of `docs/deviations.md`, and outside the model.

**Random programs** are those of `lake exe instrfuzz`, whose generator `genSlct` has the
eleven `.dtype` with `.s32`, `.f32` and `.ftz .f32`; for `d`, `a`, `b` and `c` registers
of the types of the fuzzer's pool that each takes (`.b16`, `.u16`, `.s16`, `.b32`, `.u32`,
`.s32`, `.f32`, `.b64`, `.u64`, `.s64`, `.f64`: the pool has no `.f16` and no `.f16x2`
register, which the probe runs instead), components of the `.v4 .b32` register as
destination and as source, constants as `a`, `b` and
`c` (for `c` with `.f32` the edges of single precision among them), and guards. A program
does not record whether a guard held, so these programs do not show that a guard that does
not hold was compared; the probe compares it with the spec.

**Versions and targets.** "Introduced in PTX ISA version 1.0"; "`slct.f64` requires
`sm_13` or higher", which is the feature of the type `.f64` (`Instructions/Features.lean`):
a form names its `.dtype` as a feature, and the second type, `.s32` or `.f32`, is there on
every target. Asked of `ptxas` for PTX 9.2 and `sm_120` only.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Slct

/-- `slct{.ftz}.t.ct d, a, b, c`: a selection of the group, with `c` read with the second
type `ct`, and `.ftz`. -/
structure Form where
  ftz : Bool
  /-- `.dtype`, the first type. `sel.t` is the bit-size type of its width, with which `d`,
  `a` and `b` are read and written. -/
  dt  : DataType
  sel : CompareSelect.Select
deriving DecidableEq, Repr

/-- The types of `d`, `a` and `b` (`.dtype`). -/
def types : List DataType := CompareSelect.types

/-- The second type, the type of `c`. -/
def ctypes : List DataType := [.s32, .f32]

/-- The operands of the form can be read and written: `d`, `a` and `b` with `.dtype`, `c`
with the second type. -/
def Form.typed (f : Form) : Bool := CompareSelect.Select.typed f.sel

/-- The bit-size type of the width of `t`, with which "Operands d, a, and b are treated". -/
def bitType (t : DataType) : DataType :=
  if t.width == 16 then .b16 else if t.width == 32 then .b32 else .b64

/-- A register of `.f16x2` with `.u32` or `.s32` as `.dtype`: an operand of the width of the
bit-size type that 5.2.1 does not make compatible with the integer type, and that `ptxas`
takes for `slct` (it refuses `.f32` with `.u32` and `.s32`, and `.f16` with `.u16` and
`.s16`). -/
def halfPair (t : DataType) : LAtom → Bool
  | .reg r _ => (t == .u32 || t == .s32) && r.type.base == .f16x2
  | _        => false

/-- A constant as `a` or `b`, as its value of `.dtype`: an integer constant cut to the
width, a floating-point one with `.f32` rounded to single precision (4.5.1, 4.5.2;
`Const.toBits?`). The form keeps that value as an integer constant, which the bit-size type
reads as the same bits. -/
def asBits (t : DataType) : LAtom → LAtom
  | .imm k =>
    match k.toBits? t with
    | some v => .imm (.u64 (v.setWidth 64))
    | none   => .imm k
  | a => a

/-- The form from its two type names, checked: `.dtype` one of `types`, the second type one
of `ctypes`, `.ftz` only with `.f32`; then four operands (`CompareSelect.Select.make`). -/
def withTypes (i : LInstr) (ftz : Bool) (dn cn : String) : Except DecodeError Form :=
  match DataType.ofName? dn, DataType.ofName? cn with
  | some t, some ct =>
    if !types.contains t then invalid "slct: a destination type the instruction does not have"
    else if !ctypes.contains ct then invalid "slct: the second type is .s32 or .f32"
    else if ftz && ct != .f32 then invalid "slct: .ftz applies only to .f32 comparisons"
    else
      match i.operands.mapM atom? with
      | some [d, a, b, c] =>
        if !(isRegister d && (Sem.canWrite t d || halfPair t d)) then
          invalid "slct: the destination is a register of the size of the type"
        else if !([a, b].all fun x => isValue x && (Sem.canRead t x || halfPair t x)) then
          invalid "slct: a source is a register of the size of the type, or a constant"
        else
          (CompareSelect.Select.make "slct" (bitType t) ct i.guarded d (asBits t a) (asBits t b) c
            "c is a register or a constant of the second type").map fun s => ⟨ftz, t, s⟩
      | _ => invalid "slct: four operands, a destination and three sources, are expected"
  | _, _ => invalid "slct: not a type"

/-- Which form an instruction is: `slct.dtype.ct` or `slct.ftz.dtype.ct`, the modifiers in
the order of the syntax. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.mods with
  | ["ftz", dn, cn] => withTypes i true dn cn
  | [dn, cn] =>
    if dn == "ftz" || cn == "ftz" then invalid "slct: two types are expected"
    else withTypes i false dn cn
  | _ =>
    if i.mods.contains "ftz" && i.mods.length == 3 then
      invalid "slct: the modifiers are not in the order of the syntax: .ftz, .dtype, the second type"
    else invalid "slct: two types, .dtype and .s32 or .f32, and .ftz before them, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its `.dtype`. "Introduced in PTX ISA version 1.0";
"`slct.f64` requires `sm_13` or higher", which is the feature of `.f64`. -/
def features (f : Form) : List Feature := f.dt.feature?.toList

/-- `c >= 0` for the bits `v` of `c` of the type `ct`: the comparison `ge` of `setp` with
zero, with `.ftz` if `ftz`. -/
def nonneg (ftz : Bool) (ct : DataType) (v : BitVec ct.width) : Bool := Setp.holds .ge ftz ct v 0

/-- The result for the sources `x` and `y` and `c` = `v`: "d = (c >= 0) ? a : b". -/
def value (ftz : Bool) (t ct : DataType) (x y : BitVec t.width) (v : BitVec ct.width) :
    BitVec t.width :=
  if nonneg ftz ct v then x else y

def exec (f : Form) : Prog Eff Control := CompareSelect.Select.exec (value f.ftz) f.sel

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## `slct`, `setp` and `selp` -/

/-- Zero as a constant of the second type: an integer for `.s32`, `0f00000000` for `.f32`. -/
def zero (ct : DataType) : LAtom := .imm (if ct == .f32 then .f32 0 else .s64 0)

/-- `setp.ge{.ftz}.ct p, c, 0` of the form, whose first destination is the bit bucket. -/
def Form.toSetp (f : Form) : Setp.Form :=
  ⟨.ge, f.ftz, f.sel.ct, .bucket, none, f.sel.c, zero f.sel.ct, none⟩

/-- **`slct` is `setp.ge` and `selp`.** `slct{.ftz}.t.ct d, a, b, c` gives what
`setp.ge{.ftz}.ct p, c, 0; selp.t d, a, b, p` gives. -/
theorem value_eq_selp (f : Form) (x y : BitVec f.sel.t.width) (v : BitVec f.sel.ct.width) :
    value f.ftz f.sel.t f.sel.ct x y v =
      Selp.value f.sel.t .pred x y (BitVec.ofBool (Setp.results f.toSetp v 0 false).1) := by
  show (if Setp.holds .ge f.ftz f.sel.ct v 0 then x else y) =
    (if BitVec.ofBool (Setp.holds .ge f.ftz f.sel.ct v 0) != 0 then x else y)
  by_cases h : Setp.holds .ge f.ftz f.sel.ct v 0 = true
  · simp only [h]; rfl
  · simp only [Bool.not_eq_true] at h; simp only [h]; rfl

/-- With `.s32`, `c >= 0` is the comparison of the signed value with zero. -/
theorem nonneg_s32 (v : BitVec 32) : nonneg false .s32 v = decide (0 ≤ v.toInt) := by
  simp only [nonneg, Setp.holds, Setp.Cmp.onInt]
  rfl

/-- **What `slct` does.** If the sources read as `x` and `y`, `c` as `v`, and the
destination can be written, the program has one behaviour: the destination is set to `x`
where `c >= 0` and to `y` where not, nothing else changes, and control goes on to the next
instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y : BitVec f.sel.t.width} {v : BitVec f.sel.ct.width}
    (ha : Interp.Reads d id f.sel.t f.sel.a s x) (hb : Interp.Reads d id f.sel.t f.sel.b s y)
    (hc : Interp.Reads d id f.sel.ct f.sel.c s v) (hw : Interp.Writes d id f.sel.t f.sel.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.sel.t f.sel.dst
        (if nonneg f.ftz f.sel.ct v then x else y) s)) :=
  CompareSelect.Select.behaves_exec (value f.ftz) f.sel ha hb hc hw

end Slct

end Instructions

end PTX
