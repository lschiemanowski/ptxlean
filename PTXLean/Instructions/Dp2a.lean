module

public import PTXLean.Instructions.DotProduct

/-!
# `dp2a` (9.7.1.25)

```
dp2a.mode.atype.btype  d, a, b, c;     .atype = .btype = { .u32, .s32 };  .mode = { .lo, .hi }
```

"Two-way 16-bit to 8-bit dot product which is accumulated in 32-bit result. Operand a and b
are 32-bit inputs. Operand a holds two 16-bits inputs in packed form and operand b holds 4
byte inputs in packed form for dot product. Depending on the .mode specified, either lower
half or upper half of operand b will be used for dot product. Operand c has type .u32 if
both .atype and .btype are .u32 else operand c has type .s32."

```
d = c;
Va = extractAndSignOrZeroExt_2(a, .atype);
Vb = extractAndSignOrZeroExt_4(b, .btype);
b_select = (.mode == .lo) ? 0 : 2;
for (i = 0; i < 2; ++i) {
    d += Va[i] * Vb[b_select + i];
}
```

| Form | | Checked |
|---|---|---|
| `dp2a.lo` and `dp2a.hi`, each with `.u32.u32`, `.u32.s32`, `.s32.u32`, `.s32.s32` | defined: `c` plus the two products of the 16-bit halves of `a` with bytes 0 and 1 (`.lo`) or 2 and 3 (`.hi`) of `b`, each extended by the type of its source, modulo `2^32` (`value`) | the device: random programs, and the probe for each of the eight forms |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for the other instructions of the group: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `dp2a`: where the guard is false, a component other than the first gets the value of the first, with each of the eight forms, in a `.v2` and a `.v4` register. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with each component |
| no mode, the mode after a type, two modes, one type, three types, a type other than `.u32` and `.s32`, `.sat`, three or five operands | invalid: not in the syntax of the section; `ptxas` agrees | `ptxas` (`scripts/probes/instructions.sh`) |

**What the text leaves open, and what the model takes.** What this section shares with `dp4a`
(9.7.1.24) is in `Instructions/DotProduct.lean`, with the sentence each choice rests on; this
file uses it as it is.

* *The type of `c`* and *of `d`*: as for `dp4a` (`DotProduct.accType`; `d = c;`). Every
  register of 32 bits of an integer or the bit-size type goes with `.u32` and with `.s32`
  (5.2.1), so neither choice decides a form: `ptxas` takes `.u32`, `.s32` and `.b32`
  registers in every place, and so does the decoder.
* *The halves of `a`*: "two 16-bits inputs in packed form": `Va[i]` is the bits
  `16i+15..16i` of `a`, `Va[0]` the lower half (`DotProduct.lanes .. 16 2`), and "sign or
  zero extend based on input type", by `.atype`.
* *The bytes of `b`*: "4 byte inputs in packed form", `Vb[i]` the bits `8i+7..8i`
  (`DotProduct.lanes .. 8 4`), extended by `.btype`. "Depending on the .mode specified,
  either lower half or upper half of operand b will be used": `b_select` is 0 for `.lo` and
  2 for `.hi` (`bSelect`), and `Va[i]` meets `Vb[b_select + i]` (`pick`). So `.lo` takes
  bytes 0 and 1 of `b`, `.hi` bytes 2 and 3; the lower half of `a` meets the lower of the
  two bytes in both.
* *The sum*: "accumulated in 32-bit result", `d` a 32-bit register to which each product is
  added (`DotProduct.accumulate`), with no `.sat`: the sum wraps, modulo `2^32`
  (`value_eq`). A product of a 16-bit and an 8-bit lane is at most `65535 * 255` in size, so
  only `c` and the sum of the two take the result out of 32 bits; the probe has `c` at the
  edges of the `.u32` and `.s32` numbers with the largest and smallest products.

**What the probe ran.** `scripts/probes/dp2a.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, checks the device against the section as read in Python, not against the
model. For each of the eight forms: every pair of twelve values as `a` and `b`, with `c`
taking eight values in turn; the cases of the wrap above; integer constants as `a`, as `b`,
as `c` and as all three (negative ones, ones beyond 32 bits, of which the low 32 bits are
read, 4.5.1, and `WARP_SZ`); registers of `.u32`, `.s32` and `.b32` in each place; a guard
that holds and one that does not; each source in each component of a `.v2 .s32` and of a
`.v4 .u32` register, written component by component and by a vector load; the destination
in each component of those, without a guard and with each guard; the destination the same
register as `c`, as `a` and as `b`; one register as `a` and `b`, and as all four operands;
and the two examples of the section. The device gives the section's result for each case
but those of D1 above, at `-O0` and with the optimizer on (`-O3`).
`scripts/probes/dp2a-vectors.py` runs the probe's cases at `-O0` and writes
`Tests/Instructions/Dp2aVectors.lean`: for each case in which the instruction is executed
and whose form the model defines (not under a guard that does not hold, not D1), the three
sources and the device's result, which the model's result is checked against.
`Tests/Instructions/Dp2a.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz` (`Harness/InstrFuzz.lean`, `genDp2a`): the eight forms, registers of
the 32-bit integer and bit-size types, components of the `.v4 .b32` register, integer
constants as each source, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `dp2a` under a guard, plain and negated, and a program that
contains such a `dp2a` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not hold
was compared.

**The operands** (`DotProduct.operands`, as for `dp4a`). A source is a register of `.u32`,
`.s32` or `.b32` (5.2.1), a component of a vector register of such a type, or an integer
constant, whose low 32 bits are read (4.5.1); the destination is such a register. `ptxas`
refuses a register of another size, a floating-point or predicate register, a
floating-point constant, the bit bucket ("Result discard mode is not allowed for instruction
'dp2a.lo'", where this follows `ptxas`, which is narrower than the text), a special
register, a whole vector register, and the name of a variable.

**Versions and targets.** "Introduced in PTX ISA version 5.0", "Requires sm_61 or higher": a
form names `feature`, which `Instructions/Features.lean` gives from PTX 5.0 on `sm_61` and
higher. The `ptxas` at hand takes no target below `sm_75`: the probe asks it for the eight
forms under PTX 7.0 to 9.2 on targets from `sm_75` to `sm_121a`, and it takes each.

**The modifiers.** `.mode` and then `.atype` and `.btype`, once each. `ptxas` refuses a
`dp2a` without a mode ("'.hi/.lo' modifier required for instruction 'dp2a'"), with the mode
after a type (the same message), with two modes, with one type or three, with `.b32`,
`.u16` or `.u8`, with `.sat`, and with a mode other than `.lo` and `.hi`.

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) as a source, which the spec gives to `mov` (9.7.10.3) and to the memory
instructions; the name of a device function or of the kernel as a source (6.4.4); and a
register of type `.f16x2` as a source, which 5.2.1 does not make compatible with an integer
type (`DataType.compatible`). Each is a probe of `scripts/probes/instructions.sh` marked
`STRICTER`. What `ptxas` makes of these forms was not looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Dp2a

open DotProduct (types accType lanes accumulate operands)

/-- `.mode = { .lo, .hi }`: which half of `b` is used. -/
inductive Mode where
  | lo
  | hi
deriving DecidableEq, Repr

/-- The mode a modifier names. -/
def Mode.ofName? : String → Option Mode
  | "lo" => some .lo
  | "hi" => some .hi
  | _    => none

/-- `b_select = (.mode == .lo) ? 0 : 2;` -/
def bSelect : Mode → Nat
  | .lo => 0
  | .hi => 2

/-- `Vb[b_select + i]` for `i = 0, 1`: the two bytes of `b` the mode picks, of the four
lanes `vb`. -/
def pick (m : Mode) (vb : List Int) : List Int :=
  (vb.drop (bSelect m)).take 2

/-- `dp2a.mode.atype.btype dst, a, b, c` -/
structure Form where
  mode : Mode
  ta   : DataType
  tb   : DataType
  dst  : LAtom
  a    : LAtom
  b    : LAtom
  c    : LAtom
deriving DecidableEq, Repr

/-- The type of `c` and of `d`. -/
abbrev Form.tc (f : Form) : DataType := accType f.ta f.tb

/-- The result: `c` plus the products of the two 16-bit halves of `a` (of type `ta`) and the
two bytes of `b` (of type `tb`) the mode picks, each extended by its type, added one by one to
`c` modulo `2^width`. -/
def value (m : Mode) (ta tb : DataType) {n : Nat} (x : BitVec ta.width)
    (y : BitVec tb.width) (z : BitVec n) : BitVec n :=
  accumulate z (lanes ta 16 2 x) (pick m (lanes tb 8 4 y))

/-- The operands of the form can be read and written with their types. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.tc f.dst && Sem.canRead f.ta f.a && Sem.canRead f.tb f.b &&
    Sem.canRead f.tc f.c

/-- Which form an instruction is: `.mode`, `.atype` and then `.btype`, and four operands. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b, c] =>
    match i.mods with
    | [mn, an, bn] =>
      match Mode.ofName? mn, DataType.ofName? an, DataType.ofName? bn with
      | some m, some ta, some tb =>
        if !(types.contains ta && types.contains tb) then
          invalid "dp2a: .atype and .btype are each .u32 or .s32"
        else
          (operands "dp2a" ta tb i.guarded dst a b c).bind fun _ =>
            .ok ⟨m, ta, tb, dst, a, b, c⟩
      | none, _, _ => invalid "dp2a: the first modifier is the mode, .lo or .hi"
      | _, _, _ => invalid "dp2a: two types, .atype and then .btype, follow the mode"
    | _ => invalid "dp2a: three modifiers, .mode, .atype and .btype, are expected"
  | _ => invalid "dp2a: four operands, a register and three values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- `dp2a`: "Introduced in PTX ISA version 5.0", "Requires sm_61 or higher"
(`Instructions/Features.lean`). -/
def feature : Feature := ⟨"dp2a"⟩

/-- What the form needs to be available: the instruction. -/
def features (_ : Form) : List Feature := [feature]

/-- The program: `a`, `b` and `c` are read, and the destination is written with the sum. -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.ta f.a
  let y ← Sem.read f.tb f.b
  let z ← Sem.read f.tc f.c
  Sem.write f.tc f.dst (value f.mode f.ta f.tb x y z)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `dp2a` does.** If the sources read as `x`, `y` and `z` and the destination can be
written, the program has one behaviour: the destination is set to `value`, nothing else
changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec f.tc.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id f.tc f.c s z) (hw : Interp.Writes d id f.tc f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.tc f.dst (value f.mode f.ta f.tb x y z) s)) := by
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (Sem.read f.tc f.c).bind fun z =>
    (Sem.write f.tc f.dst (value f.mode f.ta f.tb x y z)).bind fun _ =>
      Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **The sum wraps once**: the result is `c` plus the whole dot product of the halves of `a`
and the bytes of `b` the mode picks, modulo `2^width`. -/
theorem value_eq (m : Mode) (ta tb : DataType) {n : Nat} (x : BitVec ta.width)
    (y : BitVec tb.width) (z : BitVec n) :
    value m ta tb x y z =
      z + BitVec.ofInt n (DotProduct.dot (lanes ta 16 2 x) (pick m (lanes tb 8 4 y))) :=
  DotProduct.accumulate_eq _ _ _

end Dp2a

end Instructions

end PTX
