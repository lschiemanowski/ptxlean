module

public import PTXLean.Instructions.IntArith

/-!
# `mad`, integer (9.7.1.4)

```
mad.mode.type  d, a, b, c;      .mode = { .hi, .lo, .wide }
mad.hi.sat.s32 d, a, b, c;      .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
```

"Multiplies two values, optionally extracts the high or low half of the intermediate
result, and adds a third value. Writes the result into a destination register":

```
t = a * b;
n = bitwidth of type;
d = t + c;           // for .wide
d = t<2n-1..n> + c;  // for .hi variant
d = t<n-1..0> + c;   // for .lo variant
```

"The type of the operation represents the types of the a and b operands. If .hi or .lo is
specified, then d and c are the same size as a and b, and either the upper or lower half of
the result is written to the destination register. If .wide is specified, then d and c are
twice as wide as a and b to receive the result of the multiplication. The .wide suffix is
supported only for 16-bit and 32-bit integer types." And `.sat` "limits result to
MININT..MAXINT (no overflow) for the size of the operation. Applies only to .s32 type in
.hi mode."

| Form | | Checked |
|---|---|---|
| `mad.hi` and `mad.lo` with `.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64` | defined: the product of `a` and `b`, signed numbers for a signed type and unsigned ones for an unsigned type, exact; of it the bits `2n-1..n` (`.hi`) or `n-1..0` (`.lo`), plus `c`, cut to `n` bits | the device: random programs, and the probe for each of the twelve forms |
| `mad.wide` with `.u16`, `.u32`, `.s16`, `.s32` | defined: the whole product plus `c`, cut to `2n` bits; `c` and the destination are twice as wide as `a` and `b`: `.u32`, `.s32` or `.b32` for 16-bit sources, `.u64`, `.s64` or `.b64` for 32-bit ones | the device: random programs, and the probe for each of the four forms |
| `mad.hi.sat.s32` | defined: the high half of the product and `c`, each read as a signed 32-bit number, added exactly, and the sum limited to `-2^31 .. 2^31 - 1` | the device: random programs, and the probe with every pair of sixteen edges as `a` and `b` and every one of sixteen edges as `c`, which has sums above and below the range, at its bounds and one past them |
| `mad.wide.u64`, `mad.wide.s64` | invalid: "the .wide suffix is supported only for 16-bit and 32-bit integer types"; `ptxas` agrees ("Unexpected instruction types specified for 'mad.wide'") | `ptxas` (`scripts/probes/instructions.sh`) |
| `.sat` with another mode or another type | invalid: "applies only to .s32 type in .hi mode"; `ptxas` agrees ("Illegal modifier '.sat' for instruction 'mad.lo'", "Modifier '.sat' does not apply to '.u32' type") | `ptxas` |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, integer `mul` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `mad`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the seventeen forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |
| `mad.hi.sat.s32` with a component of a vector register as destination, with a guard or without | **refused** (`unsupported`): the device does not limit the sum there (`docs/deviations.md`, D2, as for `add.sat` and `sub.sat`). Seen for the first and the second component of a `.v2 .s32` register, with sums above the range and below it: the high half and `c` are added and cut to 32 bits | the probe records what the device does |

The form, its decoder and its program are this file's. The modes, the types, the type of
the destination, the product and the part of it a mode keeps (`Mode.value`), and the rule
for the operands (`operandsAdding`, which adds `c` to the rule of `mul`) are in
`Instructions/IntArith.lean`, the file of the group.

**The sum.** `c` is added to the part of the product the mode keeps (`Mode.value`, as for
`mul`), in the size of the destination, and a carry out of that size is lost: `.lo` adds
`c` to the low half, and `mad.lo.u32` of `0xffffffff`, 1 and 1 is 0; `.hi` adds `c` to the
high half, with no carry from the low half, which the semantics drops: `mad.hi.u32` of
`0xffffffff`, `0xffffffff` and 3 is 1 (the high half `0xfffffffe` plus 3); `.wide` adds `c` to
the whole product: `mad.wide.u16` of `0xffff`, `0xffff` and `0xffffffff` is `0xfffe0000`.
Signed and unsigned numbers have the same bits of a sum, so only the product depends on
the signedness of the type: the type is that of `a` and `b`, and `c` is added as bits.

**`.sat`** limits "the result", which the semantics block gives as `t<2n-1..n> + c` for
`.hi`: the high half of the exact product (`t<63..32>`, a signed number, as the type is
`.s32`) and `c`, read as a signed number, are added without a limit, and what is above
`2^31 - 1` becomes `2^31 - 1` and what is below `-2^31` becomes `-2^31`. The product is not
limited: it always fits 64 bits. So `mad.hi.sat.s32` of `0x80000000`, `0x80000000` and
`0x7fffffff` is `0x7fffffff` (`2^30 + 2^31 - 1`, above the range), and of `0x80000000`,
`0x7fffffff` and `0x80000000` it is `0x80000000` (`-2^30 - 2^31`, below it); of `0x10000`,
`0x10000` and `0x7ffffffe` it is `0x7fffffff` exactly, and with `0x7fffffff` as `c` the sum
`2^31` is limited to the same.

**What the probe ran.** `scripts/probes/mad.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the
model. For each of the seventeen forms: every pair of the sixteen edge values of the type
(0, 1, 2, 3, `2^(n/2) - 1`, `2^(n/2)`, `2^(n/2) + 1`, `2^(n-1) - 1`, `2^(n-1)`, `2^(n-1) + 1`,
`2^n - 1`, `2^n - 2`, `0xaaaa...`, `0x5555...` and the low `n` bits of `0xdeadbeefcafef00d`
and `0x0123456789abcdef`) as `a` and `b` from registers, with `c` going round the edges of
its own size, and for `mad.hi.sat.s32` with every edge as `c`; every edge as `c` for seven
pairs; a carry of the addition out of the size of the destination, for each mode; integer
constants as each source and as all three, within the type and not (a constant as `c` is
read with the type of the destination, twice as wide for `.wide`), and `WARP_SZ`; registers
of the three integer and bit-size types of the size as each source and as the destination;
a source in a register of the bit-size type that a floating-point instruction wrote
(`ld.global.f32` and `add.f32` for 32 bits, `ld.global.f64` and `add.f64` for 64,
`add.rn.f16` for 16), as `a`, as `b` and as `c`, whose bits the device uses as the section
says, also for `mad.wide.u32` and `mad.wide.s32`, which have 32-bit sources beside a 64-bit
`c` (for `shl.b64` the device converts such a source, D17); a guard that holds and one that
does not; a component of a `.v2` register as destination, first and second, with a guard
and without, and for `mad.hi.sat.s32` at the edges of the range; components as the
sources; the destination as `c` with every mode and as `a` and as `b` with `.hi` and `.lo`;
one register as both `a` and `b`; and the examples of the section. That is 12,693 cases,
and the device gives what the section says for every one but the seventeen of D1 and the
eight of D2. With the optimizer on (`mad.py -O3`) it gives the same.
`scripts/probes/mad-vectors.py` writes what the device gives into
`Tests/Instructions/MadIntVectors.lean` for the cases in which the instruction is executed
and whose form the model defines: those without a guard, and those under a guard that
holds with a register as destination, less the component destinations of `.sat`. There the
model's result is checked against every row, a constant read as the model reads it
(`Const.toBits?`). `Tests/Instructions/MadInt.lean` has examples chosen by hand. Random
programs are those of `lake exe instrfuzz`, which has the seventeen forms, registers of
the integer and bit-size types of the sizes, components of the `.v4 .u32` register,
integer constants as each source, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `mad` under a guard, plain and negated, and a program that
contains such a `mad` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type it is a source of, its low bits ("converted to the
appropriate size", 4.5.1): `a` and `b` with the type of the instruction, `c` with the type
of the destination. `mad.wide.u32 d, a, b, 0x100000001` adds `2^32 + 1`, and
`mad.wide.u16 d, a, b, 0x100000001` adds 1; `ptxas` takes them and the device gives these
sums. A floating-point constant is not a source: none has a value of an integer type
(`Const.toBits?`), and `ptxas` refuses one.

**The operands** (`IntArith.operandsAdding`). `a` and `b` are registers of the type of the
instruction, of the other integer type of its size or of the bit-size type of its size
(5.2.1), components of a vector register of such a type, or integer constants. `c` is such
an operand of the type of the destination, and the destination such a register: of the
type of the instruction for `.hi` and `.lo` and of the type twice as wide for `.wide`.
`ptxas` refuses a floating-point register of the size, a register of another size, and a
`c` of the width of `a` and `b` with `.wide` ("Arguments mismatch for instruction
'mad.wide'").

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all
target architectures": a form names its type as a feature and nothing else, and there is
no row for it in the feature table. Asked of `ptxas` for PTX 9.2 and `sm_120` only.

**The modifiers.** A mode and then a type, or `.hi`, `.sat` and `.s32` in this order, once
each: `mad.u32` without a mode is not PTX, and neither is the type before the mode
(`mad.u32.lo`), `.sat` before the mode (`mad.sat.hi.s32`) or two modes; `ptxas` refuses
these ("Unexpected instruction types specified for 'mad'"). A rounding mode and `.ftz` are
no modifiers of integer `mad`, and `.b32`, `.u8`, `.s8` and the packed types are no types
of it; `ptxas` refuses each of these too.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction
'mad.lo'"). A special register is not a source, which the spec says itself: special
registers are "accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `.sat` after the type
(`mad.hi.s32.sat`) and `.sat` twice (`mad.hi.sat.sat.s32`), which the syntax of the section
does not have; the address of a variable with an offset (`g+4`) and the name of a device
function or of the kernel as a source, which the spec gives to `mov` (9.7.10.3); and a
register of type `.f16x2` as a 32-bit source, as `c` of `mad.wide.u16` or as a destination,
which 5.2.1 does not make compatible with an integer type (`DataType.compatible`). Each is a
probe of `scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of these
forms was not looked at.

**The other instructions with this opcode.** A `mad` with `.cc` is `mad.cc` (9.7.2.5,
extended-precision arithmetic), which no file defines yet: this file does not claim it
(`claims`), and it is "not defined yet", also in the spellings `ptxas` refuses
(`mad.hi.sat.cc.s32`, `mad.cc.lo.u32`, `mad.lo.cc.u16`), which are for the unit of `mad.cc` to
call invalid. A `mad` with neither a mode nor an integer type that names a floating-point
type, such as `mad.rn.f32`, is floating-point `mad` (9.7.3.7), which no file defines yet
either. Every other `mad` is this file's, and is integer `mad` or not PTX: `mad.hi.f32` and
`mad.lo.u32.f32` are not PTX, and `ptxas` refuses them.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MadInt

open IntArith

/-- `mad.mode.t dst, a, b, c`, or with `sat` `mad.hi.sat.s32 dst, a, b, c` -/
structure Form where
  mode : Mode
  sat  : Bool
  t    : DataType
  dst  : LAtom
  a    : LAtom
  b    : LAtom
  c    : LAtom
deriving DecidableEq, Repr

/-- The type of the destination and of `c`: the type of the instruction, or for `.wide` the
type twice as wide. -/
def Form.dstType (f : Form) : DataType := f.mode.dstType f.t

/-- A modifier that says the `mad` is integer `mad` or nothing: a mode, or the name of an
integer type. -/
def integerMod (m : String) : Bool :=
  (Mode.ofName? m).isSome ||
    match DataType.ofName? m with
    | some t => t.elem.isInt
    | none   => false

/-- The instruction is this file's: a `mad` without `.cc`, which is `mad.cc` (9.7.2.5), that
has a mode or an integer type, or names no floating-point type. What is left of the opcode,
a `mad` with floating-point types and neither a mode nor an integer type, is the shape of
floating-point `mad` (9.7.3.7). -/
def claims (i : LInstr) : Bool :=
  i.opcode == "mad" && !i.mods.contains "cc" &&
    (i.mods.any integerMod || !i.mods.any floatName)

/-- The operands of the form can be read and written: `a` and `b` with its type, `c` and the
destination with the type of the destination. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.dstType f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b &&
    Sem.canRead f.dstType f.c

/-- The modifiers, as the mode, whether `.sat` is there, and the type: a mode and a type, or
a mode, `.sat` and a type. -/
def modifiers : List String → Option (String × Bool × String)
  | [m, name]        => some (m, false, name)
  | [m, "sat", name] => some (m, true, name)
  | _                => none

/-- Which form an instruction is: a mode and then a type, `.wide` with a type of 16 or 32
bits, `.sat` only between `.hi` and `.s32`, and four operands. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b, c] =>
    match modifiers i.mods with
    | some (m, sat, name) =>
      match Mode.ofName? m, DataType.ofName? name with
      | some mode, some t =>
        if !types.contains t then invalid "mad: a type the instruction does not have"
        else if mode == .wide && !wideTypes.contains t then
          invalid "mad: .wide is supported only for 16-bit and 32-bit integer types"
        else if sat && !(mode == .hi && t == DataType.s32) then
          invalid "mad: .sat applies only to .s32 in .hi mode"
        else
          (operandsAdding "mad" (mode.dstType t) t i.guarded dst [a, b] c).bind fun _ =>
            if sat && !Sem.guardSafe dst then
              unsupported "mad.hi.sat.s32: a component of a vector register as destination"
            else .ok ⟨mode, sat, t, dst, a, b, c⟩
      | _, _ => invalid "mad: a mode and then a type are expected"
    | none => invalid "mad: a mode and a type, or .hi, .sat and .s32, are expected"
  | _ => invalid "mad: four operands, a register and three values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The sum of two signed numbers of `w` bits, exact and then limited to MININT..MAXINT of
`w` bits (`.sat`). -/
def satSum {w : Nat} (x y : BitVec w) : BitVec w :=
  BitVec.ofInt w (max (-(2 ^ (w - 1))) (min (2 ^ (w - 1) - 1) (x.toInt + y.toInt)))

/-- The result for three operands: the part of the product of `x` and `y` the mode keeps,
plus `z`, in the size of the destination; with `.sat` the two added as signed numbers and
the sum limited. -/
def value (f : Form) (x y : BitVec f.t.width) (z : BitVec f.dstType.width) :
    BitVec f.dstType.width :=
  let p : BitVec f.dstType.width := f.mode.value f.t x y
  if f.sat then satSum p z else p + z

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  let z ← Sem.read f.dstType f.c
  Sem.write f.dstType f.dst (value f x y z)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `mad` does.** If the sources read as `x`, `y` and `z` and the destination can be
written with the type of the destination, the program has one behaviour: the destination is
set to the part of the product `x * y` the mode keeps plus `z` (limited, with `.sat`),
nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y : BitVec f.t.width}
    {z : BitVec f.dstType.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.dstType f.c s z) (hw : Interp.Writes d id f.dstType f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dstType f.dst (value f x y z) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.read f.dstType f.c).bind fun z =>
    (Sem.write f.dstType f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end MadInt

end Instructions

end PTX
