module

public import PTXLean.Instructions.IntArith
public import PTXLean.Instructions.MulHalf

/-!
# `mul`, integer (9.7.1.3)

```
mul.mode.type  d, a, b;     .mode = { .hi, .lo, .wide }
                            .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
```

"Compute the product of two values":

```
t = a * b;
n = bitwidth of type;
d = t;            // for .wide
d = t<2n-1..n>;   // for .hi variant
d = t<n-1..0>;    // for .lo variant
```

"The type of the operation represents the types of the a and b operands. If .hi or .lo is
specified, then d is the same size as a and b, and either the upper or lower half of the
result is written to the destination register. If .wide is specified, then d is twice as
wide as a and b to receive the full result of the multiplication. The .wide suffix is
supported only for 16- and 32-bit integer types."

| Form | | Checked |
|---|---|---|
| `mul.hi` and `mul.lo` with `.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64` | defined: the product of `a` and `b`, signed numbers for a signed type and unsigned ones for an unsigned type, exact; `.hi` writes its bits `2n-1..n` and `.lo` its bits `n-1..0` to a destination of the type's size | the device: random programs, and the probe for each of the twelve forms |
| `mul.wide` with `.u16`, `.u32`, `.s16`, `.s32` | defined: the whole product, to a destination twice as wide: `.u32`, `.s32` or `.b32` for 16-bit sources, `.u64`, `.s64` or `.b64` for 32-bit ones | the device: random programs, and the probe for each of the four forms |
| `mul.wide.u64`, `mul.wide.s64` | invalid: "the .wide suffix is supported only for 16- and 32-bit integer types"; `ptxas` agrees ("Unexpected instruction types specified for 'mul.wide'") | `ptxas` (`scripts/probes/instructions.sh`) |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `mul`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the sixteen forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

The form, its decoder and its program are this file's. The modes, the types, the type of
the destination, the product and the part of it a mode keeps (`Mode.value`), and the rule
for the operands are in `Instructions/IntArith.lean`, which this unit wrote for the group.

**The product.** "The type of the operation represents the types of the a and b operands":
the type says whether `a` and `b` are signed, and not the declared type of their
registers. So `mul.hi.s32` of `0xffffffff` and `0xffffffff` is the high half of `(-1) *
(-1) = 1`, which is 0, and `mul.hi.u32` of the same bits is `0xfffffffe`. `.lo` gives the
same bits for a signed and an unsigned type. The product is exact and fits `2n` bits, so
nothing is cut but by the mode: the smallest signed number times itself, `2^(2n-2)`, has
the high half `2^(n-2)` (`mul.hi.s16` of `0x8000` and `0x8000` is `0x4000`), and
`mul.wide.s32` of it is `0x4000000000000000`.

**What the probe ran.** `scripts/probes/mul.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the
model. For each of the sixteen forms: every pair of the values 0, 1, 2, 3, `2^(n/2) - 1`,
`2^(n/2)`, `2^(n/2) + 1`, `2^(n-1) - 1`, `2^(n-1)`, `2^(n-1) + 1`, `2^n - 1`, `2^n - 2`,
`0xaaaa...`, `0x5555...`, and the low `n` bits of `0xdeadbeefcafef00d` and
`0x0123456789abcdef`, from registers (256 pairs of each form); integer constants as either source and as both, within
the type and not: negative ones for an unsigned type, `2^n` and more, `2^63` and
`2^64 - 1` with the 16- and 32-bit types, and `WARP_SZ`; registers of the three integer
and bit-size types of the size as the sources and as the destination; a source in a
register of the bit-size type that a floating-point instruction wrote (`ld.global.f32`
and `add.f32` with the 32-bit forms, `ld.global.f64` and `add.f64` with the 64-bit ones,
`add.rn.f16` with the 16-bit ones), whose bits the device multiplies as the section says
(for `shl.b64` it does not, D17); a guard that holds and one that does not; a component of
a `.v2` register as destination, first and second, with a guard and without, and as the
sources; the destination as a source with `.hi` and `.lo`; one register as both sources.
That is 5,478 cases, and the device gives what the section says for every one but the
sixteen of D1. With the optimizer on (`mul.py -O3`) it gives the same.
`scripts/probes/mul-vectors.py` writes what the device gives into
`Tests/Instructions/MulIntVectors.lean` for the cases in which the instruction is executed
and whose form the model defines: those without a guard, and those under a guard that
holds with a register as destination. There the model's result is checked against every
row, a constant read as the model reads it (`Const.toBits?`). `Tests/Instructions/MulInt.lean`
has examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has
the sixteen forms, registers of the integer and bit-size types of the sizes, components
of the `.v4 .u32` register, integer constants as either source, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `mul` under a guard, plain and negated, and a program that
contains such a `mul` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction, its low `n` bits ("converted to
the appropriate size", 4.5.1): `mul.lo.u16 d, a, 65539` multiplies by 3,
`mul.wide.u32 d, a, -1` by `0xffffffff`, and `mul.wide.s16 d, a, 65535` by `-1`;
`ptxas` takes them and the device gives these products. A floating-point constant is not a
source: none has a value of an integer type (`Const.toBits?`), and `ptxas` refuses one.

**The operands** (`IntArith.operands`). A source is a register of the type of the
instruction, of the other integer type of its size or of the bit-size type of its size
(5.2.1), a component of a vector register of such a type, or an integer constant. The
destination is such a register of the type of the instruction for `.hi` and `.lo` and of
the type twice as wide for `.wide`. `ptxas` refuses a floating-point register of the size
(`.f16`, `.f32`, `.f64`), a register of another size, a 64-bit destination for
`mul.wide.u16` and a 32-bit one for `mul.wide.u32`.

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all
target architectures": a form names its type as a feature and nothing else, and there is
no row for it in the feature table. Asked of `ptxas` for PTX 9.2 and `sm_120` only.

**The modifiers.** A mode and then a type, once each: `mul.u32` without a mode is not
PTX, and neither is the type before the mode (`mul.u32.lo`) or two modes; `ptxas` refuses
all three ("Unexpected instruction types specified for 'mul'", "Comparison qualifier is
not allowed for instruction 'mul.lo'"). `.sat`, `.cc`, a rounding mode and `.ftz` are no
modifiers of integer `mul`, and the types `.b16`, `.b32`, `.b64`, `.u8`, `.s8`, `.pred`,
`.u16x2`, `.s16x2` and `.u8x4` are no types of it; `ptxas` refuses each of these too.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction
'mul.lo'", and the same for `mul.wide`). A special register is not a source, which the
spec says itself: special registers are "accessed through mov or cvt instructions"
(chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) and the name of a device function or of the kernel as a source, which the
spec gives to `mov` (9.7.10.3); and a register of type `.f16x2` as a source of a 32-bit
type or as the destination of `mul.wide.u16`, which 5.2.1 does not make compatible with an
integer type (`DataType.compatible`). Each is a probe of `scripts/probes/instructions.sh`
marked `STRICTER`. What `ptxas` makes of these forms was not looked at.

**The other instructions with this opcode.** A `mul` that names one floating-point type,
`.f32`, `.f64` or `.f32x2`, is floating-point `mul` (9.7.3.5, `Instructions/Mul.lean`), and
one that names `.f16`, `.f16x2`, `.bf16` or `.bf16x2` is half-precision `mul` (9.7.4.3,
`Instructions/MulHalf.lean`), whatever its other modifiers are: this file does not claim
them (`claims`), and those files say that `mul.hi.f32` and `mul.lo.f16x2` are not PTX. A
`mul` with no mode and no integer type that names a floating-point type, such as
`mul.bf16x2.bf16x2.f16x2`, is left to mixed-precision `mul` (9.7.5.4, PTX 9.4), which no file
defines yet.
Every other `mul` is this file's, and is integer `mul` or not PTX.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MulInt

open IntArith

/-- `mul.mode.t dst, a, b` -/
structure Form where
  mode : Mode
  t    : DataType
  dst  : LAtom
  a    : LAtom
  b    : LAtom
deriving DecidableEq, Repr

/-- The type of the destination: the type of the instruction, or for `.wide` the type
twice as wide. -/
def Form.dstType (f : Form) : DataType := f.mode.dstType f.t

/-- A modifier that says the `mul` is integer `mul` or nothing: a mode, or the name of an
integer type. -/
def integerMod (m : String) : Bool :=
  (Mode.ofName? m).isSome ||
    match DataType.ofName? m with
    | some t => t.elem.isInt
    | none   => false

/-- The instruction is this file's: a `mul` that floating-point and half-precision `mul`
do not claim (`Mul.claims`, `MulHalf.claims`), and that has a mode or an integer type, or
names no floating-point type. What is left, a `mul` with floating-point types and neither a
mode nor an integer type, is the shape of mixed-precision `mul` (9.7.5.4). -/
def claims (i : LInstr) : Bool :=
  i.opcode == "mul" && !Mul.claims i && !MulHalf.claims i &&
    (i.mods.any integerMod || !i.mods.any floatName)

/-- The operands of the form can be read and written: the sources with its type, the
destination with the type of the destination. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.dstType f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is: a mode and then a type, `.wide` with a type of 16 or 32
bits, and three operands. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b] =>
    match i.mods with
    | [m, name] =>
      match Mode.ofName? m, DataType.ofName? name with
      | some mode, some t =>
        if !types.contains t then invalid "mul: a type the instruction does not have"
        else if mode == .wide && !wideTypes.contains t then
          invalid "mul: .wide is supported only for 16- and 32-bit integer types"
        else
          (operands "mul" (mode.dstType t) t i.guarded dst [a, b]).bind fun _ =>
            .ok ⟨mode, t, dst, a, b⟩
      | _, _ => invalid "mul: a mode and then a type are expected"
    | _ => invalid "mul: two modifiers, a mode and then a type, are expected"
  | _ => invalid "mul: three operands, a register and two values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The result for two operands: the part of their product the mode keeps. -/
def value (f : Form) (x y : BitVec f.t.width) : BitVec f.dstType.width :=
  f.mode.value f.t x y

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  Sem.write f.dstType f.dst (value f x y)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `mul` does.** If the sources read as `x` and `y` and the destination can be
written with the type of the destination, the program has one behaviour: the destination is
set to the part of the product `x * y` the mode keeps, nothing else changes, and control
goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.dstType f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dstType f.dst (value f x y) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.write f.dstType f.dst (value f x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end MulInt

end Instructions

end PTX
