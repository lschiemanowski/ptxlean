module

public import PTXLean.Instructions.LogicShift

/-!
# `shl` (9.7.9.8)

```
shl.type d, a, b;   .type = { .b16, .b32, .b64 }
```

"Shift bits left, zero-fill on right." "Shift a left by the amount specified by unsigned
32-bit value in b": `d = a << b`. "Shift amounts greater than the register width N are
clamped to N. The sizes of the destination and first source operand must match, but not
necessarily the type. The b operand must be a 32-bit value, regardless of the instruction
type."

| Form | | Checked |
|---|---|---|
| `shl.b16`, `shl.b32`, `shl.b64` | defined: the bits of `a` moved up by the amount, zeros shifted in; an amount of the width or more gives 0 | the device: random programs, and the probe |
| `shl.b16` with a constant amount whose value as `.u32` is `2^16` or more | **refused** (`unsupported`): the assembler takes the constant amount of a 16-bit shift as 16 bits, so `shl.b16 d, a, 65537` shifts by one and `shl.b16 d, a, 0x80000000` by none, where the section clamps both to 16 and gives 0 (`docs/deviations.md`, D16). That the device takes the low 16 bits is a rule inferred from the values tried, and not known to be exact; so the refusal follows what the assembler does with such a constant, and covers every one of them, also those whose 16 bits give the section's result (`-1`, `0xffffffff`, `65552`) | the probe, with the module assembled by `ptxas -O0` and with the optimizer on: 22 cases differ, all with a constant amount of `2^16` or more whose low 16 bits are below 16; the same amounts from a register give the section's result |
| `shl.b64` with a `.b32` register, or a component of a `.b32` vector register, as the amount | **refused** (`unsupported`): where the register was last written by a floating-point instruction, the assembler converts the amount as a float to an integer before the shift, so the bits of `3.0` shift by 3 and those of `40.0` by 40, where the section reads the bits and gives 0 (`docs/deviations.md`, D17). A decoder does not see which instruction last wrote a register, so every `.b32` register is refused as the amount of `.b64`. `.u32` and `.s32` registers are defined: the two writers seen, `ld.global.f32` and `add.f32`, cannot put their result into a register of an integer type (`ptxas`: "Arguments mismatch"). Other writers were not looked at; a comparison such as `set.eq.u32.f32` writes a `.u32` register, and is not known to be converted | found by the random programs (program 1016 of seed 932); the probe, with the amount loaded by `ld.global.f32` and computed by `add.f32` of zero (without a rounding modifier): `.b64` gives the converted amount, `.b16` and `.b32` give the section's result, and so does `.b64` with a `.b32` register loaded by `ld.global.b32` |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub` and the logic instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `shl`: where the guard is false, the second component of a `.v2` register gets the value of the first. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register, for the three types |

The form, its decoder and its program are those of a shift of the group
(`LogicShift.Shift`, which this unit added); this file gives the types and the value.

**The shift amount.** "Unsigned 32-bit value": `b` is read as `.u32`, by the ordinary rule
of 5.2.1, whatever the type of the instruction. A register of type `.u32`, `.s32` or
`.b32`, or a component of a vector register of such a type, is an amount, but not a
`.b32` one with `.b64` (D17); an `.s32` register is read as its bits, unsigned. An integer constant gives its low 32 bits
("converted to the appropriate size", 4.5.1): `-1` is the amount `0xffffffff`, and
`0x100000001` is the amount 1. A floating-point constant is not an amount: none has the
type `.u32` (`Const.toBits?`).

**The amount at the edges.** With N the width of the type (16, 32, 64), an amount `k` with
`k < N` moves the bits up by `k` and drops those above the type; an amount of N or more is
"clamped to N", and moving every bit out leaves 0 (`LogicShift.Shift.clamp`). So for
`shl.b16` the amounts 16 to `0xffffffff` give 0, though the amount is a 32-bit value and
16-bit `a` would have bits left for a 32-bit shift. What the probe ran: for each type the
amounts 0, 1, N−1, N, N+1, 2N−1, 2N, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, the edges
of 16 bits (0x7fff, 0x8000, 0xffff, 0x10000, 0x10001, 0x10000 + N − 1, 0x10000 + N,
0x1ffff) and of 32 bits (0x7fffffff, 0x80000000, 0x80000001, 0x80000000 + N, 0xffff0000,
0xffff0001, 0xffff0000 + N, 0xfffffffe, 0xffffffff), which are 32 distinct amounts for
`.b16` and 29 each for `.b32` and `.b64` (several of the list fall together, as N − 1 and
31 for `.b32`), for the values `0xf00d`, `0xffff` and 1 of `.b16`, `0xcafef00d`,
`0xffffffff` and 1 of `.b32`, and `0xdeadbeefcafef00d`, all ones, 1 and
`0x8000000000000001` of `.b64`, each from a `.u32` register and as a constant; constants `-1`, `-N`, `-2^31`, `WARP_SZ` and ones with bits above 32
(`0x100000001`, `0x100000000 + N`, `0x100000000 + N − 1`, `0x8000000000000000`,
`0xffffffff00000003`, `0xffffffffffffffff`), whose low 32 bits are the amount; and the
amounts 1, N − 1, N, `0x80000000` and `0xffffffff` in an `.s32` and a `.b32` register and in
a component of a `.v2 .u32` register; and seven amounts (3, 5, and the bits of `1.0`, `3.0`,
`40.0`, `-1.0` and a NaN) in a `.b32` register written by `ld.global.f32`, and six of them
after an `add.f32` of zero, which with `.b64` are refused (D17). With `.b16` the constants of `2^16` or more were run
too, and are refused (D16).

The probe is `scripts/probes/shl.py`, run on an RTX 5090 with the module assembled by
`ptxas -O0`. It compares the device with the section as read in Python, not with the model.
`scripts/probes/shl-vectors.py` writes what the device gives into
`Tests/Instructions/ShlVectors.lean` for the cases of the probe in which the instruction is
executed and whose form the model defines: those without a guard, and those under a guard
that holds with a register as destination. There the model's result is checked against
every row, a constant read as the model reads it (`Const.toBits?`). It leaves out the
cases under a guard that does not hold, which the probe compares with the spec only (the
destination keeps its value), and every case with a component as destination under a
guard, which is refused. `Tests/Instructions/Shl.lean` has examples chosen by hand. Random
programs are those of `lake exe instrfuzz`, which has the three types, registers,
components of the `.v4 .u32` register and constants as the value and as the amount (with
`.b16` constant amounts below `2^16` only, with `.b64` no `.b32` register), a register amount masked to below 128 so that
the edges are reached, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `shl` under a guard, plain and negated, and a program that
contains such a `shl` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**The operands** (`LogicShift.operands` for `d` and `a`). "The sizes of the destination and
first source operand must match, but not necessarily the type": a register of any
fundamental type of the size of the instruction type. What the probe ran: with `.b16`
registers of the types `.b16`, `.u16`, `.s16` and `.f16`; with `.b32` of `.b32`, `.u32`,
`.s32`, `.f32` and `.f16x2`; with `.b64` of `.b64`, `.u64`, `.s64` and `.f64`; as
destination and as first source, of one type and mixed. An integer constant as `a` gives its
low bits; a floating-point constant is `a` where its size is that of the type: `0f...` with
`.b32`, `0d...` and a decimal one with `.b64`, as their bits.

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all
target architectures": a form names its type as a feature and nothing else. Asked of
`ptxas` for PTX 9.2 and `sm_120` only.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'shl'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) as the first source or as the amount, and the name of a device function or
of the kernel as the first source, which the spec gives to `mov` (9.7.10.3). Each is a
probe of `scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of these
forms was not looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on (`shl.py -O3`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Shl

/-- `shl.t dst, a, b` -/
abbrev Form := LogicShift.Shift

/-- The types of `shl`: `.b16`, `.b32`, `.b64`. -/
def types : List DataType := LogicShift.bitTypes

/-- The operands of the form can be read and written: `d` and `a` with its type, `b` as
`.u32`. -/
def Form.typed (f : Form) : Bool := LogicShift.Shift.typed f

/-- `shl.b16` with a constant amount of `2^16` or more, as a 32-bit value. The assembler
takes the constant amount of a 16-bit shift as 16 bits: `shl.b16 d, a, 65537` shifts by
one, and `shl.b16 d, a, 0x80000000` by none, where the section clamps both to 16 and gives
0 (`docs/deviations.md`, D16). That the device takes the low 16 bits is inferred from the
values tried; so every constant amount of `2^16` or more is refused, also one whose 16 bits
give the section's result, and the refusal does not depend on that rule being exact. -/
def narrowAmount (f : Form) : Bool :=
  f.t == .b16 &&
    match f.b with
    | .imm c =>
      match c.toBits? LogicShift.amountType with
      | some n => decide (0x10000 ≤ n.toNat)
      | none   => false
    | _ => false

/-- `shl.b64` with a `.b32` register, or a component of a `.b32` vector register, as the
amount. Where such a register was last written by `ld.global.f32` or by `add.f32`, the two
writers seen, the assembler converts the amount as a float to an integer
(`F2I.U64.TRUNC`) before the shift: an amount with the bits of `3.0` shifts by 3, where the
section reads the bits `0x40400000` and gives 0 (`docs/deviations.md`, D17). Which
instruction last wrote a register is not what a decoder sees, so the form is refused for a
`.b32` register whatever wrote it; the refusal does not depend on what other writers do.
A `.u32` or `.s32` register stays an amount: neither of the two writers seen can put its
result into a register of an integer type (`ptxas` refuses both). -/
def floatAmount (f : Form) : Bool :=
  f.t == .b64 &&
    match f.b with
    | .reg r _ => r.type.base == .b32
    | _ => false

/-- Which form an instruction is (`LogicShift.Shift.parse`), and not the forms the device
does not do as the section says (`narrowAmount`, `floatAmount`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  (LogicShift.Shift.parse "shl" types i).bind fun f =>
    if narrowAmount f then
      unsupported "shl: a constant amount of 2^16 or more with .b16 (docs/deviations.md, D16)"
    else if floatAmount f then
      unsupported "shl: a .b32 register as the amount of .b64 (docs/deviations.md, D17)"
    else .ok f

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := LogicShift.Shift.features f

/-- The result for a value and a shift amount: "d = a << b", zeros shifted in on the
right, with an amount greater than the width N "clamped to N", which leaves 0. -/
def value (t : DataType) (x : BitVec t.width) (n : BitVec 32) : BitVec t.width :=
  x <<< LogicShift.Shift.clamp t n

def exec (f : Form) : Prog Eff Control := LogicShift.Shift.exec value f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `shl` does.** If the first source reads as `x`, the amount as `n` and the
destination can be written, the program has one behaviour: the destination is set to `x`
shifted left by `n` clamped to the width, nothing else changes, and control goes on to
the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    {n : BitVec 32} (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id LogicShift.amountType f.b s n)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (x <<< LogicShift.Shift.clamp f.t n) s)) :=
  LogicShift.Shift.behaves_exec value f ha hb hw

end Shl

end Instructions

end PTX
