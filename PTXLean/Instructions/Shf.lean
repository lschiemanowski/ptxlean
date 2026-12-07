module

public import PTXLean.Instructions.LogicShift

/-!
# `shf` (9.7.9.7)

```
shf.l.mode.b32  d, a, b, c;  // left shift
shf.r.mode.b32  d, a, b, c;  // right shift

.mode = { .clamp, .wrap };
```

The funnel shift. "Shift the 64-bit value formed by concatenating operands a and b left or
right by the amount specified by the unsigned 32-bit value in c. Operand b holds bits
63:32 and operand a holds bits 31:0 of the 64-bit source value. The source is shifted left
or right by the clamped or wrapped value in c. For shf.l, the most-significant 32-bits of
the result are written into d; for shf.r, the least-significant 32-bits of the result are
written into d." The semantics of the section:

```
u32  n = (.mode == .clamp) ? min(c, 32) : c & 0x1f;
switch (shf.dir) {  // shift concatenation of [b, a]
    case shf.l:     // extract 32 msbs
           u32  d = (b << n)      | (a >> (32-n));
    case shf.r:     // extract 32 lsbs
           u32  d = (b << (32-n)) | (a >> n);
}
```

| Form | | Checked |
|---|---|---|
| `shf.l.clamp.b32`, `shf.l.wrap.b32`, `shf.r.clamp.b32`, `shf.r.wrap.b32` | defined: `value`, the code of the section | the device: random programs, and the probe, with the edges of the shift amount |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `and` and `not`: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `shf`: where the guard is false, the second component of a `.v2` register gets the value of the first. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register, in both directions and both modes |

**A shift by 32.** The code of the section shifts a 32-bit value by 32 at both ends of the
amount, which C leaves undefined: at `n` = 0, `a >> (32-n)` of `shf.l` and `b << (32-n)` of
`shf.r`; at `n` = 32, `b << n` of `shf.l` and `a >> n` of `shf.r`. Here, as in Lean's
`BitVec`, such a shift gives 0, which is what the description says: the result is a half
of the 64-bit value `b:a` shifted, so `shf.l` by 0 gives `b` and by 32 gives `a`, `shf.r`
by 0 gives `a` and by 32 gives `b`. An example in `Tests/Instructions/Shf.lean` (with
`agrees`, which compares `value` with `concat`, the description) checks that the two
readings agree on every amount from 0 to 70 and at the top of the range, for five pairs of
sources; the probe compares the device with both.

**The edges of the shift amount**, all run on the device, in both directions and both
modes, from a register and as a constant: 0, 1, 15, 16, 31, 32, 33, 48, 63, 64, 65, 256,
287, 0x7FFFFFFF, 0x80000000, 0x80000020, 0xFFFFFFE0 and 0xFFFFFFFF. With `.clamp` every
amount from 32 up shifts by 32; with `.wrap` the amount is taken modulo 32, so 32 shifts
by 0 and 33 by 1.

The probe is `scripts/probes/shf.py`, run on an RTX 5090 with the module assembled by
`ptxas -O0`. It compares the device with the section as read in Python, not with the
model. `scripts/probes/shf-vectors.py` writes what the device gives into
`Tests/Instructions/ShfVectors.lean` for the cases of the probe in which the instruction
is executed and whose form the model defines: those without a guard, and those under a
guard that holds with a register as destination. There the model's result is checked
against every row, a constant read as the model reads it (`Const.toBits?`). It leaves out
the cases under a guard that does not hold, although the model defines them where the
destination is a register (nothing is written): for those the probe compares the device
with the spec only, the destination keeps its value. And it leaves out every case with a
component as destination under a guard, which is refused. `Tests/Instructions/Shf.lean`
has examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has
the four forms, registers, components of the `.v4 .u32` register and constants as
sources, components as destination, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `shf` under a guard, plain and negated, on a predicate
whose value the program computes, and a program that contains such a `shf` ends in the
same state in the model and on the device. A program does not record whether a guard
held, so this does not show that a guard that does not hold was compared. The kernel
stepped in `Tests/Instructions/Shf.lean` has one `shf` under a guard that does not hold;
it was not run on the device.

**The operands.** `d`, `a` and `b` are the operands of the group with the type `.b32`
(`LogicShift.operands`). The destination `d` is a register of any fundamental type of 32
bits (`.b32`, `.u32`, `.s32`, `.f32`, `.f16x2`) or a component of a vector register of
such a type; not a constant and not the bit bucket. `a` and `b` are such a register or
component, or a constant with a value of 32 bits: an integer, cut to 32 bits (4.5.1), or
`0f...`. `c` is "the unsigned 32-bit value": it is read with the type
`.u32`, which takes a register of `.b32`, `.u32` or `.s32` and an integer constant, cut to
32 bits. What the probe ran: `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2` registers as `d`,
`a` and `b`, alone and mixed; `.b32`, `.u32` and `.s32` as `c`; components of a vector
register as each source and as destination; integer constants as each source (also
negative and wider than 32 bits, and `WARP_SZ` as `c`), and `0f...` as `a` and `b`.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination (`ptxas` rejects `shf.l.clamp.b32 _, ...`). A special
register is not a source ("Special register argument not allowed for instruction
'shf.l'"), which the spec says itself: special registers are "accessed through mov or cvt
instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the modifiers come in the order of
the syntax, the direction, the mode and the type, where `ptxas` also takes the mode after
the type (`shf.l.b32.clamp`; it rejects the type or the mode before the direction). And
the address of a variable with an offset (`g+4`) as any of the three sources, and the name
of a device function or of the kernel as `a` or `b`, which the spec gives to `mov` ("the mov instruction can be used to
move the address of a variable into a pointer", 6.4.1; 9.7.10.3). Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of these forms was
not looked at. (`ptxas` rejects the name of a function as `c`, and a variable without an
offset as any source.)

**Versions and targets.** "Introduced in PTX ISA version 3.1", "requires `sm_32` or
higher": every form names the feature `shf` (`feature`), which the feature table has as
such (`Instructions/Features.lean`). `ptxas` was asked for PTX 9.2 and `sm_120` only; the
rest is from the text of the spec.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on (`shf.py -O3`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Shf

/-- `shf.dir.mode.b32 dst, a, b, c`: `left` is the direction `.l`, otherwise `.r`; `clamp`
is the mode `.clamp`, otherwise `.wrap`. -/
structure Form where
  left  : Bool
  clamp : Bool
  dst   : LAtom
  a     : LAtom
  b     : LAtom
  c     : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written: the destination, `a` and `b` with
the type `.b32`, `c` as an unsigned number of 32 bits. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .b32 f.dst && Sem.canRead .b32 f.a && Sem.canRead .b32 f.b &&
    Sem.canRead .u32 f.c

/-- Which form an instruction is: the direction, the mode and the type `.b32`, in this
order, and four operands. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands.mapM atom? with
  | [dir, mode, ty], some [dst, a, b, c] =>
    if !(dir == "l" || dir == "r") then invalid "shf: the direction is .l or .r"
    else if !(mode == "clamp" || mode == "wrap") then invalid "shf: the mode is .clamp or .wrap"
    else if ty != "b32" then invalid "shf: the type is .b32"
    else if !(isValue c && Sem.canRead .u32 c) then
      invalid "shf: the shift amount is an integer register of 32 bits, or an integer constant"
    else (LogicShift.operands "shf" .b32 i.guarded dst [a, b]).bind fun _ =>
      .ok ⟨dir == "l", mode == "clamp", dst, a, b, c⟩
  | _, _ => invalid "shf: a direction, a mode, the type and four operands are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Introduced in PTX ISA version 3.1", "requires `sm_32` or higher". -/
def feature : Feature := ⟨"shf"⟩

/-- What the form needs to be available: its type, and `shf`. -/
def features (_ : Form) : List Feature := DataType.b32.feature?.toList ++ [feature]

/-- The amount the source is shifted by: "`n = (.mode == .clamp) ? min(c, 32) : c & 0x1f`".
It is at most 32. -/
def amount (clamp : Bool) (c : BitVec 32) : Nat :=
  if clamp then min c.toNat 32 else c.toNat % 32

/-- **The result**, as the code of the section gives it, with `n` the amount:
`(b << n) | (a >> (32-n))` for `shf.l`, `(b << (32-n)) | (a >> n)` for `shf.r`. A shift
of the 32 bits by 32 gives 0. -/
def value (left clamp : Bool) (a b c : BitVec 32) : BitVec 32 :=
  let n := amount clamp c
  if left then (b <<< n) ||| (a >>> (32 - n)) else (b <<< (32 - n)) ||| (a >>> n)

/-- The result for the operands as the form reads them. -/
def valueOf (f : Form) (x y : BitVec DataType.b32.width) (z : BitVec DataType.u32.width) :
    BitVec DataType.b32.width :=
  value f.left f.clamp x y z

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read .b32 f.a
  let y ← Sem.read .b32 f.b
  let z ← Sem.read .u32 f.c
  Sem.write .b32 f.dst (valueOf f x y z)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `shf` does.** If the sources read as `x`, `y` and `z` and the destination can be
written, the program has one behaviour: the destination is set to `valueOf f x y z`,
nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y : BitVec DataType.b32.width} {z : BitVec DataType.u32.width}
    (ha : Interp.Reads d id .b32 f.a s x) (hb : Interp.Reads d id .b32 f.b s y)
    (hc : Interp.Reads d id .u32 f.c s z) (hw : Interp.Writes d id .b32 f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id .b32 f.dst (valueOf f x y z) s)) := by
  show Interp.Behaves d id ((Sem.read .b32 f.a).bind fun x => (Sem.read .b32 f.b).bind fun y =>
    (Sem.read .u32 f.c).bind fun z =>
    (Sem.write .b32 f.dst (valueOf f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- The amount is at most 32. -/
theorem amount_le (clamp : Bool) (c : BitVec 32) : amount clamp c ≤ 32 := by
  unfold amount
  split
  · exact Nat.min_le_right _ _
  · exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

end Shf

end Instructions

end PTX
