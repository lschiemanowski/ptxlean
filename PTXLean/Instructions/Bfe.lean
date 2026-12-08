module

public import PTXLean.Instructions.IntArith

/-!
# `bfe` (9.7.1.20)

```
bfe.type  d, a, b, c;      .type = { .u32, .u64, .s32, .s64 }
```

"Extract bit field from a and place the zero or sign-extended result in d. Source b gives
the bit field starting bit position, and source c gives the bit field length in bits.
Operands a and d have the same type as the instruction type. Operands b and c are type
.u32, but are restricted to the 8-bit value range 0..255." The semantics block:

```
msb = (.type==.u32 || .type==.s32) ? 31 : 63;
pos = b & 0xff;  // pos restricted to 0..255 range
len = c & 0xff;  // len restricted to 0..255 range

if (.type==.u32 || .type==.u64 || len==0)
    sbit = 0;
else
    sbit = a[min(pos+len-1,msb)];

d = 0;
for (i=0; i<=msb; i++) {
    d[i] = (i<len && pos+i<=msb) ? a[pos+i] : sbit;
}
```

| Form | | Checked |
|---|---|---|
| `bfe.u32`, `bfe.s32` | defined: the semantics block, bit by bit (`value`), with `b` a register, the first component of a vector register, or a constant | the device: random programs, and the probe with every start from 0 to 33 and some to 255, each with fourteen to seventeen lengths, `b` and `c` from registers and as constants |
| `bfe.u64`, `bfe.s64` | defined: the same, where `b` and `c` are in 0..255, which a constant always is; `b` and `c` in registers or components of any of them | the device: random programs (a register `b` or `c` kept in 0..255), and the probe with every start from 0 to 65 and some to 255, each with fourteen to seventeen lengths, `b` and `c` from registers and as constants |
| `bfe.u64`, `bfe.s64` where `b` or `c`, read as `.u32`, is above 255 | **no meaning in the model**: the program stops as `unsupported` (`outside`, `behaves_exec_outside`). The device reads `b` and `c` as unsigned 32-bit numbers, all of their bits, where the semantics keeps their low 8 bits (`b & 0xff`): `bfe.u64` of `0xdeadbeefcafef00d` from 256 with length 8 gives 0, where the section starts at 0 and gives `0xd`, and from 0 with length 264 the whole value, where the section has the length 8 (`docs/deviations.md`, D18). Only a register can hold such a value; the check is at run time, on the 32 bits each operand is read as, and the decoder accepts the form. The rule is a value above 255 and nothing more, so the program also stops where only `b` is above 255 and the length is 0, though the section gives 0 for every start there and the device gives 0 too (`bfe.u64` from `0x103` with length 0 in the probe) | the probe: 244 cases with a register value above 255 as `b`, as `c` or as both, of which 199 differ from the section; the probe checks every one of the 244 against the semantics block without the two masks too (`nomask`), and the device gives that for each; with values 0..255 in registers, and with constants, 10,004 of the 10,012 other cases of the two types give the section's result, and the eight others are D1 |
| `bfe.u32`, `bfe.s32` with `b` in a component of a vector register other than the first (`.y`, `.z`, `.w`) | **refused** (`unsupported`, by the decoder): the device reads `b` as 0 there, and `c` with it, and gives 0: `bfe.u32` of `0xcafef00d` from 3 with length 8 gives 0, where the section gives 1 (`docs/deviations.md`, D20). The code takes the start and the length from the zero register (`PRMT R0, RZ, R0, 0x0`). `b` in the first component, and `c` in any component, are read as the section says, and with the 64-bit types `b` in any component. `ptxas` crashed on one module with `b` in `.y` of a `.v2` register (D20) | found by the random programs (48 of 200 programs of seed 932 differed; the six of the first twenty that were looked at end in a `bfe` with `b` in `.y`, `.z` or `.w` of the `.v4 .u32` register); the probe: `b` and `c` in each component of a `.v2` and a `.v4 .u32` register with four starts and lengths, the other operand a register and a constant: with `b` in `.y`, `.z` or `.w` the 64 cases of the 32-bit types give 0, every one, and the other cases of the 32-bit types the section's result; of the 64-bit types those with `0x105` in a component deviate as D18, and the others give the section's result |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, integer `mul`, `mad` and `min` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `bfe`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the four types. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |
| `bfe` with another type (`.b32`, `.b64`, `.u16`, `.s16`, `.u8`, `.f32`, `.pred`), with none, or with two | invalid: not a `.type` of the syntax; `ptxas` agrees ("Unexpected instruction types specified for 'bfe'"). The example of the section, `bfe.b32 d,a,start,len;`, has one of these types and is not PTX either: `ptxas` refuses it | `ptxas` (`scripts/probes/instructions.sh`) |
| a constant `b` or `c` outside 0..255 | invalid: "restricted to the 8-bit value range 0..255"; `ptxas` agrees ("value '256' out of range, expected to be in range [0..255]"), also for a negative constant and for one with bits above 32 (`fieldConstant`) | `ptxas` |

**The field, as the semantics block gives it.** `msb` is 31 or 63, the most significant
bit of the type. `pos` and `len` are the low 8 bits of `b` and `c` (`pos`, `len`). The
sign bit `sbit` is 0 for the unsigned types and for a length of zero, and otherwise the bit
of `a` at `pos + len - 1`, or at `msb` where the field runs beyond it (`sbit`). Bit `i` of
the result is the bit of `a` at `pos + i` where `i` is within the length and `pos + i` is
not beyond `msb`, and the sign bit everywhere else (`bit`). `value` puts the bits together
and is the definition; the cases the text names follow from it:

* a length of zero gives 0 ("If the bit field length is zero, the result is zero"), for
  the signed types too, as `sbit` is then 0;
* a start beyond the most significant bit gives the sign bit in every bit ("the
  destination d is filled with the replicated sign bit of the extracted field"): 0 for the
  unsigned types, and for the signed ones the bit at `min(pos + len - 1, msb)`, which is
  `msb`, the sign of `a`;
* a field that runs beyond the most significant bit keeps the bits of `a` from `pos` to
  `msb` and fills above them with the sign bit, which for the signed types is the bit at
  `msb`, so the field is shifted right arithmetically; for the unsigned types with zeros;
* a field within the type is extended above its length with zeros for the unsigned types
  and with its own top bit, at `pos + len - 1`, for the signed ones.

**The sign bit.** The paragraph of the description that defines it reads, in the text of
the spec: ".s32, .s64: msb of input a if the extracted field extends beyond the msb of a
msb of extracted field, otherwise", which has lost its order. The semantics block decides:
`sbit = a[min(pos+len-1,msb)]`, which is the msb of `a` where the field extends beyond it
and the msb of the field otherwise, and that is the reading here. With a length of zero
the block gives `sbit = 0`, which the description does not name.

**`b` and `c`.** "Operands b and c are type .u32": a register of type `.u32`, `.s32` or
`.b32`, or a component of a vector register of such a type, by the ordinary rule of 5.2.1
(`Sem.canRead .u32`), whatever the type of the instruction; `ptxas` refuses 16- and 64-bit
registers, floating-point ones (also `.f16x2`) and predicates there; `b` in a component
other than the first is refused (D20, above). A register is read as its 32 bits, and the semantics keeps the low 8 (`b & 0xff`): with the 32-bit types the
device does so, with values that have bits above the low 8 (`0x100`, `0x1200`,
`0xffffff00`, `0x80000000` added) as `b`, as `c` and as both; with the 64-bit types it
does not: where one is above 255 the model has no meaning for the instruction (D18,
above). The value of each is checked as it is read, as `.u32`, which is how the device reads
it. "But are restricted to the 8-bit value range 0..255": an integer
constant is `b` or `c` only if its value is in 0..255 (`fieldConstant`), as `ptxas` asks;
`WARP_SZ` is 32. A floating-point constant is not one (`ptxas` refuses it).

**`a` and `d`** "have the same type as the instruction type" (`IntArith.operands`): a
register of the type, of the other integer type of its size or of the bit-size type of its
size (5.2.1), or a component of a vector register of such a type; `a` can be an integer
constant, of which the low bits of the type are read ("converted to the appropriate size",
4.5.1). `ptxas` refuses floating-point registers and constants, and registers of another
size, as `a` and as `d`.

**What the probe ran.** `scripts/probes/bfe.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, line by line from
the semantics block, not with the model. For each of the four types: every start from 0
to two beyond the most significant bit and the starts 100, 127, 128, 200, 254 and 255,
each with the lengths 0, 1, 2, 3, 5, 8, half the width less one, half the width, the width
less one, the width, the width and one, 100, 128 and 255, and the lengths that end the
field one before the most significant bit, exactly at it and one beyond it; with the value
`0xdeadbeefcafef00d` (its low 32 bits for the 32-bit types) and with its complement, so
that for the signed types and every start and length other than 0 the sign bit of the field
is set in one and clear in the other (for the unsigned types, and for a length of 0, the
sign bit is 0 for both); `b` and `c` from `.u32` registers, and as constants. And: `a` all zeros, all ones
and only its most significant bit set, with ten starts and lengths; `b` and `c` with bits
above the low 8 (above), in `.s32` and `.b32` registers and in components of a `.v2 .u32`
register, and in each component of a `.v2` and a `.v4 .u32` register, and `WARP_SZ`; `b` or `c` in a `.b32` register that `ld.global.f32` wrote or
`add.f32` of zero, with eleven and ten bit patterns, the bits of 3.0 among them, where the
device converts such a register as the amount of `shl.b64` (D17): `bfe` reads its bits,
beside a 64-bit `a` as beside a 32-bit one (with the 64-bit types all 32 of them, D18,
and the model has no meaning for these);
`a` in a register of the bit-size type that `ld.global.f32`, `add.f32`, `ld.global.f64` or
`add.f64` wrote, whose bits are extracted as the section says; integer constants as `a`,
within the type, negative and with bits above it, and `WARP_SZ`; registers of the integer
and bit-size types of the size as `d` and `a`; a guard that holds and one that does not; a
component of a `.v2` register as destination, first and second, with a guard and without;
components as `a`; the destination as `a`, and with the 32-bit types as `b` and as `c`;
one register as `b` and `c`, and as `a` and `b`. That is 16,250 cases, and the device gives
what the section says for every one but the sixteen of D1, the 199 of D18 and the 64 of
D20, and the probe checks the 244 cases of the 64-bit types with `b` or `c` above 255
against the block without its two masks, which the device gives for each. With the
optimizer on (`bfe.py -O3`) it gives the same but for 106 cases of `bfe.s32` with a
constant start beyond the most significant bit, which the optimizer replaces by all ones
whatever `a` is (D19, outside the model). `scripts/probes/bfe-vectors.py` writes what
the device gives into `Tests/Instructions/BfeVectors.lean` for the cases in which the
instruction is executed and whose form the model defines: those without a guard, and those
under a guard that holds with a register as destination, less the 64-bit ones with `b` or
`c` above 255 and the 32-bit ones with `b` in a component other than the first. (A guard
that does not hold is defined too, as nothing written; those cases are not rows.) A row is
the three sources, so cases with the same sources are one row, and must give one result on
the device: 15,198 rows, 2,762 each of `.u32` and `.s32` and 4,837 each of `.u64` and
`.s64`. There the model's result is checked against every row, a constant
read as the model reads it (`Const.toBits?`). `Tests/Instructions/Bfe.lean` has examples
chosen by hand. Random programs are those of `lake exe instrfuzz`, which has the four types,
registers of the integer and bit-size types of the size, components of the `.v4 .u32`
register, integer constants as `a`, `b` and `c` (for `b` and `c` in 0..255), registers as
`b` and `c` (with the 32-bit types as `b` no component of the vector register other than the
first, D20), masked to below 64 one time in two, and with the 64-bit types otherwise to
0..255 (D18), and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `bfe` under a guard, plain and negated, and a program that
contains such a `bfe` ends in the same state in the model and on the device. A program does
not record whether a guard held, so this does not show that a guard that does not hold was
compared.

**Versions and targets.** "Introduced in PTX ISA version 2.0", "`bfe` requires `sm_20` or
higher": every form names the feature `bfe` (`feature`), which the feature table has as
such (`Instructions/Features.lean`), with its type. `ptxas` was asked for PTX 9.2 and
`sm_120` only; the rest is from the text of the spec.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'bfe'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10). And a constant `b` or `c` outside
0..255, which the text restricts and the semantics block would reduce to its low 8 bits, is
not PTX, as for `ptxas`.

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) as any source, and the name of a device function or of the kernel as `a`,
which the spec gives to `mov` (9.7.10.3); and a register of type `.f16x2` as `a` or as the
destination of the 32-bit types, which 5.2.1 does not make compatible with an integer type
(`DataType.compatible`). Each is a probe of `scripts/probes/instructions.sh` marked
`STRICTER`. What `ptxas` makes of these forms was not looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on, but for D19.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Bfe

/-- `bfe.t dst, a, b, c` -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The types of `bfe`: `.type = { .u32, .u64, .s32, .s64 }`. -/
def types : List DataType := [.u32, .u64, .s32, .s64]

/-- The type `b` and `c` are read with, whatever the type of the instruction: "Operands b
and c are type .u32". -/
def fieldType : DataType := .u32

/-- The operands of the form can be read and written: `d` and `a` with its type, `b` and
`c` as `.u32`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead fieldType f.b &&
    Sem.canRead fieldType f.c

/-- `b` or `c`: a register or a component of one of a type compatible with `.u32`, or an
integer constant in 0..255. "Operands b and c are type .u32, but are restricted to the
8-bit value range 0..255": `ptxas` refuses a constant outside it, also a negative one and
one with bits above 32, by its whole value ("value '256' out of range, expected to be in
range [0..255]"). -/
def fieldConstant : LAtom → Bool
  | .imm c =>
    match c.int? with
    | some (v, _) => decide (v.toNat ≤ 255)
    | none        => false
  | _ => true

/-- `b` or `c` of an instruction of type `t`, checked. -/
def field (which : String) (x : LAtom) : Except DecodeError Unit :=
  if !(isValue x && Sem.canRead fieldType x) then
    invalid ("bfe: " ++ which ++ " is a 32-bit integer register, or an integer constant")
  else if !fieldConstant x then
    invalid ("bfe: a constant " ++ which ++ " is in the range 0..255")
  else .ok ()

/-- `bfe.u32` or `bfe.s32` with `b` in a component of a vector register other than the first
(`.y`, `.z`, `.w`). The device reads such a `b` as 0, and `c` with it, and the result is 0:
`bfe.u32` of `0xcafef00d` from 3 with length 8 gives 0, where the section gives 1
(`docs/deviations.md`, D20). The first component, and `c` in any component, are read as the
section says. With the 64-bit types the device reads such a `b` as the section says. -/
def laterComponent (f : Form) : Bool :=
  f.t.width == 32 &&
    match f.b with
    | .reg _ (some i) => i.val != 0
    | _ => false

/-- Which form an instruction is: one modifier, its type, and four operands. The operands
are checked before the forms the device does not do as the section says, so that a form
that is not PTX is invalid under a guard too. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b, c] =>
    (LogicShift.typeOf "bfe" types i.mods).bind fun t =>
      (IntArith.operands "bfe" t t false dst [a]).bind fun _ =>
        (field "b" b).bind fun _ =>
          (field "c" c).bind fun _ =>
            let f : Form := ⟨t, dst, a, b, c⟩
            if laterComponent f then
              unsupported "bfe: b in a component other than the first (docs/deviations.md, D20)"
            else (LogicShift.guardedDst "bfe" i.guarded dst).bind fun _ => .ok f
  | _ => invalid "bfe: four operands, a register and three values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `bfe`: "Introduced in PTX ISA version 2.0", "`bfe` requires `sm_20` or
higher". -/
def feature : Feature := ⟨"bfe"⟩

/-- What the form needs to be available: its type, and `bfe`. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- `msb = (.type==.u32 || .type==.s32) ? 31 : 63;` -/
def msb (t : DataType) : Nat := t.width - 1

/-- `pos = b & 0xff;  // pos restricted to 0..255 range` -/
def pos (b : BitVec 32) : Nat := (b &&& 0xff).toNat

/-- `len = c & 0xff;  // len restricted to 0..255 range` -/
def len (c : BitVec 32) : Nat := (c &&& 0xff).toNat

/-- `if (.type==.u32 || .type==.u64 || len==0) sbit = 0; else sbit = a[min(pos+len-1,msb)];` -/
def sbit (t : DataType) (x : BitVec t.width) (pos len : Nat) : Bool :=
  if !t.elem.isSignedInt || len == 0 then false
  else x.getLsbD (min (pos + len - 1) (msb t))

/-- `d[i] = (i<len && pos+i<=msb) ? a[pos+i] : sbit;` -/
def bit (t : DataType) (x : BitVec t.width) (pos len i : Nat) : Bool :=
  if i < len && pos + i ≤ msb t then x.getLsbD (pos + i) else sbit t x pos len

/-- **The result** for a value `x` of the type and the operands `b` and `c`: `d = 0`, and for
`i` from 0 to `msb` the bit `i` of `d` is `bit`. -/
def value (t : DataType) (x : BitVec t.width) (b c : BitVec 32) : BitVec t.width :=
  (List.range t.width).foldl
    (fun d i => if bit t x (pos b) (len c) i then d ||| BitVec.twoPow _ i else d) 0

/-- `b` or `c`, read as `.u32`, is above 255, with `.u64` or `.s64`: the device reads them
as unsigned 32-bit numbers, all of their bits, where the semantics keeps their low 8 bits
(`docs/deviations.md`, D18). With the 64-bit types `bfe` of `0xdeadbeefcafef00d` from 256
(in a register) with length 8 gives 0 on the device, where the section starts at 0 and gives
`0xd`. With values 0..255 the device gives the section's result. A constant `b` or `c` is in
0..255 (`fieldConstant`), so only a register can be above 255. -/
def outside (t : DataType) (p n : BitVec 32) : Bool :=
  t.width == 64 && (decide (255 < p.toNat) || decide (255 < n.toNat))

/-- Why a program stops where `outside` holds. -/
def outsideReason : String :=
  "bfe: b or c of .u64 or .s64 above 255 (docs/deviations.md, D18)"

/-- The program: `a`, `b` and `c` are read, and the field is written to the destination;
with `.u64` and `.s64`, where `b` or `c` is above 255, the model has no meaning for the
instruction (D18). -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let p ← Sem.read fieldType f.b
  let n ← Sem.read fieldType f.c
  if outside f.t p n then Sem.unsupported outsideReason
  else do
    Sem.write f.t f.dst (value f.t x p n)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `bfe` does.** If `a` reads as `x`, `b` as `p` and `c` as `n`, with the 64-bit types
`p` and `n` within 0..255, and the destination can be written, the program has one
behaviour: the destination is set to the field of `x` that `p` and `n` give, nothing else
changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    {p n : BitVec 32}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id fieldType f.b s p)
    (hc : Interp.Reads d id fieldType f.c s n) (hin : outside f.t p n = false)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x p n) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read fieldType f.b).bind
    fun p => (Sem.read fieldType f.c).bind fun n =>
    if outside f.t p n then Sem.unsupported outsideReason
    else (Sem.write f.t f.dst (value f.t x p n)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  simp only [hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **`bfe.u64` and `bfe.s64` with `b` or `c` above 255 have no meaning in the model** (D18):
if the sources read as `x`, `p` and `n` and one of `p` and `n` is above 255 with a 64-bit
type, the program stops as unsupported, with `outsideReason`, and changes nothing. -/
theorem behaves_exec_outside {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.t.width} {p n : BitVec 32}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id fieldType f.b s p)
    (hc : Interp.Reads d id fieldType f.c s n) (hout : outside f.t p n = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported outsideReason)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read fieldType f.b).bind
    fun p => (Sem.read fieldType f.c).bind fun n =>
    if outside f.t p n then Sem.unsupported outsideReason
    else (Sem.write f.t f.dst (value f.t x p n)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  simp only [hout, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- With the 32-bit types the model has a meaning for every `b` and `c`. -/
theorem outside_of_width {t : DataType} (h : t.width = 32) (p n : BitVec 32) :
    outside t p n = false := by
  simp [outside, h]

end Bfe

end Instructions

end PTX
