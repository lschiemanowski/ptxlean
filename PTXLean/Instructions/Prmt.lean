module

public import PTXLean.Instructions.LogicShift

/-!
# `prmt` (9.7.10.7)

```
prmt.b32{.mode}  d, a, b, c;

.mode = { .f4e, .b4e, .rc8, .ecl, .ecr, .rc16 };
```

"Pick four arbitrary bytes from two 32-bit registers, and reassemble them into a 32-bit
destination register." The bytes are numbered `{b, a} = {{b7, b6, b5, b4}, {b3, b2, b1,
b0}}`. "In the generic form (no mode specified), the permute control consists of four 4-bit
selection values", `c[3:0]` for `d.b0` to `c[15:12]` for `d.b3`: "The 3 lsbs of the
selection value specify which of the 8 source bytes should be moved into the target
position. The msb defines if the byte value should be copied, or if the sign (msb of the
byte) should be replicated over all 8 bits of the target position". "The more specialized
form of the permute control uses the two lsb's of operand c [...] to control the byte
extraction": a table for each mode gives the source of each byte of `d` for `c[1:0]`.

| Form | | Checked |
|---|---|---|
| `prmt.b32 d, a, b, c` | defined: each byte of `d` as the Description says (`generic`, `ctl`), from `c[15:0]` | the device: the probe, every value of `c[15:0]` on two pairs of sources, and on one of them with the bits above `c[15:0]` set and clear; its cases; random programs |
| `prmt.b32.f4e`, `.b4e`, `.rc8`, `.ecl`, `.ecr`, `.rc16` | defined: each byte of `d` from the table of the mode (`Mode.rows`), from `c[1:0]`, copied | the device: the probe, every value of `c[15:0]` for each mode on one pair, also with the bits above it, and on the other pair; its cases; random programs |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `lop3`, `bfi` and the other instructions of a bit-size type: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `prmt`: where the guard is false, the second component of a `.v2` register gets the value of the first; the first keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |
| the mode before the type (`prmt.f4e.b32`) | invalid: the syntax has `prmt.b32{.mode}`; `ptxas` takes it (`STRICTER`) | `ptxas` (`scripts/probes/instructions.sh`) |
| two modes, one mode twice, an unknown mode, another type (`.u32`, `.s32`, `.b64`, `.b16`, `.f32`), none, the type twice, `.sat`, `.ftz`, `.v2` | invalid: not of the syntax; `ptxas` agrees ("Multiple permute modifiers specified", "Unknown modifier '.rc4'", "Unexpected instruction types specified for 'prmt'") | `ptxas` |

**The section contradicts itself for the modes**, and the model takes the tables. The
semantics block has `ctl[0] = ctl[1] = ctl[2] = ctl[3] = (c >> 0) & 0x3` for a mode and
`tmp[8i+7:8i] = ReadByte( mode, ctl[i], tmp64 )`; `ReadByte` is defined nowhere in the
spec, and whatever it is, it is called with the same arguments for the four bytes of `d`,
so the block gives them one value (`blockByte_mode`). The tables give the four bytes one
source only in the four rows of `rc8`, the row 3 of `ecl` and the row 0 of `ecr`
(`constantRows_eq`, a kernel check over every selector of every mode); in the other 18 rows,
for sources whose bytes differ there, no `ReadByte` gives the table's result
(`block_contradicts_table`): `prmt.b32.f4e` of `a = 0x33221100`, `b = 0x77665544` with
`c = 0` is `0x33221100` by the table and four equal bytes by the block. The device gives
the tables' result for every one of the 1,179,648 results of the modes in the sweeps of the
probe, in 884,736 of which the four bytes are not all equal; the Description too speaks of
the tables ("uses the two lsb's of operand c [...] to control the byte extraction"), and
gives the block no meaning of its own. So a mode is its table here. The tables, entry by entry,
are closed forms (`Mode.closed`, `source_eq_closed`): `f4e` the bytes `s` to `s + 3`, `b4e`
`s` down to `s - 3`, modulo 8; `rc8` the byte `s` four times; `ecl` the byte `i` but not
below `s`, `ecr` the byte `i` but not above `s`; `rc16` the half `s % 2` of `a` twice
(`docs/deviations.md`, "Where the spec contradicts itself").

**For the generic form the block and the Description agree**: the block's `ctl[i] = (c >>
4i) & 0xf` is the Description's `c[4i+3:4i]` (`ctl_eq`), and with `ReadByte` for no mode
read as the Description says, the block's bytes are the model's (`block_generic`).

**What of `c` is read.** The generic form reads `c[15:0]`, a mode `c[1:0]`; the other bits do
not change the result (`value_generic_low`, `value_mode_low`). On the device: the sweeps with
`c = i | (i ^ 0xffff) << 16` set every bit of `c[31:16]` in half of their values, and with a
mode every bit above `c[1:0]` is set and clear; the cases have `c` registers and constants
with bits above (`0xffff3210`, `0xfffffffc` to `0xffffffff`, `0x80000003`, `0x100000001`
as a constant, the bits of a single as `c`). The device gives the section's result for each.

**The operands**, by the rule for `.b32` (`LogicShift.operands`): `d` a register of any
fundamental type of 32 bits or a component of a vector register of such a type (5.2.1);
`a`, `b` and `c` that, or a constant. What the probe ran: registers of `.b32`, `.u32`,
`.s32`, `.f32` and `.f16x2` as `d` and as each source; each component of `.v2` and `.v4`
registers of `.u32`, `.s32`, `.b32` and `.f32` as each source; the first and the second
component of a `.v2 .b32` as `d`; `d` the register of `a`, of `b`, of `c`; one register as
`a` and `b`, and as `a` and `c`; an `.f32` register that `add.f32` wrote as each source.
`ptxas` refuses registers of other sizes, predicates and components of vector registers of
other sizes as any operand, which the rule says too.

**Constants** as `a`, `b` and `c` are read as their low 32 bits ("converted to the
appropriate size", 4.5.1), a floating-point constant of 32 bits (`0f...`) as its bits, as
`ptxas` takes them (it refuses `0d...` and `1.5`). The probe has, in each of the eight
combinations of a register and a constant as `a`, `b` and `c`, with the generic form and
each mode: integers, negative ones, ones with bits above 32, the bits of singles,
`WARP_SZ`.

**What the probe ran.** `scripts/probes/prmt.py`, on an RTX 5090: the module assembled by
`ptxas -O0` (the toolchain the model is of), and with `prmt.py -O3` by `ptxas -O3`. It
compares the device with the section as read in Python (the Description and the tables),
not with the model; its docstring lists the grid. Its sweeps are 21 loops over the 65,536
values of `i`, 1,376,256 results; its cases are 2,277 single instructions, 588 of the
generic form. At `-O0` the device gives the section's result for every one, but the three
cases of D1 (a component as destination under a guard that does not hold). At `-O3` the
same: the optimizer changes nothing on these cases.
`scripts/probes/prmt-vectors.py` writes what the device gives into
`Tests/Instructions/PrmtVectors.lean`, where the model (`value`) is checked against every
row: every value of `c[15:0]` of the generic form on one pair (65,536), every 17th on the
other and with the bits above `c[15:0]` (3,856 each), the values of `i` below 64 of each of
the 18 sweeps of the modes (1,152), and the 2,256 cases of the probe in which the
instruction is executed and whose form the model defines, of which those with the same
mode and sources agree on the device and give 2,032 rows: 76,432 rows in all. The other
sweep results the probe compares with the section only. `Tests/Instructions/Prmt.lean` has
examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has the
generic form and the six modes, registers of `.b32`, `.u32`, `.s32` and `.f32` and the
components of the `.v4 .u32` register as `d` and as sources (it has no `.f16x2` register,
which the probe runs), constants as `a`, `b` (integers, the bits of a single) and `c`, and
guards.

**A guard that does not hold** is compared with the spec by the probe, with a register,
`a` and `c` as destination, and not with the model: the random programs have `prmt` under a
guard, plain and negated, and a program that contains such a `prmt` ends in the same state
in the model and on the device; a program does not record whether a guard held.

**Versions and targets.** "Introduced in PTX ISA version 2.0", "`prmt` requires `sm_20` or
higher": every form names the feature `prmt` (`feature`), which the feature table has as
such (`Instructions/Features.lean`), with its type. The section names no version or target
for the modes. `ptxas` was asked for PTX 9.2 and `sm_120` only; the rest is from the text of
the spec (`Tests/Instructions/Prmt.lean`, "Availability").

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'prmt'").
A special register is not a source ("Special register argument not allowed"), which the
spec says itself: special registers are "accessed through mov or cvt instructions"
(chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the mode before the type; the
address of a variable with an offset (`g+4`) as `a` or `c`, and the name of a device
function as `a` or `c` or of the kernel as `b`, which the spec gives to `mov` (9.7.10.3).
Each is a probe of `scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of
these forms was not looked at.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Prmt

/-- `.mode = { .f4e, .b4e, .rc8, .ecl, .ecr, .rc16 }`. -/
inductive Mode where
  /-- forward 4 extract -/
  | f4e
  /-- backward 4 extract -/
  | b4e
  /-- replicate 8 -/
  | rc8
  /-- edge clamp left -/
  | ecl
  /-- edge clamp right -/
  | ecr
  /-- replicate 16 -/
  | rc16
deriving DecidableEq, Repr

/-- The modes by name, in the order of the syntax. -/
def modeNames : List (String × Mode) :=
  [("f4e", .f4e), ("b4e", .b4e), ("rc8", .rc8), ("ecl", .ecl), ("ecr", .ecr), ("rc16", .rc16)]

/-- The six modes. -/
def modes : List Mode := modeNames.map (·.2)

/-- `prmt.b32{.mode} d, a, b, c`: the mode, if there is one, and the operands. -/
structure Form where
  mode : Option Mode
  dst  : LAtom
  a    : LAtom
  b    : LAtom
  c    : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with `.b32`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .b32 f.dst && Sem.canRead .b32 f.a && Sem.canRead .b32 f.b &&
    Sem.canRead .b32 f.c

/-- Which form an instruction is: the type `.b32` and at most one mode after it, as the
syntax writes them (`prmt.b32{.mode}`), and four operands. The operands are checked before
the guard, so that a form that is not PTX is invalid under a guard too. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let named := i.mods.filterMap (modeNames.lookup ·)
  let rest := i.mods.filter fun m => (modeNames.lookup m).isNone
  if named.length > 1 then
    -- `ptxas`: "Multiple permute modifiers specified", also for one mode twice.
    invalid "prmt: more than one mode"
  else if !named.isEmpty && i.mods.head? != some "b32" then
    -- `ptxas` takes `prmt.f4e.b32`; the syntax of the section has `prmt.b32{.mode}` only.
    invalid "prmt: the mode comes after the type"
  else
    (LogicShift.typeOf "prmt" [.b32] rest).bind fun _ =>
      match i.operands.mapM atom? with
      | some [d, a, b, c] =>
        (LogicShift.operands "prmt" .b32 i.guarded d [a, b, c]).bind fun _ =>
          .ok ⟨named.head?, d, a, b, c⟩
      | _ => invalid "prmt: d, a, b and c are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `prmt`: "Introduced in PTX ISA version 2.0", "`prmt` requires `sm_20` or
higher". -/
def feature : Feature := ⟨"prmt"⟩

/-- What the form needs to be available: its type, and `prmt`. The modes came with the
instruction: the section names no version or target for them. -/
def features (_ : Form) : List Feature := DataType.b32.feature?.toList ++ [feature]

/-! ## What it computes, as the section has it -/

/-- `tmp64 = (b<<32) | a;  // create 8 byte source`: the bytes of `a` are `b0` to `b3`, those
of `b` are `b4` to `b7` (`{b, a} = {{b7, b6, b5, b4}, {b3, b2, b1, b0}}`). -/
def tmp64 (a b : BitVec 32) : BitVec 64 := (b.setWidth 64 <<< 32) ||| a.setWidth 64

/-- Byte `k` of the source, `b0` to `b7`. -/
def byte (t : BitVec 64) (k : Nat) : BitVec 8 := t.extractLsb' (8 * k) 8

/-- The selection value of byte `i` of `d` in the generic form: `ctl[i] = (c >> 4i) & 0xf`,
the bits `c[4i+3:4i]` (the table of the default mode: `d.b0` from `c[3:0]` to `d.b3` from
`c[15:12]`). -/
def ctl (c : BitVec 32) (i : Nat) : Nat := ((c >>> (4 * i)) &&& 0xf).toNat

/-- The selector of a mode: `(c >> 0) & 0x3`, the bits `c[1:0]`. -/
def selector (c : BitVec 32) : Nat := ((c >>> 0) &&& 0x3).toNat

/-- **A byte of the generic form**, for the selection value `v`: "The 3 lsbs of the selection
value specify which of the 8 source bytes should be moved into the target position. The msb
defines if the byte value should be copied, or if the sign (msb of the byte) should be
replicated over all 8 bits of the target position [...] msb=0 means copy the literal value;
msb=1 means replicate the sign." -/
def generic (t : BitVec 64) (v : Nat) : BitVec 8 :=
  let x := byte t (v % 8)
  if v / 8 % 2 == 1 then (if x.msb then 0xff else 0) else x

/-- **The table of a mode**, as the section has it: for the selector `c[1:0]` = 0, 1, 2, 3,
the source byte of `d.b3`, `d.b2`, `d.b1` and `d.b0`, in that order. -/
def Mode.rows : Mode → List (List Nat)
  | .f4e  => [[3, 2, 1, 0], [4, 3, 2, 1], [5, 4, 3, 2], [6, 5, 4, 3]]
  | .b4e  => [[5, 6, 7, 0], [6, 7, 0, 1], [7, 0, 1, 2], [0, 1, 2, 3]]
  | .rc8  => [[0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 3, 3]]
  | .ecl  => [[3, 2, 1, 0], [3, 2, 1, 1], [3, 2, 2, 2], [3, 3, 3, 3]]
  | .ecr  => [[0, 0, 0, 0], [1, 1, 1, 0], [2, 2, 1, 0], [3, 2, 1, 0]]
  | .rc16 => [[1, 0, 1, 0], [3, 2, 3, 2], [1, 0, 1, 0], [3, 2, 3, 2]]

/-- The source byte of `d.b[i]` for the selector `s`: the entry of the table in the row of
`s` and the column of `d.b[i]`. -/
def Mode.source (m : Mode) (s i : Nat) : Nat := (m.rows.getD s []).getD (3 - i) 0

/-- A byte of the result: `d.b[i]` for the mode (none: the generic form), the third
operand `c` and the source `t`. With a mode the byte is copied: "the sign extension is
only performed as part of generic form". -/
def readByte : Option Mode → BitVec 32 → BitVec 64 → Nat → BitVec 8
  | none,   c, t, i => generic t (ctl c i)
  | some m, c, t, i => byte t (m.source (selector c) i)

/-- The four bytes, `d.b3` the most significant. -/
def assemble (f : Nat → BitVec 8) : BitVec 32 := f 3 ++ f 2 ++ f 1 ++ f 0

/-- **The result** of `prmt.b32{.mode}` for `a`, `b` and `c`. -/
def value (mode : Option Mode) (a b c : BitVec 32) : BitVec 32 :=
  assemble (readByte mode c (tmp64 a b))

/-! ## The tables in closed form -/

/-- What each table says, as a formula of the selector `s` and the byte `i` of `d`:
`f4e` the bytes `s` to `s + 3`, `b4e` the bytes `s` down to `s - 3`, modulo 8; `rc8` the
byte `s` four times; `ecl` the byte `i` but not below `s`, `ecr` the byte `i` but not
above `s`; `rc16` the half `s % 2` of `a` twice. -/
def Mode.closed : Mode → Nat → Nat → Nat
  | .f4e,  s, i => (s + i) % 8
  | .b4e,  s, i => (s + 8 - i) % 8
  | .rc8,  s, _ => s
  | .ecl,  s, i => max s i
  | .ecr,  s, i => min s i
  | .rc16, s, i => 2 * (s % 2) + i % 2

/-- **The tables are the closed forms**, entry by entry. -/
theorem source_eq_closed (m : Mode) : ∀ s, s < 4 → ∀ i, i < 4 → m.source s i = m.closed s i := by
  cases m <;> decide

/-! ## The semantics block

The block of the section, as it is written:

```
tmp64 = (b<<32) | a;  // create 8 byte source

if ( ! mode ) {
   ctl[0] = (c >>  0) & 0xf;
   ctl[1] = (c >>  4) & 0xf;
   ctl[2] = (c >>  8) & 0xf;
   ctl[3] = (c >> 12) & 0xf;
} else {
   ctl[0] = ctl[1] = ctl[2] = ctl[3] = (c >>  0) & 0x3;
}

tmp[07:00] = ReadByte( mode, ctl[0], tmp64 );
tmp[15:08] = ReadByte( mode, ctl[1], tmp64 );
tmp[23:16] = ReadByte( mode, ctl[2], tmp64 );
tmp[31:24] = ReadByte( mode, ctl[3], tmp64 );
```

`ReadByte` is not defined in the section, nor elsewhere in the spec; here it is a
parameter, `rb`. It is called with the mode, `ctl[i]` and `tmp64`, and not with the
position `i` of the byte. -/

/-- The `ctl[i]` of the block. -/
def blockCtl (mode : Option Mode) (c : BitVec 32) (i : Nat) : Nat :=
  if mode.isNone then ctl c i else selector c

/-- Byte `i` of the block's result, with `ReadByte` given as `rb`. -/
def blockByte (rb : Option Mode → Nat → BitVec 64 → BitVec 8) (mode : Option Mode)
    (a b c : BitVec 32) (i : Nat) : BitVec 8 :=
  rb mode (blockCtl mode c i) (tmp64 a b)

/-- **The generic form: the block is the Description**, where `ReadByte` without a mode is
what the Description says of a selection value (`generic`). -/
theorem block_generic (rb : Option Mode → Nat → BitVec 64 → BitVec 8)
    (h : ∀ v t, rb none v t = generic t v) (a b c : BitVec 32) (i : Nat) :
    blockByte rb none a b c i = readByte none c (tmp64 a b) i := by
  simp [blockByte, blockCtl, readByte, h]

/-- With a mode the block gives the four bytes the same arguments, whatever `ReadByte` is. -/
theorem blockByte_mode (rb : Option Mode → Nat → BitVec 64 → BitVec 8) (m : Mode)
    (a b c : BitVec 32) (i j : Nat) :
    blockByte rb (some m) a b c i = blockByte rb (some m) a b c j := rfl

/-- **With a mode the block contradicts the table** wherever the table gives two bytes of
`d` different sources: for sources whose bytes differ there (`a = 0x33221100`,
`b = 0x77665544`, byte `k` of which is `k`), no `ReadByte` gives the table's bytes at both
places. -/
theorem block_contradicts_table (rb : Option Mode → Nat → BitVec 64 → BitVec 8) (m : Mode)
    (a b c : BitVec 32) (i j : Nat)
    (hne : readByte (some m) c (tmp64 a b) i ≠ readByte (some m) c (tmp64 a b) j) :
    blockByte rb (some m) a b c i ≠ readByte (some m) c (tmp64 a b) i ∨
      blockByte rb (some m) a b c j ≠ readByte (some m) c (tmp64 a b) j := by
  by_cases hi : blockByte rb (some m) a b c i = readByte (some m) c (tmp64 a b) i
  · right
    intro hj
    exact hne (hi.symm.trans ((blockByte_mode rb m a b c i j).trans hj))
  · exact .inl hi

/-- The rows of the tables in which the four bytes of `d` have one source: only there can
the block agree with the table. -/
def constantRows : List (Mode × Nat) :=
  modes.flatMap fun m => ((List.range 4).filter fun s =>
    (List.range 4).all fun i => m.source s i == m.source s 0).map (m, ·)

/-- They are the four rows of `rc8`, the row 3 of `ecl` and the row 0 of `ecr`; in the
other 18 rows of the six tables, the block contradicts the table. -/
theorem constantRows_eq :
    constantRows = [(.rc8, 0), (.rc8, 1), (.rc8, 2), (.rc8, 3), (.ecl, 3), (.ecr, 0)] := by
  decide

/-! ## What of `c` is read -/

theorem ctl_eq (c : BitVec 32) (i : Nat) :
    ctl c i = (c.toNat / 2 ^ (4 * i)) % 16 := by
  simp only [ctl, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have : (0xf : BitVec 32).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- The generic form reads `c[15:0]`: the bits above do not change the result. -/
theorem value_generic_low (a b c : BitVec 32) :
    value none a b c = value none a b (c &&& 0xffff) := by
  have key : ∀ i, i < 4 → ctl c i = ctl (c &&& 0xffff) i := by
    intro i hi
    rw [ctl_eq c i, ctl_eq _ i, BitVec.toNat_and]
    have : (0xffff : BitVec 32).toNat = 2 ^ 16 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    have h16 : 2 ^ 16 = 2 ^ (4 * i) * (16 * 2 ^ (12 - 4 * i)) := by
      rcases i with _ | _ | _ | _ | i <;> first | decide | omega
    rw [h16, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  simp only [value, assemble, readByte, key 0 (by omega), key 1 (by omega), key 2 (by omega),
    key 3 (by omega)]

/-- A mode reads `c[1:0]`: the other bits do not change the result. -/
theorem value_mode_low (m : Mode) (a b c : BitVec 32) :
    value (some m) a b c = value (some m) a b (c &&& 3) := by
  have : selector c = selector (c &&& 3) := by
    simp only [selector, BitVec.ushiftRight_zero, BitVec.and_assoc, BitVec.and_self]
  simp only [value, assemble, readByte, this]

/-! ## The program -/

/-- The program: `a`, `b` and `c` are read as `.b32`, and the result is written to `d`. -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read .b32 f.a
  let y ← Sem.read .b32 f.b
  let z ← Sem.read .b32 f.c
  Sem.write .b32 f.dst (value f.mode x y z)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `prmt` does.** If `a` reads as `x`, `b` as `y` and `c` as `z`, and the
destination can be written, the program has one behaviour: the destination is set to
`value f.mode x y z`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {dc : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y z : BitVec 32}
    (ha : Interp.Reads dc id .b32 f.a s x) (hb : Interp.Reads dc id .b32 f.b s y)
    (hc : Interp.Reads dc id .b32 f.c s z) (hw : Interp.Writes dc id .b32 f.dst s) :
    Interp.Behaves dc id (exec f) s
      (.ok (.next, Interp.setDest id .b32 f.dst (value f.mode x y z) s)) := by
  show Interp.Behaves dc id ((Sem.read .b32 f.a).bind fun x => (Sem.read .b32 f.b).bind
    fun y => (Sem.read .b32 f.c).bind fun z =>
      (Sem.write .b32 f.dst (value f.mode x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  exact (hw.behaves_bind _ _ _).mpr (Interp.behaves_pure _ _)

end Prmt

end Instructions

end PTX
