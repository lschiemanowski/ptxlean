module

public import PTXLean.Instructions.Common

/-!
# `add.cc` and `addc`: addition with a carry (PTX ISA 9.7.2.1, 9.7.2.2)

```
add.cc.type        d, a, b;     d = a + b;          carry-out written to CC.CF
addc{.cc}.type     d, a, b;     d = a + b + CC.CF;  if .cc specified, carry-out written to CC.CF
  .type = { .u32, .s32, .u64, .s64 }
```

"Instructions `add.cc`, `addc`, `sub.cc`, `subc`, `mad.cc` and `madc` reference an
implicitly specified condition code register (CC) having a single carry flag bit (CC.CF)
[...]. No other instructions access the condition code, and there is no support for
setting, clearing, or testing the condition code. The condition code register is not
preserved across calls". "Behavior is the same for unsigned and signed integers."

## The carry flag

The flag is the thread's (`Thread.carry`). It has no value until one of these
instructions writes it, and none again after a call begins or returns. An `addc` without
`.cc` reads it and leaves it. An instruction whose guard fails is not executed, so it
neither reads nor writes it.

**Reading a flag that has no value is a restriction of the model.** The spec says only
that the flag "is not preserved across calls", and nothing of a flag that was never
written: it withholds the value and does not call the read undefined. The model gives
such a read no meaning and reports it as it reports reading a register that was never
written (`UBReason.noCarry`). So a theorem about a program includes that it reads the
flag only after one of these instructions set it, and a program that reads it elsewhere
is outside what the model describes, although it may have a meaning: on an RTX 5090
(`scripts/probes/carry.py`) a flag that was never written reads as 0, and a flag survives
a call. There the flag is also kept across other instructions, a guard that fails and a
branch, as here.

**The flag is one of an addition.** `sub.cc` and `subc` (`Instructions/Subc.lean`) use the
same flag by the spec, but on the device they keep it the other way round: after `add.cc`
with a carry, `subc` of 0 and 0 gives 0 and not -1 (`docs/deviations.md`, D15). So the
flag remembers which kind of instruction wrote it (`FlagKind`): these write it as the
carry of an addition, `addc` reads it as one, and an `addc` that finds the borrow of a
subtraction has no meaning in the model (`unsupported`).

## `add.cc` (9.7.2.1): what is defined, and how it was checked

| Form | | Checked |
|---|---|---|
| `add.cc.u32`, `add.cc.s32`, `add.cc.u64`, `add.cc.s64` | defined: `d` is the sum of `a` and `b` in the bits of the type (`value` with no carry in), and the flag the carry out of the sum of the two unsigned numbers (`carry`); the flag before is not read ("`d = a + b;`") | the device: random programs for the four types, each followed by an `addc` that copies the flag into a register (the programs compare the registers and memory at the end, so a flag copied into a register that a later instruction writes again is not compared); `scripts/probes/add-cc.py` for each type, at every pair of thirteen values, with constants, registers of every integer type of the width, guards, components and the destination as a source, every case with the flag 0 and with the flag 1 before, at `-O0` and `-O3`, each result and flag compared with the section. `Tests/Instructions/AddCcVectors.lean` records the `-O0` cases in which the instruction is executed and the form is defined: the cases under a false guard, and those at `-O3`, are compared with the section by the probe only |
| the flag across other instructions, a guard that fails, a branch, and the example of the section | other instructions, and an instruction of 9.7.2 whose guard fails, leave the flag. The probe sets the flag (1, and in a second part 0), runs a group of instructions that do not belong to 9.7.2, and reads the flag after the group: a 64-bit `add` alone; `sub.u64`, `mul.wide.u32`, `mad.lo.u32`, `mul.hi.u32` and `sub.u32` together; `setp`, `selp` and `setp` together; `shl.b64`, `shr.u64` and two `cvt` together. It does not read the flag after each of a group alone | the device: `scripts/probes/carry.py`, and the same kernels, with the same initial values, in the model (`Tests/Instructions/Addc.lean`) |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for every instruction: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). For `add.cc` the device does what the spec says there, with each type, a guard that holds and one that does not, every component of two vector registers of the width, and the flag 0 and 1 before | the probe |
| the bit bucket `_` as destination (`add.cc.u32 _, a, b`) | invalid: 9.2 of the spec allows `_` as a destination, but `ptxas` refuses it for `add.cc`, and where `ptxas` is narrower than the spec the decoder follows `ptxas` | `ptxas` (probe `add-cc-bucket`) |
| `.cc` after the type, `.cc` twice, `.sat`, a rounding modifier, a type other than the four, two types, two or four operands, a special register or a register of another width as an operand | invalid: not in the syntax of the section; `ptxas` takes `.cc` after the type and twice (and `.pred`, a function name and a variable with an offset as a source), and the decoder refuses them (`STRICTER`, `units/9.7.2.1.marks`) | `ptxas` (`scripts/probes/instructions.sh`, `scripts/sweep.py`) |

Feature rows: "64-bit `add.cc` introduced in PTX ISA version 4.3", and it "requires `sm_20`
or higher" (`wideFeature`); 32-bit `add.cc` is from PTX 1.2 on every target, before the
versions of the project, and has none.

What the two sections share is in this file and is used by both: the form, the decoder, the
sum and the carry with a carry in (`value`, `carry`) and what the program does (`exec`).

## `addc` (9.7.2.2): what is defined, and how it was checked

| Form | | Checked |
|---|---|---|
| `addc.u32`, `addc.s32`, `addc.u64`, `addc.s64` | defined: `d` is the sum of `a`, `b` and the flag in the bits of the type (`value` with the flag as the carry in); the flag is read and left as it was ("`d = a + b + CC.CF;`", and "if .cc specified, carry-out written to CC.CF") | the device: random programs for the four types, each `addc` after an `add.cc.u32` that sets the flag (one time in three with all ones as a source, so that it is 1 unless the other is 0), one time in three with an integer `add`, `sub`, `mul` or `mad` between, and followed by an `addc.u32 r, 0, 0` that copies the flag after it into a register (the programs compare the registers and memory at the end, so a flag copied into a register that a later instruction writes again is not compared); `scripts/probes/addc.py` for each type, at every pair of thirteen values, with constants, registers of every integer type of the width, guards, components and the destination as a source, every case with the flag 0 and with the flag 1 before it, set by an `add.cc.u32` of its own, at `-O0` and `-O3`, each result and the flag after compared with the section. `Tests/Instructions/AddcVectors.lean` records the `-O0` cases in which the instruction is executed and the form is defined, with the flag before as a part of each row: the cases under a false guard, and those at `-O3`, are compared with the section by the probe only |
| `addc.cc.u32`, `addc.cc.s32`, `addc.cc.u64`, `addc.cc.s64` | defined: the same sum, and the flag the carry out of the sum of the two unsigned numbers and the flag before (`carry`), also where the flag alone makes it leave the type | as for `addc`: the random programs have each of the four with `.cc`, and the probe runs every case of `addc` with `.cc` too |
| a flag that has no value: no instruction of 9.7.2 has written it, or a call began or returned after it was written | no meaning in the model (`UBReason.noCarry`, above): the section gives the flag no value there, and the model invents none. As a record, not modelled: on an RTX 5090 an `addc` reads such a flag as 0, and a flag survives a call | the device: `scripts/probes/carry.py`, `never written` and `after a call` |
| the flag written by `sub.cc` or `subc` | not defined (`unsupported`): the device keeps the flag of a subtraction the other way round (`docs/deviations.md`, D15) | the device: `scripts/probes/carry.py`, `sub.cc then addc` |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for every instruction (`Sem.guardSafe`; `docs/deviations.md`, D1). On the device, `addc` without `.cc` under a guard that does not hold leaves the value of the first component in the component after it (each type; `.y` of a `.v2` register, `.y`, `.z` and `.w` of a `.v4 .u32` one), which the probe records; `addc.cc` does what the section says in the same cases | the probe (its `DEVIATES`) |
| the bit bucket `_` as destination (`addc.u32 _, a, b`, `addc.cc.u32 _, a, b`) | invalid: 9.2 of the spec allows `_` as a destination, but `ptxas` refuses it for `addc`, and where `ptxas` is narrower than the spec the decoder follows `ptxas` | `ptxas` (probes `addc-bucket`, `addc-cc-bucket`) |
| `.cc` after the type, `.cc` twice, `.sat` (before or after the type), the name of a device function or of the kernel or a variable with an offset as a source | invalid: not in the syntax of the section ("No saturation"); `ptxas` takes them, and the decoder refuses them (`STRICTER`, `units/9.7.2.2.marks`) | `ptxas` (`scripts/probes/instructions.sh`, `scripts/sweep.py`) |
| a type other than the four (`.u16`, `.b32`, `.f32`, ...), two types or none, a rounding modifier, two or four operands, a register of another width or of a floating-point type, a predicate, a special register, a variable or a floating-point constant as an operand | invalid: not in the syntax of the section. `ptxas` takes `addc.u16` and refuses `addc.cc.u16`; the decoder refuses both (`STRICTER`) | `ptxas` (`scripts/probes/instructions.sh`, `scripts/sweep.py`) |

Feature rows: "64-bit addc introduced in PTX ISA version 4.3", and it "requires sm_20 or
higher" (`wideFeature`, the row of `add.cc`); 32-bit `addc` is from PTX 1.2 on every
target, before the versions of the project, and has none.

## Evidence

From the spec. The forms are compared with `ptxas` (`scripts/probes/instructions.sh`,
`scripts/sweep.py`), and what a thread computes with an RTX 5090
(`scripts/probes/carry.py`, `scripts/probes/add-cc.py`, `scripts/probes/addc.py` and
`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Addc

/-- `add.cc.t dst, a, b` or `addc{.cc}.t dst, a, b`. -/
structure Form where
  t        : DataType
  /-- The instruction is `addc`: it adds the carry flag. -/
  carryIn  : Bool
  /-- `.cc`: it writes the carry flag. -/
  carryOut : Bool
  dst      : LAtom
  a        : LAtom
  b        : LAtom
deriving DecidableEq, Repr

def types : List DataType := [.u32, .s32, .u64, .s64]

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- The instruction is one of these: `addc`, or an `add` with `.cc`. -/
def claims (i : LInstr) : Bool := i.opcode == "addc" || (i.opcode == "add" && i.mods.contains "cc")

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let cc := (i.mods.filter (· == "cc")).length
  if cc > 1 then invalid "add.cc, addc: a modifier twice"
  -- `add.cc.type` and `addc{.cc}.type`: `.cc` comes first. `ptxas` takes it after the type
  -- too; the decoder follows the syntax of the sections (`STRICTER`).
  else if cc == 1 && i.mods.head? != some "cc" then invalid "add.cc, addc: .cc comes before the type"
  else
    match i.mods.filter (· != "cc"), i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "add.cc, addc: not a type"
      | some t =>
        if !types.contains t then invalid "add.cc, addc: a type the instruction does not have"
        else if !(isRegister dst && isValue a && isValue b &&
            Sem.canWrite t dst && Sem.canRead t a && Sem.canRead t b) then
          invalid "add.cc, addc: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "add.cc, addc: a guarded write to a component of a vector register"
        else .ok ⟨t, i.opcode == "addc", cc == 1, dst, a, b⟩
    | _, _ =>
      invalid "add.cc, addc: one type and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "64-bit `add.cc` [and `addc`] introduced in PTX ISA version 4.3", and they require
`sm_20` or higher. -/
def wideFeature : Feature := ⟨"64-bit add.cc and addc"⟩

def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ (if f.t.width == 64 then [wideFeature] else [])

/-- The sum, in the bits of the type. -/
def value (f : Form) (x y : BitVec f.t.width) (cin : Bool) : BitVec f.t.width :=
  BitVec.ofNat _ (x.toNat + y.toNat + cin.toNat)

/-- The carry out of the sum. -/
def carry (f : Form) (x y : BitVec f.t.width) (cin : Bool) : Bool :=
  decide (2 ^ f.t.width ≤ x.toNat + y.toNat + cin.toNat)

/-- What the instruction does: the sum of the sources, and of the carry flag for `addc`,
is written to the destination, and with `.cc` the carry out of it to the carry flag. -/
def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (if f.carryIn then Sem.carry .carry else Prog.pure false).bind fun cin =>
      (Sem.write f.t f.dst (value f x y cin)).bind fun _ =>
        if f.carryOut then
          (Sem.setCarry .carry (carry f x y cin)).bind fun _ => Prog.pure Control.next
        else Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What the program does -/

section Laws

variable {d : Decls} {id : ThreadId} {s : Exec} {fr : Frame} {rest : List Frame}

/-- The carry the instruction adds is `cin`: for `addc` the thread has that carry, and
for `add.cc` there is none to add. -/
def CarryIn (f : Form) (s : Exec) (id : ThreadId) (cin : Bool) : Prop :=
  if f.carryIn then Step.Carry s id .carry cin else cin = false

/-- It is so where a step begins. -/
theorem CarryIn.enter {f : Form} {cin : Bool} {id' : ThreadId} (h : CarryIn f s id cin) :
    CarryIn f (Step.enter id' s) id cin := by
  unfold CarryIn at h ⊢
  split
  · next hc => rw [if_pos hc] at h; exact h.enter
  · next hc => rw [if_neg hc] at h; exact h

/-- The first part of the program: the sources and the carry are read. -/
theorem behaves_exec_iff (f : Form) {x y : BitVec f.t.width} {cin : Bool}
    (h : Step.InCall s id fr rest) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hc : CarryIn f s id cin)
    (out : Except Failure (Control × Exec)) :
    Interp.Behaves d id (exec f) s out ↔
      Interp.Behaves d id ((Sem.write f.t f.dst (value f x y cin)).bind fun _ =>
        if f.carryOut then
          (Sem.setCarry .carry (carry f x y cin)).bind fun _ => Prog.pure Control.next
        else Prog.pure Control.next) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold CarryIn at hc
  cases hci : f.carryIn with
  | true =>
    rw [hci] at hc
    simp only [↓reduceIte] at hc ⊢
    exact h.behaves_carry_bind hc _ out
  | false =>
    rw [hci] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [hc]
    rfl

/-- **What `addc` without `.cc` does.** The destination register is set to the sum, and
nothing else changes: the carry is read and left. -/
theorem behaves_exec (f : Form) {x y : BitVec f.t.width} {cin : Bool} {r : RegRef}
    (hco : f.carryOut = false) (hdst : f.dst = .reg r none)
    (h : Step.InCall s id fr rest) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hc : CarryIn f s id cin)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t (.reg r none) (value f x y cin) s)) := by
  rw [behaves_exec_iff f h ha hb hc, hw.behaves_bind, hco, hdst]
  exact Interp.behaves_pure _ _

/-- **What `add.cc` and `addc.cc` do.** The destination register is set to the sum and
the carry flag to the carry out of it. -/
theorem behaves_exec_cc (f : Form) {x y : BitVec f.t.width} {cin : Bool} {r : RegRef}
    (hco : f.carryOut = true) (hdst : f.dst = .reg r none)
    (h : Step.InCall s id fr rest) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hc : CarryIn f s id cin)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Step.carried id .carry (carry f x y cin)
        (Interp.setDest id f.t (.reg r none) (value f x y cin) s))) := by
  rw [behaves_exec_iff f h ha hb hc, hw.behaves_bind, hco, hdst]
  simp only [↓reduceIte]
  exact ((h.setDest_reg f.t r (value f x y cin)).behaves_setCarry_bind _ _ _ _).mpr
    (Interp.behaves_pure _ _)

end Laws

end Addc

end Instructions

end PTX
