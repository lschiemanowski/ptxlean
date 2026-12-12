module

public import PTXLean.Instructions.Video

/-!
# `vshl`, `vshr` (9.7.20.1.2)

```
vop.dtype.atype.u32{.sat}.mode       d, a{.asel}, b{.bsel};
vop.dtype.atype.u32{.sat}.mode.op2   d, a{.asel}, b{.bsel}, c;
vop.dtype.atype.u32{.sat}.mode  d.dsel, a{.asel}, b{.bsel}, c;

 vop   = { vshl, vshr };
.dtype = .atype = { .u32, .s32 };
.mode  = { .clamp, .wrap };
.dsel  = .asel  = .bsel  = { .b0, .b1, .b2, .b3, .h0, .h1 };
.op2   = { .add, .min, .max };
```

```
ta = partSelectSignExtend( a,atype, asel );
tb = partSelectSignExtend( b, .u32, bsel );
if ( mode == .clamp  && tb > 32 )  tb = 32;
if ( mode == .wrap )                       tb = tb & 0x1f;
switch ( vop ){
   case vshl:  tmp = ta << tb;
   case vshr:  tmp = ta >> tb;
}
tmp = optSaturate( tmp, sat, isSigned(dtype), dsel );
d = optSecondaryOp( op2, tmp, c );  // optional secondary operation
d = optMerge( dsel, tmp, c );       // optional merge with c operand
```

What the two share with the other scalar video instructions (the extension of `a`,
`optSaturate`, `optSecOp`, the operands, the refusal of the data merge without its selector,
the feature) is in `Instructions/Video.lean`, with the sentence each rests on, and is used
as it is. What only the shifts have is here: the modifiers (`.btype` is `.u32`, and `.mode`
comes after `.sat`), the shift amount (`amount`), the shift, and where the section gives no
value because of the width of `tmp` (`wide`).

| Form | | Checked |
|---|---|---|
| `vop.dtype.atype.u32{.sat}.mode d, a, b`, each `vop`, each pair of `.dtype` and `.atype`, `.clamp` and `.wrap`, with and without `.sat` | defined: `a` extended by `.atype`, `b` zero-extended, the shift amount by the mode, the shift on the number, with `.sat` the clamp to the range of `.dtype`, the low 32 bits (`valueOf`) | the device: the probe for each of the 32 forms; random programs (the counts of the gate show each instruction, each `.dtype`, each mode, `.sat`) |
| the same with `.add`, `.min` or `.max` and `c` | defined: then the secondary operation with `c` extended by `.dtype` | the device: the probe for each of the 96 forms; random programs (the counts of the gate show each secondary operation) |
| `.min` or `.max` without `.sat` where `tmp` is outside 33 bits; `.sat` where `tmp` is outside the 34 bits of `.s34` (only `vshl` reaches either) | **no meaning in the model**, because the section gives no value (below): the program stops as `unsupported` at run time (`opens`, `behaves_exec_open`, `openReason`) | the probe: those of its cases are not compared with a value of the section; each side of the bounds is a case of `BOUNDARY` |
| `.min` or `.max` with `.dtype = .u32`, where the section gives a value and the device another | **no meaning in the model**: the program stops as `unsupported` at run time (`outsideOf`, `behaves_exec_outside`; `docs/deviations.md`, D43) | the probe: in each of its cases the device gives what `deviceOf` says, so the model stops in those of its cases where the device differs, and in no other; the conditions are sampled by the grid and `BOUNDARY`, not covered |
| an operand with a selector, `a.asel`, `b.bsel`, `d.dsel` (the data merge) | **outside this version**: cannot be written in the model's syntax, which has no place for a selector on an operand (`docs/coverage.md`, 5a), so no such instruction reaches the decoder | `ptxas`: the probe asks it for the selector of the section's example and three more (taken), `.dsel` with a secondary operation and without `c`, and `.b4` (refused) |
| four operands without a secondary operation and without a selector on `d` | invalid, where `ptxas` takes it: the section has four operands without `.op2` only as `d.dsel, a, b, c` (`Video.mergeInvalid`; `STRICTER`) | `ptxas` |
| `.btype` other than `.u32`; no mode, two modes, the mode before `.sat` or the types; `.sat` twice; the secondary operation before the mode; a constant as a source; a register of `.f16x2`; the name of a device function or of the kernel; `g+4` as `c` | invalid; where `ptxas` takes one, it is marked `STRICTER` with the sentence of the section (`units/9.7.20.1.2.marks`) | `ptxas` (`scripts/probes/instructions.sh`) |
| a component of a vector register as any operand | invalid: `ptxas` takes none in the scalar video instructions, where the text says 32-bit registers; the decoder follows `ptxas` (`Video.wholeRegister`) | `ptxas` |

**What the text says, and what the model takes.**

* *The shift amount.* "Shift a left by unsigned amount in b": `b` is of `.u32` in the syntax
  (`vop.dtype.atype.u32`), and `tb = partSelectSignExtend( b, .u32, bsel )` zero-extends it,
  so `b` is a number from 0 to `2^32 - 1` whatever its register's type.
* *`.clamp` and `.wrap`.* `if ( mode == .clamp && tb > 32 ) tb = 32`: with `.clamp` an amount
  of 32 or more shifts by 32, so `vshl` of a nonzero `a` by 32 or more gives the number
  `a * 2^32`, whose low 32 bits are 0, and `vshr` by 32 or more gives 0 for `.atype = .u32`
  and 0 or -1 (the sign of `a`) for `.s32`. `if ( mode == .wrap ) tb = tb & 0x1f`: with
  `.wrap` the amount is taken modulo 32 (32 shifts by 0, 33 by 1, 255 by 31, 256 by 0, all
  ones by 31), for both instructions and both types (`amount`).
* *The shift.* `vshl`: `ta << tb`, "Left shift fills with zero": the number `ta * 2^tb`.
  `vshr`: `ta >> tb`, "Signed shift fills with the sign bit, unsigned shift fills with zero":
  `ta` is signed exactly when `.atype` is (`partSelectSignExtend`), so `floor(ta / 2^tb)`
  (`raw`; the integer division of Lean rounds toward minus infinity for a positive divisor).
* *`.sat`.* "Optionally clamp the result to the range of the destination type": the shifted
  number `tmp` is clamped to the range of `.dtype` (`Video.saturate`) before the secondary
  operation, whose result is not clamped again, as for `vadd`.
* *The secondary operation* gets that `tmp` (clamped or not) and `c` extended by `.dtype`
  ("The sign of the third operand is based on dtype"); `.min` and `.max` compare the signed
  numbers of the pseudocode (`Video.secondary`).
* *The widths* (`openOf`). 9.7.20.1 says "The primary operation is then performed to produce
  an .s34 intermediate result", and `optSaturate` takes `.s34 tmp`. A left shift of a
  33-bit value by up to 32 places does not fit in 34 bits: `vshl.u32.u32.u32.sat.clamp` of
  4 by 31 is `2^33`. The text does not say how such a value becomes a `.s34` (cut to its low
  34 bits, or another way), and where the clamp or a comparison sees the bits above the low
  32, the readings differ: so with `.sat` and `tmp` outside the 34 bits (below `-2^33` or
  above `2^33 - 1`) the section gives no value, and the model has none, whatever the device
  gives (`wide`; also where two readings agree, as `Video.openWidth` has it at 33 bits). With
  `.min` and `.max` and without `.sat` the bound of 33 bits of `Video.openWidth` holds, as for
  `vadd`, and is the tighter one. Without `.sat` and with no secondary operation or `.add`
  only the low 32 bits of `tmp` are used, which a `tmp` taken whole and one cut to 34 or 33
  bits give alike: defined. `vshr` never leaves 33 bits.

**Where the text and the pseudocode differ.** The description says nothing of an amount of
32 or more; the pseudocode does (`tb > 32`), and the model follows it. The description
calls the amount "unsigned", and the pseudocode extends `b` as `.u32`: they agree. The
syntax writes `.sat` before `.mode`, and the text no other order: the decoder takes that
order only.

**Where the device differs** (`docs/deviations.md`, D43: the behaviour of D39 (B), on these
instructions, and not that of D39 (A)). `deviceOf` is a rule that fits every case of the
probe, at `-O0` and `-O3`; it is inferred from the values the device gave, not read from
code, and says nothing of how the device computes: `tmp` the shift in 64 bits (the low 64
bits of the number, signed); with `.sat`, the low 34 bits of it, signed, clamped to the
range of `.dtype`, and then the low 32 bits of that sign-extended; `c` extended by `.dtype`;
`.add` the sum, `.min` and `.max` a comparison of 64 bits, unsigned with `.u32` and signed
with `.s32`; the low 32 bits. Where the section gives a value and `deviceOf` another, the
model has no meaning, and only there (`outsideOf`): with `.dtype = .u32` and `.min` or
`.max`, the results are as if

* without `.sat`, a negative `tmp` (`.atype = .s32`) were above every `c`, where `c` is not
  its low 32 bits (`vshr.u32.s32.u32.clamp.min` of -1, 0 and 5 gives 5, the section
  `0xffffffff`);
* with `.sat`, a clamped `tmp` from `2^31` to `U32_MAX - 1` were above every `c`, where `c`
  is above it (`vshl.u32.u32.u32.sat.clamp.min` of `0x80000000`, 0 and `0xc0000000` gives
  `0xc0000000`, the section `0x80000000`); at `U32_MAX` the two agree.

`.sat` with `.dtype = .u32` clamps as the section says, unlike D39 (A): in the probe, every
case with an exact `tmp` above `U32_MAX` within 34 bits (111) and with a negative one (588)
gives the section's result (`vshl.u32.u32.u32.sat.clamp` of 1 by 32 and of 3 by 31 give
`0xffffffff`). With `.dtype = .s32`, with no secondary operation and with `.add`, the device
gives the section's result wherever the section gives one.

**What the probe ran.** `scripts/probes/vshl.py`, on an RTX 5090 with the module assembled by
`ptxas -O0`, checks the device against the section as read in Python, not against the model:
for each of the 128 forms every pair of eight values as `a` (zero, one, the edges of `.s32`
and `.u32`, and one more) and ten shift amounts as `b` (0, 1, 31, 32, 33, 63, 64, 255, 256
and all ones), with `c` one of eleven values in turn, and eight random cases; registers of
`.s32` and `.b32` in each place; a guard that holds and one that does not; the destination
the same register as `a`, as `b` and as `c`; one register as all operands; the two examples
of the section, the second without its selector; and the cases of `BOUNDARY`, on each side
of each edge (41). 11,989 cases. The device gives what `deviceOf` says in each. In 2,013 the
section gives no value, and the device is not compared with one. Of the other 9,976 the
device gives the section's result in the 9,674 the model defines, and differs in the 302
where the model stops (D43). With the optimizer on (`-O3`) the same.
`scripts/probes/vshl-vectors.py` runs the cases at `-O0` and writes
`Tests/Instructions/VshlVectors.lean`: for each distinct case in which the instruction is
executed (the cases of `BOUNDARY` among them), the sources and the device's result where the
model defines it (9,210 rows, checked against `valueOf`, `openOf` and `outsideOf`), the
sources where the section gives no value (1,909 rows, checked against `openOf`), and those
where the device differs (302 rows, checked against `outsideOf`).
`Tests/Instructions/Vshl.lean` has examples chosen by hand, and checks `openOf` and
`outsideOf` on the cases of `BOUNDARY`. Random programs are those of `lake exe instrfuzz`
(`Harness/InstrFuzz.lean`, `genVshl`); where the model can stop, `a` and `b` are masked just
before the instruction, so that the random programs run the defined part of those forms only.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model; the random programs have guarded instructions, and a program that contains one ends
in the same state in the model and on the device.

**Versions and targets.** "Introduced in PTX ISA version 2.0", "vshl, vshr require sm_20 or
higher": a form names `Video.feature`, which `Instructions/Features.lean` gives from PTX 2.0
on `sm_20` and higher. The `ptxas` at hand takes no target below `sm_75`: the probe asks it
for two forms of each instruction under PTX 7.0 to 9.2 on targets from `sm_75` to `sm_121a`.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Vshl

open Video (SecOp ext saturate secondary result)

/-- `vop = { vshl, vshr }`. -/
inductive Op where
  | vshl
  | vshr
deriving DecidableEq, Repr

/-- The instruction by its opcode. -/
def Op.ofName? : String → Option Op
  | "vshl" => some .vshl
  | "vshr" => some .vshr
  | _      => none

/-- The opcodes of the section. -/
def claims (i : LInstr) : Bool := (Op.ofName? i.opcode).isSome

/-- `.mode = { .clamp, .wrap }`. -/
inductive Mode where
  | clamp
  | wrap
deriving DecidableEq, Repr

/-- A mode by its name. -/
def Mode.ofName? : String → Option Mode
  | "clamp" => some .clamp
  | "wrap"  => some .wrap
  | _       => none

/-- The message for modifiers after the types that are not the syntax. -/
def modsReason (opcode : String) : String :=
  opcode ++ ": after the types, .sat, then .clamp or .wrap, then .add, .min or .max"

/-- The mode, and the secondary operation if there is one, from the modifiers after the
types and `.sat`. -/
def modeSec (opcode : String) (m : String) (s : Option String) :
    Except DecodeError (Mode × Option SecOp) :=
  match Mode.ofName? m, s with
  | some md, none => .ok (md, none)
  | some md, some s =>
    match SecOp.ofName? s with
    | some op => .ok (md, some op)
    | none    => invalid (modsReason opcode)
  | none, _ => invalid (modsReason opcode)

/-- The modifiers of `vshl` and `vshr`: `.dtype.atype.u32{.sat}.mode{.op2}`, in this order.
`.dtype` and `.atype` each `.u32` or `.s32` (`Video.types`), the type of `b` `.u32`, whether
there is `.sat`, the mode, and the secondary operation. -/
def mods (opcode : String) (ms : List String) :
    Except DecodeError (DataType × DataType × Bool × Mode × Option SecOp) :=
  match ms with
  | dn :: an :: bn :: rest =>
    match DataType.ofName? dn, DataType.ofName? an, DataType.ofName? bn with
    | some dt, some ta, some tb =>
      if !(Video.types.contains dt && Video.types.contains ta) then
        invalid (opcode ++ ": .dtype and .atype are each .u32 or .s32")
      else if tb != .u32 then
        invalid (opcode ++ ": the third type, of b, is .u32")
      else
        let ok (sat : Bool) (r : Except DecodeError (Mode × Option SecOp)) :=
          r.map fun (md, op) => (dt, ta, sat, md, op)
        match rest with
        | ["sat", m]    => ok true (modeSec opcode m none)
        | [m]           => ok false (modeSec opcode m none)
        | ["sat", m, s] => ok true (modeSec opcode m (some s))
        | [m, s]        => ok false (modeSec opcode m (some s))
        | _             => invalid (modsReason opcode)
    | _, _, _ => invalid (opcode ++ ": three types, .dtype, .atype and .u32, come first")
  | _ => invalid (opcode ++ ": three types, .dtype, .atype and .u32, come first")

/-- `vop.dtype.atype.u32{.sat}.mode{.op2} d, a, b{, c}`: the operation, the two types,
`.sat`, the mode, and the secondary operation with its operand `c`. -/
structure Form where
  op   : Op
  dt   : DataType
  ta   : DataType
  sat  : Bool
  mode : Mode
  sec  : Option (SecOp × LAtom)
  dst  : LAtom
  a    : LAtom
  b    : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with their types; `b` with `.u32`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.dt f.dst && Sem.canRead f.ta f.a && Sem.canRead .u32 f.b &&
    f.sec.all fun (_, c) => Sem.canRead f.dt c

/-- Which form an instruction is: the modifiers in the order of the syntax (`mods`), and
three operands, or four with a secondary operation (`Video.operands`, with `b` of `.u32`).
Four operands without one are the data merge without its selector on `d`, which is not in
the syntax: invalid, after its operands are checked (`Video.mergeInvalid`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  match Op.ofName? i.opcode with
  | none => invalid "not vshl or vshr"
  | some op =>
    (mods i.opcode i.mods).bind fun (dt, ta, sat, mode, sec) =>
      match i.operands.mapM atom?, sec with
      | some [dst, a, b], none =>
        (Video.operands i.opcode dt ta .u32 dst a b none).bind fun _ =>
          .ok ⟨op, dt, ta, sat, mode, none, dst, a, b⟩
      | some [dst, a, b, c], some s =>
        (Video.operands i.opcode dt ta .u32 dst a b (some c)).bind fun _ =>
          .ok ⟨op, dt, ta, sat, mode, some (s, c), dst, a, b⟩
      | some [dst, a, b, c], none =>
        (Video.operands i.opcode dt ta .u32 dst a b (some c)).bind fun _ =>
          Video.mergeInvalid i.opcode
      | _, none => invalid (i.opcode ++ ": three registers, d, a and b, are expected")
      | _, some _ =>
        invalid (i.opcode ++ ": with .add, .min or .max four registers, d, a, b and c, are expected")

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: the scalar video instructions
(`Video.feature`). -/
def features (_ : Form) : List Feature := [Video.feature]

/-- The shift amount `tb`: `b` zero-extended (`partSelectSignExtend( b, .u32, bsel )`); with
`.clamp` at most 32 (`if ( mode == .clamp && tb > 32 ) tb = 32`), with `.wrap` modulo 32
(`tb = tb & 0x1f`). -/
def amount (mode : Mode) (y : BitVec DataType.u32.width) : Nat :=
  match mode with
  | .clamp => Nat.min y.toNat 32
  | .wrap  => y.toNat % 32

/-- The intermediate result before the saturation, as a number: `ta << tb`, `ta * 2^tb`, for
`vshl`, and `ta >> tb`, `floor(ta / 2^tb)`, for `vshr`, with `ta` the number `a` is by
`.atype`. -/
def raw (op : Op) (ta : DataType) (mode : Mode) (x : BitVec ta.width)
    (y : BitVec DataType.u32.width) : Int :=
  match op with
  | .vshl => ext ta x * ((2 ^ amount mode y : Nat) : Int)
  | .vshr => ext ta x / ((2 ^ amount mode y : Nat) : Int)

/-- With `.sat`, a `tmp` outside the 34 bits of `.s34`, below `-2^33` or above `2^33 - 1`:
the section says the primary operation produces a `.s34` result and does not say how a
value that does not fit becomes one, and the clamp sees the bits above the low 32. -/
def wide (sat : Bool) (tmp : Int) : Bool :=
  sat && !(decide (-(2 ^ 33 : Int) ≤ tmp) && decide (tmp ≤ (2 ^ 33 : Int) - 1))

/-- **Where the text gives no value**: `.min` or `.max` without `.sat` and `tmp` outside 33
bits (`Video.openWidth`), or `.sat` and `tmp` outside 34 bits (`wide`). -/
def openOf (op : Op) (ta : DataType) (sat : Bool) (mode : Mode) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec DataType.u32.width) : Bool :=
  Video.openWidth sat sec (raw op ta mode x y) || wide sat (raw op ta mode x y)

/-- Why a program stops where `openOf` holds. -/
def openReason : String :=
  "vshl, vshr: .min or .max without .sat where tmp is outside 33 bits, or .sat where tmp " ++
    "is outside 34 bits: the section passes a wider value through a narrower type without " ++
    "saying how (9.7.20.1)"

/-- **The result** of `op.dt.ta.u32{.sat}.mode{.sec}`: `tmp = optSaturate(tmp, sat,
isSigned(dtype))`, then the secondary operation with `c` extended by `.dtype`, and the low
32 bits. Without a secondary operation `z` is not used. -/
def valueOf (op : Op) (dt ta : DataType) (sat : Bool) (mode : Mode) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec DataType.u32.width) (z : BitVec dt.width) :
    BitVec dt.width :=
  result dt (secondary sec (saturate sat dt (raw op ta mode x y)) (ext dt z))

/-- **A rule for what the device gives** (`docs/deviations.md`, D43): it fits every case of
`scripts/probes/vshl.py`, is inferred from the values, not read from code, and says nothing
of how the device computes: `tmp` the shift in 64 bits, signed; with `.sat` its low 34 bits, signed,
clamped to the range of `.dtype`, and the low 32 bits of that sign-extended; `c` extended by
`.dtype`; `.add` the sum, and `.min` and `.max` a comparison of 64 bits, unsigned with
`.u32` (a negative value is above every `c`: `Int.emod` by `2^64`) and signed with `.s32`;
the low 32 bits. This is not the model of the instruction (`valueOf` is): it says where the
model has no meaning (`outsideOf`). -/
def deviceOf (op : Op) (dt ta : DataType) (sat : Bool) (mode : Mode) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec DataType.u32.width) (z : BitVec dt.width) :
    BitVec dt.width :=
  let t64 := (BitVec.ofInt 64 (raw op ta mode x y)).toInt
  let t := if sat then (BitVec.ofInt 32 (Video.clamp dt (BitVec.ofInt 34 t64).toInt)).toInt
    else t64
  let c := ext dt z
  let key (v : Int) : Int := if dt.elem.isSignedInt then v else v % (2 ^ 64 : Nat)
  result dt <|
    match sec with
    | some .add => t + c
    | some .min => if key c < key t then c else t
    | some .max => if key t < key c then c else t
    | none      => t

/-- **Where the model has no meaning** (`docs/deviations.md`, D43): exactly where the section
gives a value and the device another, `deviceOf` and `valueOf`. That is, with `.dtype =
.u32` and `.min` or `.max`: without `.sat`, a negative `tmp` where `c` is not its low 32
bits; with `.sat`, a clamped `tmp` from `2^31` to `U32_MAX - 1` where `c` is above it. -/
def outsideOf (op : Op) (dt ta : DataType) (sat : Bool) (mode : Mode) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec DataType.u32.width) (z : BitVec dt.width) : Bool :=
  !openOf op ta sat mode sec x y &&
    deviceOf op dt ta sat mode sec x y z != valueOf op dt ta sat mode sec x y z

/-- The result of the form. -/
def value (f : Form) (x : BitVec f.ta.width) (y : BitVec DataType.u32.width)
    (z : BitVec f.dt.width) : BitVec f.dt.width :=
  valueOf f.op f.dt f.ta f.sat f.mode (f.sec.map (·.1)) x y z

/-- Where the section gives no value for the form (`openOf`). -/
def opens (f : Form) (x : BitVec f.ta.width) (y : BitVec DataType.u32.width) : Bool :=
  openOf f.op f.ta f.sat f.mode (f.sec.map (·.1)) x y

/-- Where the device differs from the section for the form (`outsideOf`). -/
def outside (f : Form) (x : BitVec f.ta.width) (y : BitVec DataType.u32.width)
    (z : BitVec f.dt.width) : Bool :=
  outsideOf f.op f.dt f.ta f.sat f.mode (f.sec.map (·.1)) x y z

/-- Why a program stops where `outside` holds. -/
def outsideReason : String :=
  "vshl, vshr: a result the device does not give as the section says " ++
    "(docs/deviations.md, D43)"

/-- `c`, where there is a secondary operation; nothing is read otherwise. -/
def readC (f : Form) : Prog Eff (BitVec f.dt.width) :=
  match f.sec with
  | some (_, c) => Sem.read f.dt c
  | none        => .pure 0

/-- The program: `a`, `b` and `c` are read, and the destination is written with the
result, where the section gives a value and the device gives it; elsewhere the model has no
meaning for the instruction: where the section gives none (`opens`, `openReason`), and where
the device differs (`outside`, D43). -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.ta f.a
  let y ← Sem.read .u32 f.b
  let z ← readC f
  if opens f x y then Sem.unsupported openReason
  else if outside f x y z then Sem.unsupported outsideReason
  else do
    Sem.write f.dt f.dst (value f x y z)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- Without a secondary operation, `c` is not read: `readC` gives 0 and changes nothing. -/
theorem readC_none {d : Decls} {id : ThreadId} {s : Exec} (f : Form) (hs : f.sec = none) :
    Interp.Behaves d id (readC f) s (.ok (0, s)) := by
  unfold readC; rw [hs]; exact Interp.behaves_pure _ _

/-- With a secondary operation, `readC` reads `c`. -/
theorem readC_some {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {op : SecOp} {c : LAtom}
    {z : BitVec f.dt.width} (hs : f.sec = some (op, c)) (hc : Interp.Reads d id f.dt c s z) :
    Interp.Behaves d id (readC f) s (.ok (z, s)) := by
  unfold readC; rw [hs]; exact hc.behaves

/-- **What the instructions do.** If `a` reads as `x`, `b` as `y`, and `c` as `z` (`readC`:
`readC_none` without a secondary operation, with `z` = 0, and `readC_some` with one), the
section gives a value (`opens` does not hold), the device gives it (`outside` does not hold),
and the destination can be written, the program has one behaviour: the destination is set to
`value`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.ta.width} {y : BitVec DataType.u32.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id .u32 f.b s y)
    (hc : Interp.Behaves d id (readC f) s (.ok (z, s))) (ho : opens f x y = false)
    (hin : outside f x y z = false) (hw : Interp.Writes d id f.dt f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dt f.dst (value f x y z) s)) := by
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read .u32 f.b).bind fun y =>
    (readC f).bind fun z => if opens f x y then Sem.unsupported openReason
    else if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, Interp.behaves_bind_of_ok hc]
  simp only [ho, hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **Where the section gives no value, the model has none**: if the sources read as `x`,
`y` and `z` and `opens` holds, the program stops as unsupported, with `openReason`, and
changes nothing. -/
theorem behaves_exec_open {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.ta.width} {y : BitVec DataType.u32.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id .u32 f.b s y)
    (hc : Interp.Behaves d id (readC f) s (.ok (z, s))) (ho : opens f x y = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported openReason)) := by
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read .u32 f.b).bind fun y =>
    (readC f).bind fun z => if opens f x y then Sem.unsupported openReason
    else if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, Interp.behaves_bind_of_ok hc]
  simp only [ho, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- **Where the device differs, the model has no meaning** (D43): if the sources read as
`x`, `y` and `z`, the section gives a value, and `outside` holds, the program stops as
unsupported, with `outsideReason`, and changes nothing. -/
theorem behaves_exec_outside {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.ta.width} {y : BitVec DataType.u32.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id .u32 f.b s y)
    (hc : Interp.Behaves d id (readC f) s (.ok (z, s))) (ho : opens f x y = false)
    (hout : outside f x y z = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported outsideReason)) := by
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read .u32 f.b).bind fun y =>
    (readC f).bind fun z => if opens f x y then Sem.unsupported openReason
    else if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, Interp.behaves_bind_of_ok hc]
  simp only [ho, hout, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

end Vshl

end Instructions

end PTX
