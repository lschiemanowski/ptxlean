module

public import PTXLean.Instructions.Video

/-!
# `vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax` (9.7.20.1.1)

```
vop.dtype.atype.btype{.sat}       d, a{.asel}, b{.bsel};
vop.dtype.atype.btype{.sat}.op2   d, a{.asel}, b{.bsel}, c;
vop.dtype.atype.btype{.sat}  d.dsel, a{.asel}, b{.bsel}, c;

 vop   = { vadd, vsub, vabsdiff, vmin, vmax };
.dtype = .atype = .btype = { .u32, .s32 };
.dsel  = .asel  = .bsel  = { .b0, .b1, .b2, .b3, .h0, .h1 };
.op2   = { .add, .min, .max };
```

```
ta = partSelectSignExtend( a, atype, asel );
tb = partSelectSignExtend( b, btype, bsel );
switch ( vop ) {
    case vadd:     tmp = ta + tb;
    case vsub:     tmp = ta - tb;
    case vabsdiff: tmp = | ta - tb |;
    case vmin:     tmp = MIN( ta, tb );
    case vmax:     tmp = MAX( ta, tb );
}
tmp = optSaturate( tmp, sat, isSigned(dtype), dsel );
d = optSecondaryOp( op2, tmp, c );  // optional secondary operation
d = optMerge( dsel, tmp, c );       // optional merge with c operand
```

What the five share with the other scalar video instructions (the types and the order of
the modifiers, `partSelectSignExtend` without a selector, `optSaturate`, `optSecOp`, the
operands, the feature) is in `Instructions/Video.lean`, with the sentence each rests on.

| Form | | Checked |
|---|---|---|
| `vop.dtype.atype.btype d, a, b` and `vop.dtype.atype.btype.sat d, a, b`, each `vop` and each of the eight triples of types | defined: `a` and `b` extended by their types, the primary operation on the numbers, with `.sat` the clamp to the range of `.dtype`, the low 32 bits (`valueOf`) | the device: the probe for each of the 80 forms; random programs (the counts of the gate show each instruction, each `.dtype` and `.sat`) |
| the same with `.add`, `.min` or `.max` and `c` (`.sat` or not) | defined: then the secondary operation with `c` extended by `.dtype` | the device: the probe for each of the 240 forms; random programs (the counts of the gate show each secondary operation, with and without `.sat`) |
| `.min` or `.max` without `.sat`, where `tmp` is outside 33 bits (below `-2^32` or above `2^32 - 1`) | **no meaning in the model**, because the section gives no value (below): the program stops as `unsupported` at run time (`opens`, `behaves_exec_open`, `Video.openReason`) | the probe: those of its cases are not compared with a value of the section; each side of both bounds is a case |
| where the section gives a value and the device another (below) | **no meaning in the model**: the program stops as `unsupported` at run time (`outsideOf`, `behaves_exec_outside`; `docs/deviations.md`, D39) | the probe: in each of its cases the device gives what `deviceOf` says, so the model stops in those of its cases where the device differs, and in no other; the conditions are sampled by the grid and `BOUNDARY`, not covered |
| an operand with a selector, `a.asel`, `b.bsel`, `d.dsel` (the data merge) | **outside this version**: cannot be written in the model's syntax, which has no place for a selector on an operand (`docs/coverage.md`, 5a), so no such instruction reaches the decoder | `ptxas`: the probe asks it for the selectors of the section's examples (taken), `.dsel` with a secondary operation and without `c`, `.b4` and `.b7654` (refused) |
| four operands without a secondary operation and without a selector on `d` | invalid, where `ptxas` takes it: the section has four operands without `.op2` only as `d.dsel, a, b, c` (`Video.mergeInvalid`; `STRICTER`) | `ptxas` |
| `.sat` or the secondary operation before or between the types, `.add.sat`, `.sat` twice; a constant as a source; a register of `.f16x2`; the name of a device function or of the kernel; a variable with an offset (`g+4`) as `c` | invalid, where `ptxas` takes them: the section writes `vop.dtype.atype.btype{.sat}.op2`, "The source and destination operands are all 32-bit registers" (9.7.20.1), and 5.2.1 makes no `.f16x2` register compatible with an integer type (`STRICTER`). `g+4` as `a` or `b` `ptxas` refuses, with a parse error in the code it makes for the instruction ("ptxas <builtin>") | `ptxas` (`scripts/probes/instructions.sh`) |
| a component of a vector register as any operand | invalid: `ptxas` takes none in these instructions ("Arguments mismatch for instruction 'mov'"), where the text says 32-bit registers; the decoder follows `ptxas`, which is narrower than the text (`docs/deviations.md`, section 4) | `ptxas` |
| two or four types, a type other than `.u32` and `.s32`, two secondary operations, `.lo`, `.ftz`, `.b0` as a modifier, a secondary operation with three operands, two or five operands, the bit bucket, a special register, `!p`, an address, the name of a variable | invalid; `ptxas` agrees | `ptxas` |

**What the text leaves open, and what the model takes.**

* *The widths.* The pseudocode has `tmp` of 34 bits (`.s34`), `optSaturate` returning
  `.s33`, `optSecOp` taking `.s33`, and says nothing of a value that does not fit. The model
  takes the numbers as they are (`Video.saturate`, `Video.secondary` over `Int`) and writes
  the low 32 bits. With no secondary operation and with `.add` a `tmp` taken whole and one
  cut to 33 bits give the same low 32 bits, and with `.sat` the clamp makes `tmp` fit. With
  `.min` and `.max` and without `.sat`, where `tmp` is outside 33 bits, the section has no
  rule for the passage and gives no value: the model has none, whatever the device gives
  (`Video.openWidth`), also where two readings happen to agree (`vadd.u32.u32.u32.min` of
  `0xffffffff`, 1 and 0 gives 0 whole and cut, and on the device). `vabsdiff.s32.u32.s32.min` of `0xffffffff`, `0x80000000` and
  `0x7ffffff0` (`tmp` = `0x17fffffff`) is such a case: the whole number gives `0x7ffffff0`,
  33 bits `0x7fffffff`; the device gives `0x7ffffff0`, which is not compared. Within 33 bits
  the value is the section's.
* *The secondary operation with `.sat`.* "Optionally clamp the result to the range of the
  destination type. Optionally perform one of the following: apply a second operation...",
  and the block saturates first and applies the secondary operation to the saturated
  `tmp`, whose result is not clamped again. The model does that. The device does the same:
  `vadd.s32.s32.s32.sat.add` of `0x7fffffff`, `1` and `1` gives `0x80000000` (the probe has
  every pair of its eight values in each of the 120 forms with `.sat` and a secondary
  operation).
* *The sign of `c`*: "The sign of the third operand is based on dtype": `c` is extended by
  `.dtype`, as `a` by `.atype`.
* *The sign of the intermediate result.* 9.7.20.1 says "The sign of the intermediate result
  depends on dtype", and the pseudocode compares `.s33` values in `optSecOp`. The model reads
  the sentence as about the clamp (`isSigned(dtype)` in `optSaturate`) and the extension of
  `c`, and compares the signed numbers of the pseudocode: `vsub.u32.s32.u32.min` of
  `0x80000000`, 1 and `0x80000000` gives `0x7fffffff` (`tmp` = `-2^31 - 1` below `c` =
  `2^31`), as the device does; an unsigned comparison of the 33-bit value would give
  `0x80000000`.

**Where the device differs** (`docs/deviations.md`, D39). The code `ptxas -O0` makes for
these instructions, as read by hand from `cuobjdump -sass` (the listing is not saved, and
nothing checks it), computes `tmp` exactly in 64 bits, and then: with
`.sat` and `.u32` it sets a negative `tmp` to 0 and has no upper bound; for `vadd` and `vsub`
it sign-extends the low 32 bits of `tmp` before the secondary operation; and it compares for
`.min` and `.max` in 64 bits, unsigned with `.u32`, so that a negative value is above every
`c`. `deviceOf` is that reading; what is checked is `deviceOf` against the device, which the
probe finds giving it in every one of its cases, at `-O0` and `-O3`. Where the section gives a value (all but the cases of `Video.openWidth`)
and `deviceOf` differs from it, the model has no meaning, and only there (`outsideOf`,
`behaves_exec_outside`): the program stops as `unsupported`. Two parts:

* (A) *`.sat` with `.dtype = .u32` and a `tmp` above `U32_MAX`*: not clamped, the low 32
  bits are written. `vadd.u32.u32.u32.sat` of `0x7fffffff` and `0x80000000` gives
  `0xffffffff` as the section does; of `0x80000000` and `0x80000000` it gives 0, where the
  section gives `0xffffffff`. A negative `tmp` is clamped to 0, and with `.s32` both bounds
  are as the section says. With no secondary operation and with `.add` every such `tmp`
  deviates; with `.min` and `.max` not where the comparison picks `c` either way.
* (B) *`.min` and `.max`, with `tmp` within 33 bits*, for `vadd`, `vsub`, `vmin` and `vmax`
  (`vabsdiff` gives the section's result there): with `.s32`, `vadd` and `vsub` where `tmp` is outside
  the range of `.s32` and its low 32 bits, read as `.s32`, fall on the other side of `c`
  (`vadd.s32.s32.s32.min` of `0x7fffffff`, `1` and `0` gives `0x80000000`, the section 0);
  with `.u32`, `vmin` and `vmax` where `tmp` is negative and `c` is not its low 32 bits
  (`vmin.u32.s32.s32.min` of -1, 0 and 5 gives 5, the section `0xffffffff`), and `vadd` and
  `vsub` where `tmp` is from `2^31` to `U32_MAX` and below `c`
  (`vadd.u32.u32.u32.min` of `0x80000000`, 0 and `0x80000001` gives `0x80000001`, the
  section `0x80000000`), or `tmp` is negative and the device, which compares its low 32
  bits (from `2^31` on as above every `c`), picks the other operand than the section, where
  the two differ (`vsub.u32.u32.u32.max` of 0, 1 and 5 gives `0xffffffff`, the section 5).

The probe has cases on each side of each of these edges and of the bounds of 33 bits
(`BOUNDARY`), and `Tests/Instructions/Vadd.lean` checks `outsideOf` and `openOf` on each.

**What the probe ran.** `scripts/probes/vadd.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, checks the device against the section as read in Python, not against the
model: for each of the 320 forms every pair of eight values as `a` and `b` (zero, one, the
edges of `.s32` and `.u32`, and one more) with `c` one of eleven values in turn, and eight
random cases; registers of `.s32` and `.b32` in each place; a guard that holds and one that
does not; the destination the same register as `a`, as `b` and as `c`; one register as all
operands; the example of the section without its selectors; and the 53 cases of `BOUNDARY`.
23,950 cases. The device gives what `deviceOf` says in each. In 344 the section gives no
value (`.min` or `.max` without `.sat`, `tmp` outside 33 bits), and the device is not
compared with one. Of the other 23,606 the device gives the section's result in the 22,382
the model defines, and differs in the 1,224 where the model stops (D39). With the optimizer
on (`-O3`) the same. `scripts/probes/vadd-vectors.py` runs the cases at `-O0` and writes
`Tests/Instructions/VaddVectors.lean`: for each distinct case in which the instruction is
executed, the sources and the device's result where the model defines it (21,702 rows,
checked against `valueOf`, `openOf` and `outsideOf`), the sources where the section gives no
value (344 rows, checked against `openOf`), and those where the device differs (1,194 rows,
checked against `outsideOf`). `Tests/Instructions/Vadd.lean` has examples chosen by hand.
Random programs are those of `lake exe instrfuzz` (`Harness/InstrFuzz.lean`, `genVadd`),
which picks each instruction, each triple of types, `.sat` and each secondary operation; the
gate counts the lines of each instruction, each `.dtype`, `.sat`, each secondary operation,
`.sat` with one, guards, `.s32` and `.b32` registers, and `c` as the destination, not each of
the 320 forms. Where the model can stop, `a` and `b` are masked just before the instruction,
so that the random programs run the defined part of those forms only.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model; the random programs have guarded instructions, and a program that contains one ends
in the same state in the model and on the device.

**Versions and targets.** "Introduced in PTX ISA version 2.0", "vadd, vsub, vabsdiff, vmin,
vmax require sm_20 or higher": a form names `Video.feature`, which
`Instructions/Features.lean` gives from PTX 2.0 on `sm_20` and higher. The `ptxas` at hand
takes no target below `sm_75`: the probe asks it for two forms of each instruction under PTX
7.0 to 9.2 on targets from `sm_75` to `sm_121a`, and it takes each.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Vadd

open Video (SecOp ext saturate secondary result inRange)

/-- `vop = { vadd, vsub, vabsdiff, vmin, vmax }`. -/
inductive Op where
  | vadd
  | vsub
  | vabsdiff
  | vmin
  | vmax
deriving DecidableEq, Repr

/-- The instruction by its opcode. -/
def Op.ofName? : String → Option Op
  | "vadd"     => some .vadd
  | "vsub"     => some .vsub
  | "vabsdiff" => some .vabsdiff
  | "vmin"     => some .vmin
  | "vmax"     => some .vmax
  | _          => none

/-- The opcodes of the section. -/
def claims (i : LInstr) : Bool := (Op.ofName? i.opcode).isSome

/-- The primary operation on the extended sources:
`vadd: tmp = ta + tb`, `vsub: tmp = ta - tb`, `vabsdiff: tmp = | ta - tb |`,
`vmin: tmp = MIN( ta, tb )`, `vmax: tmp = MAX( ta, tb )`. -/
def primary : Op → Int → Int → Int
  | .vadd,     a, b => a + b
  | .vsub,     a, b => a - b
  | .vabsdiff, a, b => ((a - b).natAbs : Int)
  | .vmin,     a, b => Min.min a b
  | .vmax,     a, b => Max.max a b

/-- `vop.dtype.atype.btype{.sat}{.op2} d, a, b{, c}`: the operation, the three types,
`.sat`, and the secondary operation with its operand `c`. -/
structure Form where
  op  : Op
  dt  : DataType
  ta  : DataType
  tb  : DataType
  sat : Bool
  sec : Option (SecOp × LAtom)
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with their types. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.dt f.dst && Sem.canRead f.ta f.a && Sem.canRead f.tb f.b &&
    f.sec.all fun (_, c) => Sem.canRead f.dt c

/-- Which form an instruction is: the modifiers in the order of the syntax
(`Video.mods`), and three operands, or four with a secondary operation. Four operands
without one are the data merge without its selector on `d`, which is not in the syntax:
invalid, after its operands are checked (`Video.mergeInvalid`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  match Op.ofName? i.opcode with
  | none => invalid "not vadd, vsub, vabsdiff, vmin or vmax"
  | some op =>
    (Video.mods i.opcode i.mods).bind fun (dt, ta, tb, sat, sec) =>
      match i.operands.mapM atom?, sec with
      | some [dst, a, b], none =>
        (Video.operands i.opcode dt ta tb dst a b none).bind fun _ =>
          .ok ⟨op, dt, ta, tb, sat, none, dst, a, b⟩
      | some [dst, a, b, c], some s =>
        (Video.operands i.opcode dt ta tb dst a b (some c)).bind fun _ =>
          .ok ⟨op, dt, ta, tb, sat, some (s, c), dst, a, b⟩
      | some [dst, a, b, c], none =>
        (Video.operands i.opcode dt ta tb dst a b (some c)).bind fun _ =>
          Video.mergeInvalid i.opcode
      | _, none => invalid (i.opcode ++ ": three registers, d, a and b, are expected")
      | _, some _ =>
        invalid (i.opcode ++ ": with .add, .min or .max four registers, d, a, b and c, are expected")

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: the scalar video instructions
(`Video.feature`). -/
def features (_ : Form) : List Feature := [Video.feature]

/-- The intermediate result before the saturation: the primary operation on `a` and `b`,
each extended by its type. -/
def raw (op : Op) (ta tb : DataType) (x : BitVec ta.width) (y : BitVec tb.width) : Int :=
  primary op (ext ta x) (ext tb y)

/-- **The result** of `op.dt.ta.tb{.sat}{.sec}`: `tmp = optSaturate(tmp, sat,
isSigned(dtype))`, then the secondary operation with `c` extended by `.dtype`, and the low
32 bits. Without a secondary operation `z` is not used. -/
def valueOf (op : Op) (dt ta tb : DataType) (sat : Bool) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec tb.width) (z : BitVec dt.width) : BitVec dt.width :=
  result dt (secondary sec (saturate sat dt (raw op ta tb x y)) (ext dt z))

/-- **What the device computes** (`docs/deviations.md`, D39), as the code `ptxas -O0` makes
for these instructions has it, read by hand from `cuobjdump -sass` (not saved, not checked),
and as `scripts/probes/vadd.py` finds the device giving it on every one of its cases: `tmp` the primary operation on the extended sources; with `.sat`
the device's saturation (`Video.deviceSaturate`: no upper bound with `.u32`); for `vadd` and
`vsub` the low 32 bits of `tmp` sign-extended; `c` extended by `.dtype`; `.add` the sum, and
`.min` and `.max` a comparison of 64 bits, unsigned with `.u32` (a negative value is above
every `c`: `Int.emod` by `2^64`) and signed with `.s32`; the low 32 bits. This is not the
model of the instruction (`valueOf` is): it says where the model has no meaning
(`outsideOf`). -/
def deviceOf (op : Op) (dt ta tb : DataType) (sat : Bool) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec tb.width) (z : BitVec dt.width) : BitVec dt.width :=
  let t1 := Video.deviceSaturate sat dt (raw op ta tb x y)
  let t := if op == .vadd || op == .vsub then (BitVec.ofInt dt.width t1).toInt else t1
  let c := ext dt z
  let key (v : Int) : Int := if dt.elem.isSignedInt then v else v % (2 ^ 64 : Nat)
  result dt <|
    match sec with
    | some .add => t + c
    | some .min => if key c < key t then c else t
    | some .max => if key t < key c then c else t
    | none      => t

/-- **Where the model has no meaning** (`docs/deviations.md`, D39): exactly where the device
gives another result than the section, `deviceOf` and `valueOf`. That is (A) `.sat` with
`.dtype = .u32` and `tmp` above `U32_MAX`, but where a secondary `.min` or `.max` gives the
same either way; and (B) with `.min` or `.max`, `vadd` and `vsub` where the low 32 bits of
`tmp`, read as `.s32`, and `tmp` fall on different sides of `c` (`.s32`), or with `.u32`
where `tmp` is from `2^31` to `U32_MAX` and below `c`, or where `tmp` is outside 0 to
`U32_MAX` and its low 32 bits as the device compares them fall on another side of `c` than
`tmp`; and `vmin` and `vmax` with `.u32` where `tmp` is negative and `c` is not its low 32
bits. -/
def outsideOf (op : Op) (dt ta tb : DataType) (sat : Bool) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec tb.width) (z : BitVec dt.width) : Bool :=
  !Video.openWidth sat sec (raw op ta tb x y) &&
    deviceOf op dt ta tb sat sec x y z != valueOf op dt ta tb sat sec x y z

/-- **Where the text gives no value** (`Video.openWidth`): `.min` or `.max` without `.sat`,
and `tmp` outside 33 bits. -/
def openOf (op : Op) (ta tb : DataType) (sat : Bool) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec tb.width) : Bool :=
  Video.openWidth sat sec (raw op ta tb x y)

/-- The result of the form. -/
def value (f : Form) (x : BitVec f.ta.width) (y : BitVec f.tb.width) (z : BitVec f.dt.width) :
    BitVec f.dt.width :=
  valueOf f.op f.dt f.ta f.tb f.sat (f.sec.map (·.1)) x y z

/-- Where the section gives no value for the form (`openOf`). -/
def opens (f : Form) (x : BitVec f.ta.width) (y : BitVec f.tb.width) : Bool :=
  openOf f.op f.ta f.tb f.sat (f.sec.map (·.1)) x y

/-- Where the device differs from the section for the form (`outsideOf`). -/
def outside (f : Form) (x : BitVec f.ta.width) (y : BitVec f.tb.width) (z : BitVec f.dt.width) :
    Bool :=
  outsideOf f.op f.dt f.ta f.tb f.sat (f.sec.map (·.1)) x y z

/-- Why a program stops where `outside` holds. -/
def outsideReason : String :=
  "vadd, vsub, vabsdiff, vmin, vmax: a result the device does not give as the section " ++
    "says (docs/deviations.md, D39)"

/-- `c`, where there is a secondary operation; nothing is read otherwise. -/
def readC (f : Form) : Prog Eff (BitVec f.dt.width) :=
  match f.sec with
  | some (_, c) => Sem.read f.dt c
  | none        => .pure 0

/-- The program: `a`, `b` and `c` are read, and the destination is written with the
result, where the section gives a value and the device gives it; elsewhere the model has no
meaning for the instruction: where the section gives none (`opens`, `Video.openReason`),
and where the device differs (`outside`, D39). -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.ta f.a
  let y ← Sem.read f.tb f.b
  let z ← readC f
  if opens f x y then Sem.unsupported Video.openReason
  else if outside f x y z then Sem.unsupported outsideReason
  else do
    Sem.write f.dt f.dst (value f x y z)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What the instructions do, without a secondary operation.** If `a` reads as `x` and `b`
as `y`, the device gives the section's result there, and the destination can be written,
the program has one behaviour: the destination is set to `value`, nothing else changes, and
control goes on to the next instruction. (Without a secondary operation `opens` does not
hold: `Video.openWidth` asks for `.min` or `.max`.) -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) (hs : f.sec = none)
    {x : BitVec f.ta.width} {y : BitVec f.tb.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hin : outside f x y 0 = false) (hw : Interp.Writes d id f.dt f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dt f.dst (value f x y 0) s)) := by
  have hc : readC f = .pure 0 := by unfold readC; rw [hs]
  have ho : opens f x y = false := by
    simp [opens, openOf, Video.openWidth, hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if opens f x y then Sem.unsupported Video.openReason
    else if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc]
  simp only [Prog.bind, ho, hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What the instructions do, with a secondary operation.** The same, with `c` read as
`z`, where the section gives a value (`opens` does not hold). -/
theorem behaves_exec_sec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {op : SecOp}
    {c : LAtom} (hs : f.sec = some (op, c))
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id f.dt c s z) (ho : opens f x y = false)
    (hin : outside f x y z = false) (hw : Interp.Writes d id f.dt f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dt f.dst (value f x y z) s)) := by
  have hr : readC f = Sem.read f.dt c := by unfold readC; rw [hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if opens f x y then Sem.unsupported Video.openReason
    else if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hr, hc.behaves_bind]
  simp only [ho, hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **Where the section gives no value, the model has none**: if the sources read as `x`,
`y` and `z` and `opens` holds, the program stops as unsupported, with `Video.openReason`,
and changes nothing. -/
theorem behaves_exec_open {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {op : SecOp}
    {c : LAtom} (hs : f.sec = some (op, c))
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id f.dt c s z) (ho : opens f x y = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported Video.openReason)) := by
  have hr : readC f = Sem.read f.dt c := by unfold readC; rw [hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if opens f x y then Sem.unsupported Video.openReason
    else if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hr, hc.behaves_bind]
  simp only [ho, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- **Where the device differs, the model has no meaning** (D39): if the sources read as
`x`, `y` and `z`, the section gives a value, and `outside` holds, the program stops as
unsupported, with `outsideReason`, and changes nothing. -/
theorem behaves_exec_outside {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {op : SecOp}
    {c : LAtom} (hs : f.sec = some (op, c))
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id f.dt c s z) (ho : opens f x y = false)
    (hout : outside f x y z = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported outsideReason)) := by
  have hr : readC f = Sem.read f.dt c := by unfold readC; rw [hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if opens f x y then Sem.unsupported Video.openReason
    else if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hr, hc.behaves_bind]
  simp only [ho, hout, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

end Vadd

end Instructions

end PTX
