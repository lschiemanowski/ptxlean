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
| `vop.dtype.atype.btype d, a, b` and `vop.dtype.atype.btype.sat d, a, b`, each `vop` and each of the eight triples of types | defined: `a` and `b` extended by their types, the primary operation on the numbers, with `.sat` the clamp to the range of `.dtype`, the low 32 bits (`valueOf`) | the device: random programs, and the probe for each of the 80 forms |
| the same with `.add`, `.min` or `.max` and `c` (`.sat` or not) | defined: then the secondary operation with `c` extended by `.dtype` | the device: random programs, and the probe for each of the 240 forms |
| where the device does not give the section's result (below) | **no meaning in the model**: the program stops as `unsupported` at run time (`outsideOf`, `behaves_exec_outside`; `docs/deviations.md`, D39) | the probe: every case where the device differs is one of them |
| an operand with a selector, `a.asel`, `b.bsel`, and the data merge `d.dsel, a, b, c` | **outside this version**: the syntax tree has no place for a selector on an operand (`docs/coverage.md`, 5a), so no such instruction reaches the decoder. Four operands and no secondary operation are the data merge with its selector lost: refused by name (`unsupported`, `Video.mergeReason`), after its operands are checked. `ptxas` takes that spelling without a selector, which the section does not have | `ptxas`: the probe asks it for the selectors of the section's examples (taken), `.dsel` with a secondary operation and without `c`, `.b4` and `.b7654` (refused) |
| `.sat` or the secondary operation before or between the types, `.add.sat`, `.sat` twice; a constant as a source; a register of `.f16x2`; the name of a device function or of the kernel; a variable with an offset (`g+4`) as `c` | invalid, where `ptxas` takes them: the section writes `vop.dtype.atype.btype{.sat}.op2`, "The source and destination operands are all 32-bit registers" (9.7.20.1), and 5.2.1 makes no `.f16x2` register compatible with an integer type (`STRICTER`). `g+4` as `a` or `b` `ptxas` refuses, with a parse error in the code it makes for the instruction ("ptxas <builtin>") | `ptxas` (`scripts/probes/instructions.sh`) |
| a component of a vector register as any operand | invalid: `ptxas` takes none in these instructions ("Arguments mismatch for instruction 'mov'"), where the text says 32-bit registers; the decoder follows `ptxas`, which is narrower than the text (`docs/deviations.md`, section 4) | `ptxas` |
| two or four types, a type other than `.u32` and `.s32`, two secondary operations, `.lo`, `.ftz`, `.b0` as a modifier, a secondary operation with three operands, two or five operands, the bit bucket, a special register, `!p`, an address, the name of a variable | invalid; `ptxas` agrees | `ptxas` |

**What the text leaves open, and what the model takes.**

* *The widths.* The pseudocode has `tmp` of 34 bits, `optSaturate` returning 33 bits, and
  says nothing of a value that does not fit. The model takes the numbers as they are
  (`Video.saturate`, `Video.secondary` over `Int`) and writes the low 32 bits. With no
  secondary operation and with `.add` the two readings give one result. With `.min` and
  `.max` they differ only where `tmp` is outside 33 bits, and there the model has no
  meaning (below), so no case the model defines rests on the choice.
* *The secondary operation with `.sat`.* "Optionally clamp the result to the range of the
  destination type. Optionally perform one of the following: apply a second operation...",
  and the block saturates first and applies the secondary operation to the saturated
  `tmp`, whose result is not clamped again. The model does that. The device does the same:
  `vadd.s32.s32.s32.sat.add` of `0x7fffffff`, `1` and `1` gives `0x80000000` (the probe has
  every pair of its eight values in each of the 120 forms with `.sat` and a secondary
  operation).
* *The sign of `c`*: "The sign of the third operand is based on dtype": `c` is extended by
  `.dtype`, as `a` by `.atype`.

**Where the device differs** (`docs/deviations.md`, D39). The code `ptxas -O0` makes for
these instructions (`cuobjdump -sass`) computes `tmp` exactly in 64 bits, and then: with
`.sat` and `.u32` it sets a negative `tmp` to 0 and has no upper bound; for `vadd` and `vsub`
it sign-extends the low 32 bits of `tmp` before the secondary operation; and it compares for
`.min` and `.max` in 64 bits, unsigned with `.u32`, so that a negative value is above every
`c`. `deviceOf` is that, and the probe finds the device giving it in every one of its cases,
at `-O0` and `-O3`. Where it differs from the section the model has no meaning, and only
there (`outsideOf`, `behaves_exec_outside`): the program stops as `unsupported`. Two parts:

* (A) *`.sat` with `.dtype = .u32` and a `tmp` above `U32_MAX`*: not clamped, the low 32
  bits are written. `vadd.u32.u32.u32.sat` of `0x7fffffff` and `0x80000000` gives
  `0xffffffff` as the section does; of `0x80000000` and `0x80000000` it gives 0, where the
  section gives `0xffffffff`. A negative `tmp` is clamped to 0, and with `.s32` both bounds
  are as the section says. With no secondary operation and with `.add` every such `tmp`
  deviates; with `.min` and `.max` not where the comparison picks `c` either way.
* (B) *`.min` and `.max`*, for `vadd`, `vsub`, `vmin` and `vmax` (`vabsdiff` gives the
  section's result in every case): with `.s32`, `vadd` and `vsub` where `tmp` is outside
  the range of `.s32` and its low 32 bits, read as `.s32`, fall on the other side of `c`
  (`vadd.s32.s32.s32.min` of `0x7fffffff`, `1` and `0` gives `0x80000000`, the section 0);
  with `.u32`, `vmin` and `vmax` where `tmp` is negative and `c` is not its low 32 bits
  (`vmin.u32.s32.s32.min` of -1, 0 and 5 gives 5, the section `0xffffffff`), and `vadd` and
  `vsub` where `tmp` is from `2^31` to `U32_MAX` and below `c`
  (`vadd.u32.u32.u32.min` of `0x80000000`, 0 and `0x80000001` gives `0x80000001`, the
  section `0x80000000`), or `tmp` is outside 0 to `U32_MAX` and its low 32 bits, below
  `2^31` or else above every `c`, fall on the other side of `c` than `tmp`.

The probe has cases on each side of each of these edges (`BOUNDARY`), and
`Tests/Instructions/Vadd.lean` checks `outsideOf` on each of them.

**What the probe ran.** `scripts/probes/vadd.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, checks the device against the section as read in Python, not against the
model: for each of the 320 forms every pair of eight values as `a` and `b` (zero, one, the
edges of `.s32` and `.u32`, and one more) with `c` one of eleven values in turn, and eight
random cases; registers of `.s32` and `.b32` in each place; a guard that holds and one that
does not; the destination the same register as `a`, as `b` and as `c`; one register as all
operands; the example of the section without its selectors; and the 43 cases of `BOUNDARY`.
23,944 cases: the device gives what `deviceOf` says in each, the section's result in each of
the 22,590 the model defines, and differs from the section in the other 1,354, where the
model stops. With the optimizer on (`-O3`) the same. `scripts/probes/vadd-vectors.py` runs
the cases at `-O0` and writes `Tests/Instructions/VaddVectors.lean`: for each case in which
the instruction is executed, the sources and the device's result where the model defines it
(21,910 rows, checked against `valueOf` and `outsideOf`), and the sources where it stops
(1,324 rows, checked against `outsideOf`).
`Tests/Instructions/Vadd.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz` (`Harness/InstrFuzz.lean`, `genVadd`): the five instructions, every
triple of types, `.sat`, the three secondary operations, registers of the 32-bit integer
and bit-size types, guards; where the model can stop, `a` and `b` are masked just before
the instruction, so that the random programs run the defined part of those forms only.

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
without one are the data merge, whose selector the syntax tree cannot hold: refused by
name, after its operands are checked. -/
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
          unsupported (Video.mergeReason i.opcode)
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
for these instructions has it (`cuobjdump -sass`), and as `scripts/probes/vadd.py` finds it
on every one of its cases: `tmp` the primary operation on the extended sources; with `.sat`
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
  deviceOf op dt ta tb sat sec x y z != valueOf op dt ta tb sat sec x y z

/-- The result of the form. -/
def value (f : Form) (x : BitVec f.ta.width) (y : BitVec f.tb.width) (z : BitVec f.dt.width) :
    BitVec f.dt.width :=
  valueOf f.op f.dt f.ta f.tb f.sat (f.sec.map (·.1)) x y z

/-- Where the model has no meaning for the form (`outsideOf`). -/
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
result, where the device gives the section's result; elsewhere the model has no meaning
for the instruction. -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.ta f.a
  let y ← Sem.read f.tb f.b
  let z ← readC f
  if outside f x y z then Sem.unsupported outsideReason
  else do
    Sem.write f.dt f.dst (value f x y z)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What the instructions do, without a secondary operation.** If `a` reads as `x` and `b`
as `y`, the device gives the section's result there, and the destination can be written,
the program has one behaviour: the destination is set to `value`, nothing else changes, and
control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) (hs : f.sec = none)
    {x : BitVec f.ta.width} {y : BitVec f.tb.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hin : outside f x y 0 = false) (hw : Interp.Writes d id f.dt f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dt f.dst (value f x y 0) s)) := by
  have hc : readC f = .pure 0 := by unfold readC; rw [hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc]
  simp only [Prog.bind, hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What the instructions do, with a secondary operation.** The same, with `c` read as
`z`. -/
theorem behaves_exec_sec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {op : SecOp}
    {c : LAtom} (hs : f.sec = some (op, c))
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id f.dt c s z)
    (hin : outside f x y z = false) (hw : Interp.Writes d id f.dt f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dt f.dst (value f x y z) s)) := by
  have hr : readC f = Sem.read f.dt c := by unfold readC; rw [hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hr, hc.behaves_bind]
  simp only [hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **Where the device differs, the model has no meaning** (D39): if the sources read as
`x`, `y` and `z` and `outside` holds, the program stops as unsupported, with
`outsideReason`, and changes nothing. -/
theorem behaves_exec_outside {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {op : SecOp}
    {c : LAtom} (hs : f.sec = some (op, c))
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id f.dt c s z) (hout : outside f x y z = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported outsideReason)) := by
  have hr : readC f = Sem.read f.dt c := by unfold readC; rw [hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hr, hc.behaves_bind]
  simp only [hout, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

end Vadd

end Instructions

end PTX
