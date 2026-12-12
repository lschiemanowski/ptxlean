module

public import PTXLean.Instructions.Video

/-!
# `vset` (9.7.20.1.4)

```
vset.atype.btype.cmp       d, a{.asel}, b{.bsel};
vset.atype.btype.cmp.op2   d, a{.asel}, b{.bsel}, c;
vset.atype.btype.cmp  d.dsel, a{.asel}, b{.bsel}, c;

.atype = .btype = { .u32, .s32 };
.cmp   = { .eq, .ne, .lt, .le, .gt, .ge };
.dsel  = .asel  = .bsel  = { .b0, .b1, .b2, .b3, .h0, .h1 };
.op2   = { .add, .min, .max };
```

```
ta = partSelectSignExtend( a, atype, asel );
tb = partSelectSignExtend( b, btype, bsel );
tmp = compare( ta, tb, cmp ) ? 1 : 0;
d = optSecondaryOp( op2, tmp, c );    // optional secondary operation
d = optMerge( dsel, tmp, c );         // optional merge with c operand
```

"The intermediate result of the comparison is always unsigned, and therefore destination d
and operand c are also unsigned."

What `vset` shares with the other scalar video instructions (`partSelectSignExtend` without
a selector, `optSecOp`, the operands, the four-operand spelling, the feature) is in
`Instructions/Video.lean`, with the sentence each rests on, and so are the comparisons
(`Video.Cmp`, a part of its own at the end, for `vset2` and `vset4` too). `vset` has no
`.dtype` and no `.sat`: the modifiers are parsed here (`mods`).

| Form | | Checked |
|---|---|---|
| `vset.atype.btype.cmp d, a, b`, each of the four pairs of types and the six comparisons | defined: `a` and `b` extended by their types and compared as numbers, 1 where the comparison holds and 0 where it does not (`valueOf`) | the device: the probe for each of the 24 forms; random programs (the counts of the gate show each comparison and each pair of types) |
| `vset.atype.btype.cmp.op2 d, a, b, c`, with `.add` | defined: `tmp + c`, `c` unsigned, the low 32 bits | the device: the probe for each of the 24 forms; random programs |
| the same with `.min` or `.max`, `.atype = .u32` | defined: `MIN(tmp, c)` or `MAX(tmp, c)`, `c` unsigned | the device: the probe for each of the 24 forms; random programs |
| the same with `.min` or `.max`, `.atype = .s32` | defined, except where the device differs from the section (below): the program stops as `unsupported` at run time there (`outsideOf`, `behaves_exec_outside`; `docs/deviations.md`, D42) | the device: the probe for each of the 24 forms, in each of whose cases the device gives what `deviceOf` says; random programs (`c` masked to 31 bits before such a form) |
| an operand with a selector, `a.asel`, `b.bsel`, `d.dsel` (the data merge) | **outside this version**: cannot be written in the model's syntax, which has no place for a selector on an operand (`docs/coverage.md`, 5a), so no such instruction reaches the decoder | `ptxas`: the probe asks it for the selector of the section's example and three more (taken), `.dsel` with a secondary operation and without `c`, `.b4` (refused) |
| four operands without a secondary operation and without a selector on `d` | invalid, where `ptxas` takes it: the section has four operands without `.op2` only as `d.dsel, a, b, c` (`Video.mergeInvalid`; `STRICTER`) | `ptxas` |
| the comparison before or between the types, the secondary operation before the comparison or the types; a constant as a source; a register of `.f16x2`; the name of a device function or of the kernel; a variable with an offset (`g+4`) as `c` | invalid, where `ptxas` takes them: the section writes `vset.atype.btype.cmp.op2`, "The source and destination operands are all 32-bit registers" (9.7.20.1), and 5.2.1 makes no `.f16x2` register compatible with an integer type (`STRICTER`). `g+4` as `a` or `b` `ptxas` refuses, with a parse error in the code it makes for the instruction ("ptxas <builtin>") | `ptxas` (`scripts/probes/instructions.sh`) |
| a component of a vector register as any operand | invalid: `ptxas` takes none in these instructions ("Arguments mismatch for instruction 'mov'"), where the text says 32-bit registers; the decoder follows `ptxas`, which is narrower than the text (`docs/deviations.md`, section 4) | `ptxas` |
| `.sat`, a third type, one type, no comparison, two comparisons, a comparison not in the list (`.lo`, `.hs`, `.ltu`), two secondary operations, `.ftz`, a secondary operation with three operands, a type other than `.u32` and `.s32`, the bit bucket, a special register, `!p`, an address, the name of a variable | invalid; `ptxas` agrees | `ptxas` |

**What the section says, and what the model takes.**

* *The comparisons.* Six, `.eq`, `.ne`, `.lt`, `.le`, `.gt`, `.ge` (`Video.Cmp`), of `ta` and
  `tb`, each source extended by its own type, `.u32` zero-extended and `.s32` sign-extended
  ("Using the atype/btype ... the input values are extracted and sign- or zero-extended
  internally to .s33 values", 9.7.20.1). So a `.u32` against a `.s32` is a comparison of the
  numbers, not of the bits: `vset.u32.s32.gt` of `0xffffffff` and `0xffffffff` is 1
  (`2^32 - 1 > -1`), `vset.s32.u32.lt` of the same is 1, and `vset.u32.u32.eq` of them is 1.
* *The result of the comparison*: `tmp = compare( ta, tb, cmp ) ? 1 : 0`, the number 1 or 0,
  and "always unsigned".
* *The secondary operation.* The form has no `.dtype`, whose sign 9.7.20.1 gives to `c`
  ("The sign of the third operand is based on dtype"); the section says instead that `d` and
  `c` "are also unsigned". So `c` is zero-extended, a number from 0 to `2^32 - 1`, and
  `optSecOp` gives `tmp + c`, `MIN(tmp, c)` or `MAX(tmp, c)` of those numbers: with `.min`,
  0 where `c` is 0 and `tmp` otherwise; with `.max`, `tmp` where `c` is 0 and `c` otherwise;
  with `.add`, `tmp + c`, whose low 32 bits are written ("The lower 32-bits are then written
  to the destination operand"), so that `1 + 0xffffffff` gives 0. The pseudocode has
  `optSecOp` take `.s33 c`, which a zero-extended `c` fits, so the text and the pseudocode
  agree there. The sum `2^32` is outside `.s33`, the type `optSecOp` returns; its low 32
  bits, the only ones written, are 0 whether it is taken whole or cut to 33 bits, and the
  model takes the number whole, as `Vadd.lean` does with `.add`. Without a secondary
  operation `d` is `tmp`.
* *No `.sat`, no bound of 33 bits.* The syntax of `vset` has no `.sat` (`ptxas`: "Illegal
  modifier '.sat' for instruction 'vset'"), and `tmp` is 0 or 1, so `Video.openWidth` cannot
  hold and `optSaturate` does not come into it.

**Where the device differs** (`docs/deviations.md`, D42). With `.atype = .s32` and `.min` or
`.max`, the device compares `tmp` with `c` sign-extended, as a `.s32`, where the section has
`c` unsigned; with `.atype = .u32`, whatever `.btype`, and with `.add`, it gives the
section's result. So for a `c` from `0x80000000` to `0xffffffff` the device gives `c` for
`.min` and `tmp` for `.max`, the section `tmp` and `c`: `vset.s32.u32.eq.max` of 0, 0 and
`0xffffffff` gives 1, the section `0xffffffff`. Every case of that condition differs:
`c` is never `tmp`. The condition follows `.atype` alone, `.btype` plays no part. `deviceOf`
is that rule, found from the values (no code of `ptxas` was read); `scripts/probes/vset.py` finds the device giving it in
every one of its cases, at `-O0` and `-O3`. Where `deviceOf` differs from the section's
result (`valueOf`), the model has no meaning, and only there (`outsideOf`,
`behaves_exec_outside`): the program stops as `unsupported`.

**What the probe ran.** `scripts/probes/vset.py`, on an RTX 5090 with the module assembled
by `ptxas -O0` and again by `ptxas -O3`, checks the device against the section as read in
Python, not against the model: for each of the 96 forms every pair of eight values as `a`
and `b` (zero, one, the edges of `.s32` and `.u32`, and one more), with a secondary
operation each with each of six values as `c` (0, 1, `0xffffffff`, `0x7fffffff`,
`0x80000000`, `0xfffffff0`), and eight random cases; registers of `.s32` and `.b32` in each
place; a guard that holds and one that does not; the destination the same register as `a`,
as `b` and as `c`; one register as all operands; the first example of the section (the
second has a selector); and the cases of `BOUNDARY`, each side of the edge of D42 with what
the device gave. The counts are what the probe prints (in the pull request).
`Tests/Instructions/Vset.lean` has examples chosen by hand, among them the cases of
`BOUNDARY`. Random programs are those of `lake exe instrfuzz` (`Harness/InstrFuzz.lean`,
`genVset`), which picks each pair of types, each comparison and each secondary operation;
the gate counts each comparison, each `.atype`, each secondary operation, guards, `.s32` and
`.b32` registers, and `c` as the destination, not each of the 96 forms.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model; the random programs have guarded instructions, and a program that contains one ends
in the same state in the model and on the device.

**Versions and targets.** "Introduced in PTX ISA version 2.0", "vset requires sm_20 or
higher": a form names `Video.feature`, which `Instructions/Features.lean` gives from PTX 2.0
on `sm_20` and higher, as for the other scalar video instructions. The `ptxas` at hand takes
no target below `sm_75`: the probe asks it for two forms under PTX 7.0 to 9.2 on targets from
`sm_75` to `sm_121a`, and it takes each.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Vset

open Video (SecOp Cmp ext secondary result)

/-- The type of `d` and `c`: "The intermediate result of the comparison is always unsigned,
and therefore destination d and operand c are also unsigned." -/
abbrev dt : DataType := .u32

/-- The opcode of the section. -/
def claims (i : LInstr) : Bool := i.opcode == "vset"

/-- `vset.atype.btype.cmp{.op2} d, a, b{, c}`: the two types, the comparison, and the
secondary operation with its operand `c`. -/
structure Form where
  ta  : DataType
  tb  : DataType
  cmp : Cmp
  sec : Option (SecOp × LAtom)
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with their types. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite dt f.dst && Sem.canRead f.ta f.a && Sem.canRead f.tb f.b &&
    f.sec.all fun (_, c) => Sem.canRead dt c

def orderMessage : String :=
  "vset: after the two types, .eq, .ne, .lt, .le, .gt or .ge, and then .add, .min or .max"

/-- The modifiers, `.atype.btype.cmp{.op2}`, in this order: the two types, the comparison,
and the secondary operation. Anything else is not the syntax (`ptxas` takes the comparison
and the secondary operation in any place: `STRICTER`). -/
def mods (ms : List String) : Except DecodeError (DataType × DataType × Cmp × Option SecOp) :=
  match ms with
  | an :: bn :: rest =>
    match DataType.ofName? an, DataType.ofName? bn with
    | some ta, some tb =>
      if !(Video.types.contains ta && Video.types.contains tb) then
        invalid "vset: .atype and .btype are each .u32 or .s32"
      else
        match rest with
        | [k] =>
          match Cmp.ofName? k with
          | some cmp => .ok (ta, tb, cmp, none)
          | none     => invalid orderMessage
        | [k, s] =>
          match Cmp.ofName? k, SecOp.ofName? s with
          | some cmp, some op => .ok (ta, tb, cmp, some op)
          | _, _              => invalid orderMessage
        | _ => invalid orderMessage
    | _, _ => invalid "vset: two types, .atype and .btype, come first"
  | _ => invalid "vset: two types, .atype and .btype, come first"

/-- Which form an instruction is: the modifiers in the order of the syntax (`mods`), and
three operands, or four with a secondary operation; `d` and `c` are checked as `.u32`
(`dt`). Four operands without a secondary operation are the data merge without its selector
on `d`, which is not in the syntax: invalid, after its operands are checked
(`Video.mergeInvalid`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  if i.opcode != "vset" then invalid "not vset" else
    (mods i.mods).bind fun (ta, tb, cmp, sec) =>
      match i.operands.mapM atom?, sec with
      | some [dst, a, b], none =>
        (Video.operands "vset" dt ta tb dst a b none).bind fun _ =>
          .ok ⟨ta, tb, cmp, none, dst, a, b⟩
      | some [dst, a, b, c], some s =>
        (Video.operands "vset" dt ta tb dst a b (some c)).bind fun _ =>
          .ok ⟨ta, tb, cmp, some (s, c), dst, a, b⟩
      | some [dst, a, b, c], none =>
        (Video.operands "vset" dt ta tb dst a b (some c)).bind fun _ =>
          Video.mergeInvalid "vset"
      | _, none => invalid "vset: three registers, d, a and b, are expected"
      | _, some _ =>
        invalid "vset: with .add, .min or .max four registers, d, a, b and c, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: the scalar video instructions
(`Video.feature`). -/
def features (_ : Form) : List Feature := [Video.feature]

/-- `tmp = compare( ta, tb, cmp ) ? 1 : 0`, of `a` and `b` each extended by its type. -/
def tmpOf (cmp : Cmp) (ta tb : DataType) (x : BitVec ta.width) (y : BitVec tb.width) : Int :=
  if cmp.holds (ext ta x) (ext tb y) then 1 else 0

/-- **The result** of `vset.ta.tb.cmp{.sec}`: `tmp`, then the secondary operation with `c`
unsigned, and the low 32 bits. Without a secondary operation `z` is not used. -/
def valueOf (ta tb : DataType) (cmp : Cmp) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec tb.width) (z : BitVec dt.width) : BitVec dt.width :=
  result dt (secondary sec (tmpOf cmp ta tb x y) (ext dt z))

/-- **What the device computes** (`docs/deviations.md`, D42), as `scripts/probes/vset.py`
finds it giving in every one of its cases: `tmp` as the section has it; with `.min` and
`.max` and `.atype = .s32`, `c` sign-extended, a `.s32`; otherwise `c` unsigned; the
secondary operation; the low 32 bits. This is not the model of the instruction (`valueOf`
is): it says where the model has no meaning (`outsideOf`). -/
def deviceOf (ta tb : DataType) (cmp : Cmp) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec tb.width) (z : BitVec dt.width) : BitVec dt.width :=
  let c := if (sec == some .min || sec == some .max) && ta.elem.isSignedInt then ext .s32 z
    else ext dt z
  result dt (secondary sec (tmpOf cmp ta tb x y) c)

/-- **Where the model has no meaning** (`docs/deviations.md`, D42): exactly where the device
gives another result than the section, `deviceOf` and `valueOf`. That is `.min` or `.max`,
`.atype = .s32`, and `c` from `0x80000000` to `0xffffffff`: every such case, since `c` is never `tmp` (0 or
1), so that with `.min` the section gives `tmp` and the device `c`, and with `.max` the
other way. -/
def outsideOf (ta tb : DataType) (cmp : Cmp) (sec : Option SecOp)
    (x : BitVec ta.width) (y : BitVec tb.width) (z : BitVec dt.width) : Bool :=
  deviceOf ta tb cmp sec x y z != valueOf ta tb cmp sec x y z

/-- The result of the form. -/
def value (f : Form) (x : BitVec f.ta.width) (y : BitVec f.tb.width) (z : BitVec dt.width) :
    BitVec dt.width :=
  valueOf f.ta f.tb f.cmp (f.sec.map (·.1)) x y z

/-- Where the device differs from the section for the form (`outsideOf`). -/
def outside (f : Form) (x : BitVec f.ta.width) (y : BitVec f.tb.width) (z : BitVec dt.width) :
    Bool :=
  outsideOf f.ta f.tb f.cmp (f.sec.map (·.1)) x y z

/-- Why a program stops where `outside` holds. -/
def outsideReason : String :=
  "vset: a result the device does not give as the section says (docs/deviations.md, D42)"

/-- `c`, where there is a secondary operation; nothing is read otherwise. -/
def readC (f : Form) : Prog Eff (BitVec dt.width) :=
  match f.sec with
  | some (_, c) => Sem.read dt c
  | none        => .pure 0

/-- The program: `a`, `b` and `c` are read, and the destination is written with the
result, where the device gives the section's; elsewhere the model has no meaning for the
instruction (`outside`, D42). -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.ta f.a
  let y ← Sem.read f.tb f.b
  let z ← readC f
  if outside f x y z then Sem.unsupported outsideReason
  else do
    Sem.write dt f.dst (value f x y z)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- Without a secondary operation the device gives the section's result: `outside` does not
hold. -/
theorem outside_none (f : Form) (hs : f.sec = none) (x : BitVec f.ta.width)
    (y : BitVec f.tb.width) (z : BitVec dt.width) : outside f x y z = false := by
  simp [outside, outsideOf, deviceOf, valueOf, hs, secondary]

/-- **What `vset` does, without a secondary operation.** If `a` reads as `x` and `b` as `y`
and the destination can be written, the program has one behaviour: the destination is set
to `value`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) (hs : f.sec = none)
    {x : BitVec f.ta.width} {y : BitVec f.tb.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hw : Interp.Writes d id dt f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id dt f.dst (value f x y 0) s)) := by
  have hc : readC f = .pure 0 := by unfold readC; rw [hs]
  have hin := outside_none f hs x y 0
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc]
  simp only [Prog.bind, hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `vset` does, with a secondary operation.** The same, with `c` read as `z`, where
the device gives the section's result (`outside` does not hold). -/
theorem behaves_exec_sec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {op : SecOp}
    {c : LAtom} (hs : f.sec = some (op, c))
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id dt c s z) (hin : outside f x y z = false)
    (hw : Interp.Writes d id dt f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id dt f.dst (value f x y z) s)) := by
  have hr : readC f = Sem.read dt c := by unfold readC; rw [hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hr, hc.behaves_bind]
  simp only [hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **Where the device differs, the model has no meaning** (D42): if the sources read as
`x`, `y` and `z` and `outside` holds, the program stops as unsupported, with
`outsideReason`, and changes nothing. -/
theorem behaves_exec_outside {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {op : SecOp}
    {c : LAtom} (hs : f.sec = some (op, c))
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id dt c s z) (hout : outside f x y z = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported outsideReason)) := by
  have hr : readC f = Sem.read dt c := by unfold readC; rw [hs]
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (readC f).bind fun z => if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hr, hc.behaves_bind]
  simp only [hout, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

end Vset

end Instructions

end PTX
