module

public import PTXLean.Instructions.Video

/-!
# `vmad` (9.7.20.1.3)

```
vmad.dtype.atype.btype{.sat}{.scale}     d, {-}a{.asel}, {-}b{.bsel},
                                         {-}c;
vmad.dtype.atype.btype.po{.sat}{.scale}  d, a{.asel}, b{.bsel}, c;

.dtype = .atype = .btype = { .u32, .s32 };
.asel  = .bsel  = { .b0, .b1, .b2, .b3, .h0, .h1 };
.scale = { .shr7, .shr15 };
```

```
ta = partSelectSignExtend( a, atype, asel );
tb = partSelectSignExtend( b, btype, bsel );
signedFinal = isSigned(atype) || isSigned(btype) ||
                                 (a.negate ^ b.negate) || c.negate;
tmp[127:0] = ta * tb;

lsb = 0;
if ( .po )                  {              lsb = 1; } else
if ( a.negate ^ b.negate )  { tmp = ~tmp;  lsb = 1; } else
if ( c.negate )             { c   = ~c;    lsb = 1; }

c128[127:0] = (signedFinal) sext32( c ) : zext ( c );
tmp = tmp + c128 + lsb;
switch( scale ) {
   case .shr7:   result = (tmp >>  7) & 0xffffffffffffffff;
   case .shr15:  result = (tmp >> 15) & 0xffffffffffffffff;
}
if ( .sat ) {
     if (signedFinal) result = CLAMP(result, S32_MAX, S32_MIN);
     else             result = CLAMP(result, U32_MAX, U32_MIN);
}
```

What `vmad` shares with the other scalar video instructions is taken from
`Instructions/Video.lean`: the types (`Video.types`), `partSelectSignExtend` without a selector
(`Video.ext`), the clamp to a 32-bit range (`Video.clamp`), the low 32 bits (`Video.result`),
the operands (`Video.operands`) and the feature (`Video.feature`). Its own are here: the
order of its modifiers (`.po`, `.sat`, `.scale`, and no secondary operation), the negates,
`signedFinal`, the scaling, and the saturation by the sign of the final result.

| Form | | Checked |
|---|---|---|
| `vmad.dtype.atype.btype{.po}{.sat}{.scale} d, a, b, c`, each of the eight triples of types: 96 forms | defined (`valueOf`): `a` and `b` extended by their types, their product, `c` extended by `signedFinal`, 1 more with `.po`, the shift, the low 64 bits read by `signedFinal`, with `.sat` the clamp by `signedFinal`, the low 32 bits | the device: `scripts/probes/vmad.py`, every pair of eight edge values as `a` and `b` with each of five values as `c`, for each of the 96 forms; random programs |
| the same, with `.sat` or `.scale`, where the device differs from the section (below) | **no meaning in the model**: the program stops as `unsupported` at run time (`outsideOf`, `behaves_exec_outside`; `docs/deviations.md`, the entry of `vmad`) | the probe: the device gives what `deviceOf` says in each of its cases, so the model stops in those where the device differs, and in no other |
| a negated operand, `-a`, `-b`, `-c` | **outside this version**: cannot be written in the model's syntax, whose operands have no negated register (`Core/Syntax/Instr.lean`, `Atom`), so no such instruction reaches the decoder. The meaning with the negates is still stated, for the rules of the text (`Neg`, `Neg.supported`, `valueOf` with its argument `n`, `twoReadings`), and tested | the probe runs each supported negate on the device (240 forms, the device follows `deviceOf`), and asks `ptxas` which combinations it takes |
| an operand with a selector, `a.asel`, `b.bsel` | **outside this version**: no place for a selector in the model's syntax (`docs/coverage.md`, 5a) | `ptxas`: the probe asks it for the selector of the section's example and another (taken), and a selector on `d` or `c` (refused) |
| `.po`, `.sat` or `.scale` out of the order of the syntax, before or between the types, `.sat` twice; a constant as a source | invalid, where `ptxas` takes them: the section writes `vmad.dtype.atype.btype{.po}{.sat}{.scale}` (`.po` in the second line only), and "The source and destination operands are all 32-bit registers" (9.7.20.1) (`STRICTER`) | `ptxas` (`scripts/probes/instructions.sh`) |
| a component of a vector register as any operand | invalid, as `ptxas` has it in the scalar video instructions (`Video.wholeRegister`) | `ptxas` |
| two or four types, a type other than `.u32` and `.s32`, `.shr7.shr15`, `.shr16`, `.add`, three or five operands, a register of another width or a float register | invalid; `ptxas` agrees | `ptxas` |

**What the text says, and what the model takes.**

* *The combinations of types and negates.* The section lists twelve: for each of the four
  pairs of `.atype` and `.btype`, no negate, the product negated, and `c` negated. That is
  every pair of types with at most one of `(a*b)` and `c` negated: "PTX allows negation of
  either (a*b) or c", and "(a*b) is negated if and only if exactly one of a or b is negated",
  so `-a, -b` is the product not negated (in the list), and `-a, -b, -c` is `c` negated (in
  the list). Not supported: the product and `c` negated (`-a, -c`, `-b, -c`), and any negate
  with `.po` ("Source operands may not be negated in .po mode"). `Neg.supported` says this;
  `ptxas` agrees with it on each spelling the probe asks ("Operand negation limited to
  either (source A xor source B) or source C", "Conflicting use of '.po' modifier with operand
  negation"), and refuses a negated `d`, with one exception: it takes `.po` with `-a, -b`
  (the product not negated), where the text says no source may be negated with `.po`. That
  spelling cannot be written in the model either; the meaning follows the text.
* *`.dtype`.* "all combinations of dtype, atype, and btype are valid" (9.7.20.1), the syntax
  allows each, and the pseudocode does not use `.dtype`: the sign of the final result follows
  from `.atype`, `.btype` and the negates (`signedFinal`), and `.dtype` need not agree with it.
  `ptxas` takes `vmad.u32.s32.s32` and `vmad.s32.u32.u32`. In the model `.dtype` is the type
  the destination is written with and `c` read with, and nothing else; on the device it changes
  nothing either (the probe runs each `.dtype` with each pair of source types).
* *The sign of `c`.* The text: "Input c has the same sign as the intermediate result"; the
  pseudocode: `sext32(c)` when `signedFinal`, else `zext(c)`. Without a negate of `c` the
  intermediate result is signed exactly when the final one is, so the two agree, and the model
  extends `c` by `signedFinal`.
* *The scaling.* The pseudocode shifts the 128-bit `tmp` right by 7 or 15 and keeps 64 bits
  (`& 0xffffffffffffffff`), and the text says "this result is sign-extended if the final
  result is signed, and zero-extended otherwise": the model takes the shift towards minus
  infinity (the 128-bit two's complement shifted and cut to 64 bits gives that), the low 64
  bits, read as signed when `signedFinal` (`to64`). The pseudocode has no case without
  `.scale`; the model reads it as a shift by 0 ("The intermediate result is optionally scaled
  via right-shift"), with the same 64 bits. Without a negate the sum fits in 64 bits either
  way (from `-2^63` with `.s32` times `.u32`, to below `2^64` with two `.u32`), so the cut
  loses nothing there.
* *The saturation* is by the sign of the final result, not by `.dtype`: "saturated to the
  appropriate 32-bit range based on the type (signed or unsigned) of the final result", and
  `CLAMP` by `signedFinal` in the pseudocode (`Video.clamp` of `.s32` or `.u32`).
* *The low 32 bits* are written (`Video.result`), as 9.7.20.1 says of all of them.
* *Where the text and the pseudocode differ*, only with a negate (outside this version): for
  `(u32 * u32) - u32` the text extends `c` by the unsigned intermediate result and subtracts
  it, the pseudocode takes `~c` of 32 bits and sign-extends it, which differs by `2^32` where
  `c` is `2^31` or more; and where the exact sum is outside 64 bits (`-(u32 * u32) + s32`,
  `(u32 * u32) - u32`) the text keeps the number and the pseudocode cuts it to 64 bits. There
  the section gives two answers, and the meaning has none (`twoReadings`); elsewhere the two
  readings agree and `valueOf` is the pseudocode's.

**Where the device differs** (`docs/deviations.md`). With CUDA 13.2 on an RTX 5090, at
`-O0` and `-O3`, the device sign-extends `a`, `b` and `c` from 32 bits whatever `.atype`,
`.btype` and `.dtype` are, and otherwise does what the pseudocode does: the negates, `.po`,
with `.scale` the shift and the low 64 bits read by `signedFinal`, without `.scale` the
number as it is, with `.sat` the clamp by `signedFinal` (`deviceOf`). This rule is not read
from code: it is the one rule that fits every case of the probe, which checks it in each.
Without `.sat` and without `.scale` the low 32 bits are the section's whatever the sources
(the product and the sum agree modulo `2^32`), so the device differs only with `.sat` or
`.scale`, and there only where a source of a `.u32` type, or `c` with two `.u32` sources, has
its top bit set. `vmad.u32.u32.u32.shr15` of 1, `0x80000000` and 0 gives `0xffff0000`
(`-2^31 >> 15`), where the section gives `0x10000`; `vmad.u32.u32.u32.sat` of 0, 0 and
`0xffffffff` gives 0, where the section gives `0xffffffff`. Where the device differs from the
section the model has no meaning, and only there (`outsideOf`): the program stops as
`unsupported`. Unlike `vadd` (D39, A), the clamp of `.sat` to `U32_MAX` holds:
`vmad.u32.u32.u32.sat` of `0x7fffffff`, `0x7fffffff` and 0 gives `0xffffffff`.

**What the probe ran.** `scripts/probes/vmad.py`, on an RTX 5090: for each of the 96 forms
without a negate, every pair of eight values as `a` and `b` (zero, one, the edges of `.s32`
and `.u32`, and one more) with each of five values as `c` (0, 1, all ones, `0x7fffffff`,
`0x80000000`), and eight random cases; for each of the 240 forms with a supported negate (each
pair of types, `-a`, `-b`, `-c`, `-a, -b`, `-a, -b, -c`, each `.dtype`, `.sat` or not, each
`.scale`), every pair of the eight values with `c` one of the five in turn, and four random
cases; registers of `.s32` and `.b32` in each place, guards, the destination the same register
as each source, one register as all operands, and the two examples of the section without
their selector, and the 19 cases of `BOUNDARY`, each with what the device gave: 48,087 cases.
The device gives what `deviceOf` says in each, at `-O0` and `-O3`. Of the 31,766 without a
negate, the device gives the section's result in the 22,424 the model defines, and differs in
the 9,342 where the model stops. Of the 16,321 with a negate, the device gives the text's
reading in 11,509 and the pseudocode's in 11,611 (it follows neither: it sign-extends).
`scripts/probes/vmad-vectors.py` runs the cases without a negate at `-O0` and writes
`Tests/Instructions/VmadVectors.lean`: for each distinct case in which the instruction is
executed, the sources and the device's result where the model defines it (checked against
`valueOf` and `outsideOf`), and the sources where the device differs (checked against
`outsideOf`). `Tests/Instructions/Vmad.lean` has examples chosen by hand, the meaning with the
negates among them. Random programs are those of `lake exe instrfuzz` (`Harness/InstrFuzz.lean`,
`genVmad`).

**Versions and targets.** "Introduced in PTX ISA version 2.0", "vmad requires sm_20 or
higher": a form names `Video.feature`, which `Instructions/Features.lean` gives from PTX 2.0
on `sm_20` and higher. The `ptxas` at hand takes no target below `sm_75`: the probe asks it for
two forms under PTX 7.0 to 9.2 on targets from `sm_75` to `sm_121a`, and it takes each.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Vmad

open Video (ext result)

/-- The section's opcode. -/
def claims (i : LInstr) : Bool := i.opcode == "vmad"

/-- `.scale = { .shr7, .shr15 }`, as the number of bits shifted. -/
def scaleOf? : String → Option Nat
  | "shr7"  => some 7
  | "shr15" => some 15
  | _       => none

/-- The modifiers after the types: `{.po}{.sat}{.scale}`, in this order (the second line of
the syntax has `.po`, the first not, and both have `.sat` before `.scale`). -/
def tail (rest : List String) : Except DecodeError (Bool × Bool × Nat) :=
  let (po, r1) := match rest with
    | "po" :: r => (true, r)
    | r         => (false, r)
  let (sat, r2) := match r1 with
    | "sat" :: r => (true, r)
    | r          => (false, r)
  match r2 with
  | []  => .ok (po, sat, 0)
  | [s] =>
    match scaleOf? s with
    | some k => .ok (po, sat, k)
    | none   => invalid "vmad: after the types, .po, .sat and then .shr7 or .shr15"
  | _   => invalid "vmad: after the types, .po, .sat and then .shr7 or .shr15"

/-- The modifiers: `.dtype.atype.btype{.po}{.sat}{.scale}`. -/
def mods (ms : List String) :
    Except DecodeError (DataType × DataType × DataType × Bool × Bool × Nat) :=
  match ms with
  | dn :: an :: bn :: rest =>
    match DataType.ofName? dn, DataType.ofName? an, DataType.ofName? bn with
    | some dt, some ta, some tb =>
      if !(Video.types.contains dt && Video.types.contains ta && Video.types.contains tb) then
        invalid "vmad: .dtype, .atype and .btype are each .u32 or .s32"
      else (tail rest).map fun (po, sat, k) => (dt, ta, tb, po, sat, k)
    | _, _, _ => invalid "vmad: three types, .dtype, .atype and .btype, come first"
  | _ => invalid "vmad: three types, .dtype, .atype and .btype, come first"

/-- `vmad.dtype.atype.btype{.po}{.sat}{.scale} d, a, b, c`: the three types, `.po`, `.sat`,
the shift (0 without `.scale`), and the operands. -/
structure Form where
  dt    : DataType
  ta    : DataType
  tb    : DataType
  po    : Bool
  sat   : Bool
  scale : Nat
  dst   : LAtom
  a     : LAtom
  b     : LAtom
  c     : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with their types. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.dt f.dst && Sem.canRead f.ta f.a && Sem.canRead f.tb f.b &&
    Sem.canRead f.dt f.c

/-- Which form an instruction is: the modifiers in the order of the syntax, and four
registers (`Video.operands`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  if i.opcode != "vmad" then invalid "not vmad"
  else
    (mods i.mods).bind fun (dt, ta, tb, po, sat, k) =>
      match i.operands.mapM atom? with
      | some [dst, a, b, c] =>
        (Video.operands "vmad" dt ta tb dst a b (some c)).bind fun _ =>
          .ok ⟨dt, ta, tb, po, sat, k, dst, a, b, c⟩
      | _ => invalid "vmad: four registers, d, a, b and c, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: the scalar video instructions
(`Video.feature`). -/
def features (_ : Form) : List Feature := [Video.feature]

/-! ### The meaning -/

/-- The negates of the syntax, `{-}a`, `{-}b`, `{-}c`. The model's syntax has no negated
register, so the decoder never sees one, and a form has none (`Neg.none`); the meaning is
stated with them all the same. -/
structure Neg where
  a : Bool
  b : Bool
  c : Bool
deriving DecidableEq, Repr

/-- No operand negated. -/
def Neg.none : Neg := ⟨false, false, false⟩

/-- `a.negate ^ b.negate`: "(a*b) is negated if and only if exactly one of a or b is
negated". -/
def Neg.product (n : Neg) : Bool := n.a != n.b

/-- The combinations the section supports: "PTX allows negation of either (a*b) or c", and
"Source operands may not be negated in .po mode". -/
def Neg.supported (po : Bool) (n : Neg) : Bool :=
  if po then !(n.a || n.b || n.c) else !(n.product && n.c)

/-- `signedFinal = isSigned(atype) || isSigned(btype) || (a.negate ^ b.negate) ||
c.negate`. -/
def signedFinal (ta tb : DataType) (n : Neg) : Bool :=
  ta.elem.isSignedInt || tb.elem.isSignedInt || n.product || n.c

/-- The 32-bit type of a sign: `.s32` signed, `.u32` not. -/
def signType (s : Bool) : DataType := if s then .s32 else .u32

/-- The low 64 bits of a number, read as signed or not ("this result is sign-extended if the
final result is signed, and zero-extended otherwise"). -/
def to64 (s : Bool) (v : Int) : Int := ext (signType s) (BitVec.ofInt 64 v)

/-- The sum before the shift, as the pseudocode has it: `tmp = ta * tb`; with `.po` 1 more;
else `~tmp + 1` where the product is negated; else `~c` (of the 32 bits of `c`) and 1 where
`c` is; `c` extended by `signedFinal`. -/
def sumOf (ta tb : DataType) (po : Bool) (n : Neg) {m : Nat} (x : BitVec ta.width)
    (y : BitVec tb.width) (z : BitVec m) : Int :=
  let p := ext ta x * ext tb y
  let s := signType (signedFinal ta tb n)
  if po then p + ext s z + 1
  else if n.product then (-p - 1) + ext s z + 1
  else if n.c then p + ext s (~~~z) + 1
  else p + ext s z

/-- The sum as the text reads: the product negated where exactly one of `a` and `b` is;
`c` with the sign of the intermediate result ("Input c has the same sign as the intermediate
result"), negated where it is; 1 more with `.po`. -/
def textSumOf (ta tb : DataType) (po : Bool) (n : Neg) {m : Nat} (x : BitVec ta.width)
    (y : BitVec tb.width) (z : BitVec m) : Int :=
  let p := ext ta x * ext tb y
  let c := ext (signType (ta.elem.isSignedInt || tb.elem.isSignedInt || n.product)) z
  (if n.product then -p else p) + (if n.c then -c else c) + (if po then 1 else 0)

/-- With `.sat` the clamp by the sign of the final result: `CLAMP(result, S32_MAX, S32_MIN)`
or `CLAMP(result, U32_MAX, U32_MIN)`. -/
def saturate (sat s : Bool) (v : Int) : Int := if sat then Video.clamp (signType s) v else v

/-- **The result** of `vmad.dt.ta.tb{.po}{.sat}` shifted by `k`, with the negates `n`: the
sum (`sumOf`), shifted right by `k` (towards minus infinity), the low 64 bits read by
`signedFinal`, with `.sat` the clamp by `signedFinal`, the low 32 bits. -/
def valueOf (dt ta tb : DataType) (po sat : Bool) (k : Nat) (n : Neg) (x : BitVec ta.width)
    (y : BitVec tb.width) (z : BitVec dt.width) : BitVec dt.width :=
  let s := signedFinal ta tb n
  result dt (saturate sat s (to64 s (sumOf ta tb po n x y z / (2 ^ k : Nat))))

/-- The result as the text reads it: the text's sum, the exact number shifted, with `.sat`
the clamp, the low 32 bits. -/
def textValueOf (dt ta tb : DataType) (po sat : Bool) (k : Nat) (n : Neg)
    (x : BitVec ta.width) (y : BitVec tb.width) (z : BitVec dt.width) : BitVec dt.width :=
  let s := signedFinal ta tb n
  result dt (saturate sat s (textSumOf ta tb po n x y z / (2 ^ k : Nat)))

/-- **Where the section gives two answers**: the text and the pseudocode differ (only with a
negate: `c` of `(u32 * u32) - u32` from `2^31` on, and a sum outside 64 bits). The meaning has
no value there. -/
def twoReadings (dt ta tb : DataType) (po sat : Bool) (k : Nat) (n : Neg)
    (x : BitVec ta.width) (y : BitVec tb.width) (z : BitVec dt.width) : Bool :=
  textValueOf dt ta tb po sat k n x y z != valueOf dt ta tb po sat k n x y z

/-- **What the device computes** (`docs/deviations.md`, the entry of `vmad`), the one rule
that fits every case of `scripts/probes/vmad.py`: `a`, `b` and `c` sign-extended from 32 bits
whatever the types; the product negated where exactly one of `a` and `b` is, `c` where it is;
1 more with `.po`; with `.scale` the shift and the low 64 bits read by `signedFinal`, without
it the number; with `.sat` the clamp by `signedFinal`; the low 32 bits. This is not the model
of the instruction (`valueOf` is): it says where the model has no meaning (`outsideOf`). -/
def deviceOf (dt ta tb : DataType) (po sat : Bool) (k : Nat) (n : Neg) (x : BitVec ta.width)
    (y : BitVec tb.width) (z : BitVec dt.width) : BitVec dt.width :=
  let s := signedFinal ta tb n
  let p := x.toInt * y.toInt
  let t := (if n.product then -p else p) + (if n.c then -z.toInt else z.toInt) +
    (if po then 1 else 0)
  result dt (saturate sat s (if k = 0 then t else to64 s (t / (2 ^ k : Nat))))

/-- **Where the model has no meaning**: the device gives another result than the section
(`deviceOf` and `valueOf` differ). Only with `.sat` or `.scale`. -/
def outsideOf (dt ta tb : DataType) (po sat : Bool) (k : Nat) (x : BitVec ta.width)
    (y : BitVec tb.width) (z : BitVec dt.width) : Bool :=
  deviceOf dt ta tb po sat k .none x y z != valueOf dt ta tb po sat k .none x y z

/-- The result of the form, which has no negate. -/
def value (f : Form) (x : BitVec f.ta.width) (y : BitVec f.tb.width) (z : BitVec f.dt.width) :
    BitVec f.dt.width :=
  valueOf f.dt f.ta f.tb f.po f.sat f.scale .none x y z

/-- Where the device differs from the section for the form (`outsideOf`). -/
def outside (f : Form) (x : BitVec f.ta.width) (y : BitVec f.tb.width) (z : BitVec f.dt.width) :
    Bool :=
  outsideOf f.dt f.ta f.tb f.po f.sat f.scale x y z

/-- Why a program stops where `outside` holds. -/
def outsideReason : String :=
  "vmad: a result the device does not give as the section says: it sign-extends .u32 " ++
    "sources (docs/deviations.md)"

/-- The program: `a`, `b` and `c` are read, and the destination is written with the result
where the device gives the section's; elsewhere the model has no meaning (`outside`). -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.ta f.a
  let y ← Sem.read f.tb f.b
  let z ← Sem.read f.dt f.c
  if outside f x y z then Sem.unsupported outsideReason
  else do
    Sem.write f.dt f.dst (value f x y z)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What the instruction does.** If `a`, `b` and `c` read as `x`, `y` and `z`, the device
gives the section's result there, and the destination can be written, the program has one
behaviour: the destination is set to `value`, nothing else changes, and control goes on to
the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id f.dt f.c s z) (hin : outside f x y z = false)
    (hw : Interp.Writes d id f.dt f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dt f.dst (value f x y z) s)) := by
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (Sem.read f.dt f.c).bind fun z => if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  simp only [hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **Where the device differs, the model has no meaning**: if the sources read as `x`, `y`
and `z` and `outside` holds, the program stops as unsupported, with `outsideReason`, and
changes nothing. -/
theorem behaves_exec_outside {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.ta.width} {y : BitVec f.tb.width} {z : BitVec f.dt.width}
    (ha : Interp.Reads d id f.ta f.a s x) (hb : Interp.Reads d id f.tb f.b s y)
    (hc : Interp.Reads d id f.dt f.c s z) (hout : outside f x y z = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported outsideReason)) := by
  show Interp.Behaves d id ((Sem.read f.ta f.a).bind fun x => (Sem.read f.tb f.b).bind fun y =>
    (Sem.read f.dt f.c).bind fun z => if outside f x y z then Sem.unsupported outsideReason
    else (Sem.write f.dt f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  simp only [hout, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

end Vmad

end Instructions

end PTX
