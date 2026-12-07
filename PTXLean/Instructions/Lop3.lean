module

public import PTXLean.Instructions.LogicShift

/-!
# `lop3` (9.7.9.6)

```
lop3.b32 d, a, b, c, immLut;
lop3.BoolOp.b32 d|p, a, b, c, immLut, q;

.BoolOp   = { .or , .and };
```

"Compute bitwise logical operation on inputs a, b, c and store the result in destination
d." The operation is given by `immLut`, "an integer constant that can take values from 0 to
255": for an operation `F`, `immLut = F(0xF0, 0xCC, 0xAA)`. Bit `k` of those three
constants is bit 2, 1 and 0 of `k`, so bit `i` of `d` is the bit of `immLut` at
`4·aᵢ + 2·bᵢ + cᵢ` (`value`). With `.BoolOp`, "p = (d != 0) BoolOp q"; "the sink symbol '_'
may be used in place of the destination operand d when .BoolOp qualifier is specified".

| Form | | Checked |
|---|---|---|
| `lop3.b32 d, a, b, c, immLut` | defined: for each bit, the bit of `immLut` the three bits of the sources select | the device: random programs, and the probe (every one of the 256 tables) |
| `lop3.and.b32 d\|p, a, b, c, immLut, q`, `lop3.or.b32 d\|p, …` | defined: `d` as above, and `p = (d != 0) and q`, or `or` | the device: random programs, and the probe |
| the same with `_\|p`, the bit bucket for `d` | defined: only `p` is written | the device: random programs, and the probe |
| `lop3.b32` under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `and`, `or`, `xor` and `not`: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `lop3`: where the guard is false, the second component of a `.v2` register gets the value of the first. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

The form is a file's own: three sources of `.b32`, the table, and with `.BoolOp` the pair
`d|p` and `q`. It uses `LogicShift.typeOf` for the type and `LogicShift.operands` for `d`,
`a`, `b` and `c` of the form without `.BoolOp`; `LogicShift.lean` is not changed.

The probe is `scripts/probes/lop3.py`, run on an RTX 5090 with the module assembled by
`ptxas -O0`. It compares the device with the section as read in Python, not with the
model, and reads back `d` and `p` where there are both. `scripts/probes/lop3-vectors.py`
writes what the device gives into `Tests/Instructions/Lop3Vectors.lean` for the cases of
the probe in which the instruction is executed and whose form the model defines: those
without a guard, and those under a guard that holds with a register or the bit bucket as
destination. There the model's results, `d` and `p`, are checked against every row, a
constant read as the model reads it (`Const.toBits?`). It leaves out the cases under a
guard that does not hold, although the model defines them where the destination is a
register or the bit bucket (nothing is written): for those the probe compares the device
with the spec only, `d` and `p` keep their values. And it leaves out every case with a
component as destination under a guard, which is refused. `Tests/Instructions/Lop3.lean`
has examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has
both forms, tables drawn at random from the 256, registers of `.b32`, `.u32`, `.s32` and `.f32` (it has no
`.f16x2` register, which the probe runs), components of the `.v4 .u32` register and
constants as sources, a component as destination without `.BoolOp`, the bit bucket, `q` a
register or a constant, and guards.

**A guard that does not hold** is compared with the spec by the probe, with a register,
the destination as a source, and the bit bucket as `d`, with and without `.BoolOp`, and not
with the model: the random programs have `lop3` under a guard, plain and negated, on a
predicate whose value the program computes, and a program that contains such a `lop3`
ends in the same state in the model and on the device; a program does not record whether a
guard held. The kernel stepped in `Tests/Instructions/Lop3.lean` has one `lop3` under a
guard that does not hold; it was not run on the device.

**The operands.** A `.b32` operand is a register of any fundamental type of 32 bits, or a
component of a vector register of such a type (5.2.1). What the probe ran: registers of
`.b32`, `.u32`, `.s32`, `.f32` and `.f16x2`, as destination and as sources, of one type and
mixed; the destination as a source. `p` is a predicate register; `q` a predicate register,
`p` itself among them, or a constant.

**Constants.** An integer constant as a source "is converted to the appropriate size based
on the data or instruction type at its use" (4.5.1): its low 32 bits; a floating-point
constant is a source where it has 32 bits (`0f...`), as its bits (4.5). The probe has
negative constants, constants with bits above 32, `WARP_SZ` and `0f` constants as each
source, and all three sources constants. `immLut` is an integer constant: a constant
expression is one (4.5), `WARP_SZ` too, and the probe ran it written in hexadecimal,
decimal, octal, binary, with `U` and as expressions. `q` may be a constant: "integer
constants are allowed and are interpreted as in C, i.e., zero values are False and
non-zero values are True" (4.5). The device reads `q` that way for the twelve constants of
the probe, among them ones whose low 32 bits are zero, unlike the third source of `setp`
(`docs/deviations.md`, D4).

**Versions and targets** (`Instructions/Features.lean`). `lop3`: "introduced in PTX ISA
version 4.3", "requires `sm_50` or higher"; `.BoolOp`: "introduced in PTX ISA version 8.2",
"requires `sm_70` or higher". `scripts/probes/lop3-targets.py` asks `ptxas` for a kernel
with each form under PTX 4.2, 4.3, 7.0, 8.1, 8.2 and 9.2 with the targets `sm_37`, `sm_50`,
`sm_52`, `sm_60`, `sm_70`, `sm_75`, `sm_90` and `sm_120`, the module naming the target and
assembled for `sm_120` (the `ptxas` at hand assembles for nothing below `sm_75`); it
agrees with the spec on every one, and `Tests/Instructions/Lop3.lean` has the model's
answers for the same grid, which are the same.

**Where this follows `ptxas`, which is narrower than the text of the section**: in the pair
`d|p`, `d` is not a component of a vector register (`ptxas`: "Parsing error near '|'").
A special register is not a source or `q`, which the spec says itself: special registers
are "accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `.BoolOp` after the type
(`lop3.b32.and`, `lop3.b32.or`), which the syntax of the section writes before it
(`lop3.BoolOp.b32`) and no example of the section has after it; every other order or
repetition of the modifiers `ptxas` refuses as well. The bit bucket as the destination
of the form without `.BoolOp`, which the section allows "when .BoolOp qualifier is
specified"; `immLut` outside 0 to 255 (256, -1, `0x100000040`); `!q`, the complement of a
predicate register, as `q`: the syntax of the section has no `{!}` before `q`, which the
spec writes where a complement is an operand (`{!}c` of `setp`, 9.7.7.2; `{!}a` of `vote`,
9.7.15.9); and the address of a variable with an offset (`g+4`), the name of a device
function or the name of the kernel as a source, which the spec gives to `mov` (9.7.10.3).
Each is a probe of `scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes
of these forms was not looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on (`lop3.py -O3`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Lop3

/-- `.BoolOp`: how the predicate result combines `d != 0` with `q`. -/
inductive BoolOp where
  | and | or
deriving DecidableEq, Repr

def boolNames : List (String × BoolOp) := [("and", .and), ("or", .or)]

def BoolOp.apply : BoolOp → Bool → Bool → Bool
  | .and, x, y => x && y
  | .or, x, y  => x || y

/-- `lop3.b32 dst, a, b, c, lut`, and with `.BoolOp` (`comb = some (op, p, q)`)
`lop3.op.b32 dst|p, a, b, c, lut, q`. With `.BoolOp` the destination `dst` may be the bit
bucket. -/
structure Form where
  dst  : LAtom
  a    : LAtom
  b    : LAtom
  c    : LAtom
  lut  : BitVec 8
  comb : Option (BoolOp × LAtom × LAtom)
deriving DecidableEq, Repr

/-- The operands of the form can be read and written: the sources and the destination
with `.b32`, the predicate result and `q` with `.pred`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .b32 f.dst && Sem.canRead .b32 f.a && Sem.canRead .b32 f.b &&
    Sem.canRead .b32 f.c &&
    f.comb.all fun (_, p, q) => Sem.canWrite .pred p && Sem.canRead .pred q

/-- `immLut`: "an integer constant that can take values from 0 to 255". -/
def lut? : LAtom → Option (BitVec 8)
  | .imm c =>
    match c.int? with
    | some (v, _) => if v.toNat < 256 then some (v.setWidth 8) else none
    | none        => none
  | _ => none

/-- A predicate register. -/
def isPredReg : LAtom → Bool
  | .reg r none => r.type == ⟨.pred, 1⟩
  | _           => false

/-- The destination of the pair `d|p`: a register of the size of `.b32`, or the bit
bucket ("the sink symbol '_' may be used in place of the destination operand d when
.BoolOp qualifier is specified"). Not a component of a vector register, which `ptxas` does
not take in a pair ("Parsing error near '|'"). -/
def isPairDest : LAtom → Bool
  | .reg r none => Sem.canWrite .b32 (.reg r none)
  | .bucket     => true
  | _           => false

/-- `q`: a predicate register, or a constant that is read as a predicate (4.5: "integer
constants are allowed and are interpreted as in C"). -/
def isQ (q : LAtom) : Bool :=
  (isPredReg q || isConstant q) && Sem.canRead .pred q

/-- Which form an instruction is. Everything that makes an instruction invalid is tested
before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let bools := i.mods.filterMap (boolNames.lookup ·)
  let rest := i.mods.filter fun m => (boolNames.lookup m).isNone
  if bools.length > 1 then invalid "lop3: more than one Boolean operation"
  else if i.mods.head? == some "b32" && !bools.isEmpty then
    -- `ptxas` takes `lop3.b32.or`; the syntax of the section has `lop3.BoolOp.b32` only.
    invalid "lop3: .BoolOp comes before the type"
  else
    (LogicShift.typeOf "lop3" [.b32] rest).bind fun _ =>
      match bools, i.operands with
      | [], [.atom d, .atom a, .atom b, .atom c, .atom l] =>
        match lut? l with
        | none     => invalid "lop3: immLut is an integer constant from 0 to 255"
        | some lut =>
          (LogicShift.operands "lop3" .b32 i.guarded d [a, b, c]).bind fun _ =>
            .ok ⟨d, a, b, c, lut, none⟩
      | [op], [.alt d p, .atom a, .atom b, .atom c, .atom l, .atom q] =>
        match lut? l with
        | none     => invalid "lop3: immLut is an integer constant from 0 to 255"
        | some lut =>
          if !isPairDest d then
            invalid "lop3: d of d|p is a register of the size of .b32, or the bit bucket"
          else if !isPredReg p then invalid "lop3: p of d|p is a predicate register"
          else if !([a, b, c].all fun x => isValue x && Sem.canRead .b32 x) then
            invalid "lop3: a source is a register of the size of the type, or a constant"
          else if !isQ q then invalid "lop3: q is a predicate register or a constant"
          else .ok ⟨d, a, b, c, lut, some (op, p, q)⟩
      | [], _ => invalid "lop3: d, a, b, c and immLut are expected"
      | _, _ => invalid "lop3: with .BoolOp, d|p, a, b, c, immLut and q are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `lop3`: "introduced in PTX ISA version 4.3", "requires `sm_50` or
higher". -/
def feature : Feature := ⟨"lop3"⟩

/-- The feature of `.BoolOp`: "support for .BoolOp qualifier introduced in PTX ISA version
8.2", "qualifier .BoolOp requires `sm_70` or higher". -/
def boolOpFeature : Feature := ⟨"lop3.BoolOp"⟩

/-- What the form needs to be available: its type, `lop3`, and with `.BoolOp` that. -/
def features (f : Form) : List Feature :=
  DataType.b32.feature?.toList ++ [feature] ++ (if f.comb.isSome then [boolOpFeature] else [])

/-! ## What it computes -/

/-- The bits that are set in the minterm `k` of three inputs: bit `i` is set where bit `i`
of `x`, `y`, `z` are the bits 2, 1 and 0 of `k`. -/
def minterm {w : Nat} (k : Nat) (x y z : BitVec w) : BitVec w :=
  (if k / 4 % 2 == 1 then x else ~~~x) &&& (if k / 2 % 2 == 1 then y else ~~~y) &&&
    (if k % 2 == 1 then z else ~~~z)

/-- **The logical operation of `immLut`** on three inputs, bit by bit: "for a logical
operation F(a, b, c) the value of immLut can be computed by applying the same operation to
three predefined constant values", `ta = 0xF0`, `tb = 0xCC`, `tc = 0xAA`. Bit `k` of those
three is bit 2, 1 and 0 of `k`, so bit `k` of `immLut` is `F` of the inputs whose bits are
those of `k`; and `F(a, b, c)` sets bit `i` where the bit of `immLut` at `4·aᵢ + 2·bᵢ + cᵢ`
is set: the union of the minterms whose bit of `immLut` is set. -/
def value {w : Nat} (lut : BitVec 8) (x y z : BitVec w) : BitVec w :=
  [0, 1, 2, 3, 4, 5, 6, 7].foldl
    (fun acc k => if lut.getLsbD k then acc ||| minterm k x y z else acc) 0

/-- The predicate result: "p = (d != 0) BoolOp q". -/
def predicate (op : BoolOp) (d : BitVec 32) (q : Bool) : Bool := op.apply (d != 0) q

/-- The program: the three sources are read, and `q` with `.BoolOp`; then the result is
written to `d`, and with `.BoolOp` the predicate result to `p`. -/
def exec (f : Form) : Prog Eff Control :=
  match f.comb with
  | none => do
    let x ← Sem.read .b32 f.a
    let y ← Sem.read .b32 f.b
    let z ← Sem.read .b32 f.c
    Sem.write .b32 f.dst (value f.lut x y z)
    pure .next
  | some (op, p, q) => do
    let x ← Sem.read .b32 f.a
    let y ← Sem.read .b32 f.b
    let z ← Sem.read .b32 f.c
    let u ← Sem.read .pred q
    Sem.write .b32 f.dst (value f.lut x y z)
    Sem.write .pred p (BitVec.ofBool (predicate op (value f.lut x y z) (u != 0)))
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- `q` of the form, if it has `.BoolOp`, reads as a predicate that is `c`. -/
def QReads (d : Decls) (id : ThreadId) (f : Form) (s : Exec) (c : Bool) : Prop :=
  match f.comb with
  | none           => True
  | some (_, _, q) => ∃ v, Interp.Reads d id .pred q s v ∧ (v != 0) = c

/-- The predicate result of the form, if it has `.BoolOp`, can be written. -/
def PWrites (d : Decls) (id : ThreadId) (f : Form) (s : Exec) : Prop :=
  match f.comb with
  | none           => True
  | some (_, p, _) => Interp.Writes d id .pred p s

/-- The state after the form wrote its results, for sources `x`, `y`, `z` and `q` read as
`c`. -/
def after (id : ThreadId) (f : Form) (x y z : BitVec 32) (c : Bool) (s : Exec) : Exec :=
  match f.comb with
  | none => Interp.setDest id .b32 f.dst (value f.lut x y z) s
  | some (op, p, _) =>
    Interp.setDest id .pred p (BitVec.ofBool (predicate op (value f.lut x y z) c))
      (Interp.setDest id .b32 f.dst (value f.lut x y z) s)

/-- **What `lop3` does.** If the sources read as `x`, `y` and `z`, `q` (with `.BoolOp`) as
`c`, and the destinations can be written, the program has one behaviour: `d` is set to
`value f.lut x y z`, with `.BoolOp` `p` to `(d != 0) BoolOp c`, nothing else changes, and
control goes on to the next instruction. -/
theorem behaves_exec {s : Exec} (f : Form) {x y z : BitVec 32} {c : Bool}
    (ha : Interp.Reads d id .b32 f.a s x) (hb : Interp.Reads d id .b32 f.b s y)
    (hc : Interp.Reads d id .b32 f.c s z) (hq : QReads d id f s c)
    (hw : Interp.Writes d id .b32 f.dst s) (hp : PWrites d id f s) :
    Interp.Behaves d id (exec f) s (.ok (.next, after id f x y z c s)) := by
  obtain ⟨dst, a, b, cc, lut, comb⟩ := f
  replace ha : Interp.Reads d id .b32 a s x := ha
  replace hb : Interp.Reads d id .b32 b s y := hb
  replace hc : Interp.Reads d id .b32 cc s z := hc
  replace hw : Interp.Writes d id .b32 dst s := hw
  cases comb with
  | none =>
    show Interp.Behaves d id ((Sem.read .b32 a).bind fun x => (Sem.read .b32 b).bind fun y =>
      (Sem.read .b32 cc).bind fun z =>
        (Sem.write .b32 dst (value lut x y z)).bind fun _ => Prog.pure Control.next) s _
    rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
    exact (hw.behaves_bind _ _ _).mpr (Interp.behaves_pure _ _)
  | some opq =>
    obtain ⟨op, p, q⟩ := opq
    obtain ⟨v, hv, rfl⟩ := hq
    replace hp : Interp.Writes d id .pred p s := hp
    show Interp.Behaves d id ((Sem.read .b32 a).bind fun x => (Sem.read .b32 b).bind fun y =>
      (Sem.read .b32 cc).bind fun z => (Sem.read .pred q).bind fun u =>
        (Sem.write .b32 dst (value lut x y z)).bind fun _ =>
          (Sem.write .pred p (BitVec.ofBool (predicate op (value lut x y z) (u != 0)))).bind
            fun _ => Prog.pure Control.next) s _
    rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hv.behaves_bind]
    exact (hw.behaves_bind _ _ _).mpr
      (((hp.after_setDest _ _ _).behaves_bind _ _ _).mpr (Interp.behaves_pure _ _))

end Laws

end Lop3

end Instructions

end PTX
