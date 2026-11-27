module

public import PTXLean.Instructions.Floats

/-!
# `setp` (9.7.7.2)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| the types `.b16` `.b32` `.b64` `.u16` `.u32` `.u64` `.s16` `.s32` `.s64` `.f32` `.f64`; every comparison; `.ftz`; one destination or the pair `p\|q`; a Boolean operator with a third source, also complemented (`!c`) | the half-precision types `.f16`, `.f16x2`, `.bf16`, `.bf16x2` (9.7.8.2), whose forms are checked for validity all the same; `p\|p`, the same register as both destinations; under a guard, the bit bucket as first destination; a constant third source that only has bits above the low 32 |

A comparison is exact, so there is nothing to round and nothing the device may choose.
A floating-point comparison is made on the values the two encodings stand for
(`FloatFormat.decode`): `+0` equals `-0`; with a NaN among the operands the ordered
comparisons, `ne` among them, are false and the unordered ones are true.

`.ftz` "flushes subnormal inputs to sign-preserving zero": an operand below the smallest
normal number of the format is compared as zero (`flush`, in `Instructions/Floats.lean`).

Which comparison goes with which type follows `ptxas`, which is narrower than the text
of the spec in one place: `lo`, `ls`, `hi` and `hs` only go with an unsigned type. The
rest is as the spec says: a bit type has `eq` and `ne` only, and the unordered
comparisons, `num` and `nan` are for floating-point types.

Also as `ptxas` has it: the modifiers come in any order; a source is a register, a
component of a vector register or a constant, not a special register; the third source
is a predicate register, its complement, or a constant; the bit bucket can stand for one
of the two destinations, not for both.

With the same register as both destinations the spec does not say which of the two
results it holds afterwards, so that form is not defined.

Not defined because the device does not do what the spec says (`docs/deviations.md`,
D4): a constant as third source whose low 32 bits are zero and that is not zero, such as
`0x100000000`. The spec makes it true, like every constant that is not zero (4.5.3); the
device reads it as false.

Not defined because the assembler fails (`docs/deviations.md`, A11): a `setp` under a
guard whose first destination is the bit bucket (`@c setp.lt.u32 _, a, b` and
`@c setp.lt.u32 _|q, a, b`) crashes `ptxas`, so no program with it reaches a device.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Setp.lean`); the program against an RTX 5090 on
random programs (`lake exe instrfuzz`), with NaNs, infinities, zeros and subnormal
numbers among the operands.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Setp

/-- The comparisons (`.CmpOp`). -/
inductive Cmp where
  | eq | ne | lt | le | gt | ge
  /-- lower, lower or same, higher, higher or same: for unsigned numbers -/
  | lo | ls | hi | hs
  /-- the unordered comparisons: true if an operand is a NaN -/
  | equ | neu | ltu | leu | gtu | geu
  /-- both operands are numbers -/
  | num
  /-- an operand is a NaN -/
  | nan
deriving DecidableEq, Repr

/-- How the result is combined with the third source (`.BoolOp`). -/
inductive BoolOp where
  | and | or | xor
deriving DecidableEq, Repr

def cmpNames : List (String × Cmp) :=
  [("eq", .eq), ("ne", .ne), ("lt", .lt), ("le", .le), ("gt", .gt), ("ge", .ge),
   ("lo", .lo), ("ls", .ls), ("hi", .hi), ("hs", .hs),
   ("equ", .equ), ("neu", .neu), ("ltu", .ltu), ("leu", .leu), ("gtu", .gtu), ("geu", .geu),
   ("num", .num), ("nan", .nan)]

def boolNames : List (String × BoolOp) := [("and", .and), ("or", .or), ("xor", .xor)]

def rounding : List String := ["rn", "rz", "rm", "rp"]

/-- The types of `setp`. -/
def types : List DataType := [.b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64]

/-- The types of half-precision `setp` (9.7.8.2). -/
def halfTypes : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- The comparisons that go with a type. -/
def cmpsOf (t : DataType) : List Cmp :=
  match t.elem with
  | .bits _  => [.eq, .ne]
  | .uint _  => [.eq, .ne, .lt, .le, .gt, .ge, .lo, .ls, .hi, .hs]
  | .sint _  => [.eq, .ne, .lt, .le, .gt, .ge]
  | .float _ => [.eq, .ne, .lt, .le, .gt, .ge, .equ, .neu, .ltu, .leu, .gtu, .geu, .num, .nan]
  | _        => []

/-- `setp.cmp.t p, a, b` and its variants: `.ftz` if `ftz`; a second destination `q` for
the complement of the comparison; a Boolean operator with a third source. -/
structure Form where
  cmp  : Cmp
  ftz  : Bool
  t    : DataType
  p    : LAtom
  q    : Option LAtom
  a    : LAtom
  b    : LAtom
  comb : Option (BoolOp × LAtom)
deriving DecidableEq, Repr

/-- The operands of the form can be read and written, and the comparison goes with the
type. -/
def Form.typed (f : Form) : Bool :=
  (cmpsOf f.t).contains f.cmp &&
  Sem.canWrite .pred f.p && f.q.all (Sem.canWrite .pred ·) &&
  Sem.canRead f.t f.a && Sem.canRead f.t f.b && f.comb.all fun (_, c) => Sem.canRead .pred c

/-- A destination: a predicate register or the bit bucket. -/
def isDest : LAtom → Bool
  | .reg r none => r.type == ⟨.pred, 1⟩
  | .bucket     => true
  | _           => false

/-- The third source: a predicate register, its complement, or a constant. -/
def isThird : LAtom → Bool
  | .reg r none => r.type == ⟨.pred, 1⟩
  | .notReg _   => true
  | .imm _      => true
  | _           => false

/-- The destinations of an operand `p` or `p|q`. -/
def dests : LOperand → Option (LAtom × Option LAtom)
  | .atom p  => some (p, none)
  | .alt p q => some (p, some q)
  | _        => none

/-- A constant as third source that the device reads as the spec says. A predicate constant
is true if it is not zero (4.5.3). With CUDA 13.2 on an RTX 5090 the third source of
`setp` is cut to 32 bits first: `0x100000000` is read as false, although `mov.pred` and
`selp` read it as true (`scripts/probes/pred-const.ptx`; `docs/deviations.md`, D4). So a
constant is defined here only if both readings agree: it is zero, or its low 32 bits are
not all zero. -/
def thirdAgrees : LAtom → Bool
  | .imm c =>
    match c.int? with
    | some (v, _) => v == 0 || v.setWidth 32 != 0#32
    | none        => true
  | _ => true

/-- The half-precision types that compare two lanes, with a destination for each
(9.7.8.2). -/
def halfPairs : List String := ["f16x2", "bf16x2"]

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let cmps := i.mods.filterMap (cmpNames.lookup ·)
  let bools := i.mods.filterMap (boolNames.lookup ·)
  let ftzs := i.mods.filter (· == "ftz")
  let rest := i.mods.filter fun m =>
    (cmpNames.lookup m).isNone && (boolNames.lookup m).isNone && m != "ftz"
  let ftz := !ftzs.isEmpty
  if rest.any (rounding.contains ·) then invalid "setp: a rounding modifier"
  else if ftzs.length > 1 then invalid "setp: .ftz twice"
  else
    match cmps, rest with
    | [cmp], [name] =>
      if bools.length > 1 then invalid "setp: two Boolean operators"
      else
        let half := halfTypes.contains name
        match DataType.ofName? name with
        | none   => invalid "setp: not a type"
        | some t =>
          if !half && !types.contains t then invalid "setp: a type the instruction does not have"
          else if ftz && !(t == .f32 || name == "f16" || name == "f16x2") then
            invalid "setp: .ftz does not apply to this type"
          else if !(cmpsOf t).contains cmp then
            invalid "setp: a comparison that does not go with the type"
          else
            let third : Except DecodeError (List LOperand × Option (BoolOp × LAtom)) :=
              match bools, i.operands with
              | [], [d, a, b]             => .ok ([d, a, b], none)
              | [op], [d, a, b, .atom c]  =>
                if isThird c && Sem.canRead .pred c then .ok ([d, a, b], some (op, c))
                else invalid "setp: the third source is not a predicate"
              | [], [_, _, _, _]          => invalid "setp: a third source needs a Boolean operator"
              | _, _ => invalid "setp: a destination and two sources are expected, and a \
                          third source with a Boolean operator"
            third.bind fun (ops, comb) =>
              match ops with
              | [d, .atom a, .atom b] =>
                match dests d with
                | none        => invalid "setp: the destination is not a predicate or a pair"
                | some (p, q) =>
                  if !(isDest p && q.all isDest) then
                    invalid "setp: a destination that is not a predicate register"
                  else if p == .bucket && q == some .bucket then
                    invalid "setp: the bit bucket for both destinations"
                  else if half then
                    -- 9.7.8.2: the sources are registers, and there are two destinations
                    -- exactly for the types with two lanes. (`ptxas` also takes one
                    -- destination there.)
                    if !(isRegister a && isRegister b && Sem.canRead t a && Sem.canRead t b) then
                      invalid "setp: a source does not fit the half-precision type"
                    else if q.isSome != halfPairs.contains name then
                      invalid "setp: one destination for .f16 and .bf16, a pair for .f16x2 \
                        and .bf16x2"
                    else unsupported "setp: the half-precision types"
                  else if !(isValue a && isValue b && Sem.canRead t a && Sem.canRead t b) then
                    invalid "setp: a source does not fit the type"
                  else if p != .bucket && q == some p then
                    unsupported "setp: the same register as both destinations"
                  else if i.guarded && p == .bucket then
                    unsupported "setp: a guard with the bit bucket as first destination"
                  else if !(comb.all fun (_, c) => thirdAgrees c) then
                    unsupported "setp: a constant third source of more than 32 bits"
                  else .ok ⟨cmp, ftz, t, p, q, a, b, comb⟩
              | _ => invalid "setp: a source that is not a register or a constant"
    | [], _ => invalid "setp: a comparison is required"
    | [_], _ => invalid "setp: one type is expected"
    | _, _ => invalid "setp: more than one comparison"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-! ## What a comparison says -/

/-- A comparison of two integers. The comparisons that are only for floating-point
numbers do not go with an integer type (`cmpsOf`). -/
def Cmp.onInt (c : Cmp) (x y : Int) : Bool :=
  match c with
  | .eq => x == y
  | .ne => x != y
  | .lt | .lo => decide (x < y)
  | .le | .ls => decide (x ≤ y)
  | .gt | .hi => decide (y < x)
  | .ge | .hs => decide (y ≤ x)
  | _ => false

/-- A comparison of two floating-point values. With a NaN among them an ordered
comparison is false, `ne` too, and an unordered one is true. -/
def Cmp.onFloat (c : Cmp) (x y : FVal) : Bool :=
  let unordered := x.isNaN || y.isNaN
  match c with
  | .eq => x.eq y
  | .ne => !unordered && !x.eq y
  | .lt => x.lt y
  | .le => x.le y
  | .gt => y.lt x
  | .ge => y.le x
  | .equ => unordered || x.eq y
  | .neu => unordered || !x.eq y
  | .ltu => unordered || x.lt y
  | .leu => unordered || x.le y
  | .gtu => unordered || y.lt x
  | .geu => unordered || y.le x
  | .num => !unordered
  | .nan => unordered
  | _ => false

/-- Whether the comparison holds for two operands of type `t`. -/
def holds (c : Cmp) (ftz : Bool) (t : DataType) (x y : BitVec t.width) : Bool :=
  match t.elem with
  | .float k =>
    match k.format? with
    | some fmt =>
      let value (v : BitVec t.width) : FVal :=
        if ftz then flush fmt (fmt.decode v) else fmt.decode v
      c.onFloat (value x) (value y)
    | none => false
  | .sint _ => c.onInt x.toInt y.toInt
  | _       => c.onInt x.toNat y.toNat

def BoolOp.apply : BoolOp → Bool → Bool → Bool
  | .and, x, y => x && y
  | .or, x, y  => x || y
  | .xor, x, y => x != y

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  let t := holds f.cmp f.ftz f.t x y
  -- `p = BoolOp(t, c)` and `q = BoolOp(!t, c)`; without a Boolean operator `t` and `!t`.
  let (p, q) ← match f.comb with
    | none         => pure (t, !t)
    | some (op, c) => do
      let v ← Sem.read .pred c
      pure (op.apply t (v != 0), op.apply (!t) (v != 0))
  Sem.write .pred f.p (BitVec.ofBool p)
  match f.q with
  | some d => Sem.write .pred d (BitVec.ofBool q)
  | none   => pure ()
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- The two results of the form: for the comparison `t` of the operands, `t` and `!t`, or
with a Boolean operator `op` and a third source that reads as `c`, `op t c` and
`op (!t) c`. -/
def results (f : Form) (x y : BitVec f.t.width) (c : Bool) : Bool × Bool :=
  match f.comb with
  | none         => (holds f.cmp f.ftz f.t x y, !holds f.cmp f.ftz f.t x y)
  | some (op, _) => (op.apply (holds f.cmp f.ftz f.t x y) c,
                     op.apply (!holds f.cmp f.ftz f.t x y) c)

/-- The third source of the form, if it has one, reads as a predicate that is `c`. -/
def CombReads (d : Decls) (id : ThreadId) (f : Form) (s : Exec) (c : Bool) : Prop :=
  match f.comb with
  | none        => True
  | some (_, a) => ∃ v, Interp.Reads d id .pred a s v ∧ (v != 0) = c

/-- The state after the form wrote its results. -/
def after (id : ThreadId) (f : Form) (x y : BitVec f.t.width) (c : Bool) (s : Exec) : Exec :=
  match f.q with
  | none    => Interp.setDest id .pred f.p (BitVec.ofBool (results f x y c).1) s
  | some dq =>
    Interp.setDest id .pred dq (BitVec.ofBool (results f x y c).2)
      (Interp.setDest id .pred f.p (BitVec.ofBool (results f x y c).1) s)

/-- **What `setp` does.** If the sources read as `x` and `y`, the third source (if there is
one) as `c`, and the destinations can be written, the program has one behaviour: the
destinations are set to the results, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {x y : BitVec f.t.width} {c : Bool}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : CombReads d id f s c) (hp : Interp.Writes d id .pred f.p s)
    (hq : ∀ dq, f.q = some dq → Interp.Writes d id .pred dq s) :
    Interp.Behaves d id (exec f) s (.ok (.next, after id f x y c s)) := by
  obtain ⟨cmp, ftz, t, p, q, a, b, comb⟩ := f
  replace ha : Interp.Reads d id t a s x := ha
  replace hb : Interp.Reads d id t b s y := hb
  replace hp : Interp.Writes d id .pred p s := hp
  replace hq : ∀ dq, q = some dq → Interp.Writes d id .pred dq s := hq
  cases comb with
  | none =>
    cases q with
    | none =>
      show Interp.Behaves d id ((Sem.read t a).bind fun x => (Sem.read t b).bind fun y =>
        (Sem.write .pred p (BitVec.ofBool (holds cmp ftz t x y))).bind fun _ =>
          Prog.pure Control.next) s _
      rw [ha.behaves_bind, hb.behaves_bind]
      exact (hp.behaves_bind _ _ _).mpr (Interp.behaves_pure _ _)
    | some dq =>
      show Interp.Behaves d id ((Sem.read t a).bind fun x => (Sem.read t b).bind fun y =>
        (Sem.write .pred p (BitVec.ofBool (holds cmp ftz t x y))).bind fun _ =>
          (Sem.write .pred dq (BitVec.ofBool (!holds cmp ftz t x y))).bind fun _ =>
            Prog.pure Control.next) s _
      rw [ha.behaves_bind, hb.behaves_bind]
      exact (hp.behaves_bind _ _ _).mpr
        ((((hq dq rfl).after_setDest _ _ _).behaves_bind _ _ _).mpr (Interp.behaves_pure _ _))
  | some oc =>
    obtain ⟨op, ca⟩ := oc
    obtain ⟨v, hv, rfl⟩ := hc
    cases q with
    | none =>
      show Interp.Behaves d id ((Sem.read t a).bind fun x => (Sem.read t b).bind fun y =>
        (Sem.read .pred ca).bind fun v =>
          (Sem.write .pred p (BitVec.ofBool (op.apply (holds cmp ftz t x y) (v != 0)))).bind
            fun _ => Prog.pure Control.next) s _
      rw [ha.behaves_bind, hb.behaves_bind, hv.behaves_bind]
      exact (hp.behaves_bind _ _ _).mpr (Interp.behaves_pure _ _)
    | some dq =>
      show Interp.Behaves d id ((Sem.read t a).bind fun x => (Sem.read t b).bind fun y =>
        (Sem.read .pred ca).bind fun v =>
          (Sem.write .pred p (BitVec.ofBool (op.apply (holds cmp ftz t x y) (v != 0)))).bind
            fun _ =>
              (Sem.write .pred dq
                (BitVec.ofBool (op.apply (!holds cmp ftz t x y) (v != 0)))).bind fun _ =>
                  Prog.pure Control.next) s _
      rw [ha.behaves_bind, hb.behaves_bind, hv.behaves_bind]
      exact (hp.behaves_bind _ _ _).mpr
        ((((hq dq rfl).after_setDest _ _ _).behaves_bind _ _ _).mpr (Interp.behaves_pure _ _))

end Laws

end Setp

end Instructions

end PTX
