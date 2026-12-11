module

public import PTXLean.Instructions.Setp
public import PTXLean.Instructions.Half

/-!
# `setp`, half precision (9.7.8.2)

```
setp.CmpOp{.ftz}.f16           p, a, b;
setp.CmpOp.BoolOp{.ftz}.f16    p, a, b, {!}c;
setp.CmpOp{.ftz}.f16x2         p|q, a, b;
setp.CmpOp.BoolOp{.ftz}.f16x2  p|q, a, b, {!}c;
setp.CmpOp.bf16                p, a, b;
setp.CmpOp.BoolOp.bf16         p, a, b, {!}c;
setp.CmpOp.bf16x2              p|q, a, b;
setp.CmpOp.BoolOp.bf16x2       p|q, a, b, {!}c;

.CmpOp  = { eq, ne, lt, le, gt, ge, equ, neu, ltu, leu, gtu, geu, num, nan };
.BoolOp = { and, or, xor };
```

"Compares two values and combines the result with another predicate value by applying a
Boolean operator." For `.f16` and `.bf16`: `t = (a CmpOp b) ? 1 : 0; p = BoolOp(t, c)`. For
`.f16x2` and `.bf16x2`: `fA[0] = a[0:15]; fA[1] = a[16:31]` (and `fB` of `b`),
`t[i] = (fA[i] CmpOp fB[i]) ? 1 : 0`, `p = BoolOp(t[0], c)`, `q = BoolOp(t[1], c)`. Unlike
`setp` of 9.7.7.2, the second destination is not the complement: it is the comparison of
the second element.

| Form | | Checked |
|---|---|---|
| `.f16` (with `.ftz` and without) and `.bf16`, each with the fourteen comparisons | defined: `p` is the comparison of the two values the 16 bits stand for, in binary16 or in the format with 8 exponent bits; with `.ftz` a subnormal operand is a zero of its sign | the device: the probe with every pair of nineteen edges of the format for each of these forty-two forms; random programs |
| `.f16x2` (with `.ftz` and without) and `.bf16x2`, each with the fourteen comparisons | defined: `p` is the comparison of the elements 0 (bits 0 to 15), `q` that of the elements 1 | the same for each of these forty-two forms (eighty-four with the scalar ones), with each of the 361 pairs in element 0 and in element 1, beside another pair in the other element |
| any of these with `.and`, `.or`, `.xor` and a third source `c` or `!c`, or a constant (`.f16`, `.f16x2`) | defined: `p = BoolOp(t[0], c)`, `q = BoolOp(t[1], c)` | the device: the probe with each operator, comparisons that hold and that do not (in a packed type one of each), `c` true and false, complemented, a destination itself, twelve constants; random programs |
| the destinations `p` and the bit bucket alone `_` (`.f16`, `.bf16`), `p\|q`, `p\|_`, `_\|q` (`.f16x2`, `.bf16x2`) | defined: the bit bucket writes nothing | the probe, which reads both predicate registers after each case; random programs for `p`, `p\|q`, `p\|_`, `_\|q`. The bit bucket alone of `.f16` and `.bf16` is the probe's only (thirty cases): the random programs give the scalar forms a predicate register, and the vectors leave it out, as nothing is written |
| a guard | defined (the core skips an instruction whose guard does not hold) | the probe: a guard that holds and one that does not, also negated, for each type |
| the sources: registers of `.f16` or `.b16` for `.f16`, of `.b16` for `.bf16`, of `.b32` for the packed types, components of vector registers of those types, one register as both sources | defined | the probe: each register type, components of `.v2` and `.v4` registers, one register as both sources; random programs (`.b16`, `.b32`, components of the `.v4 .b32` register) |
| a constant third source that is not zero and whose low 32 bits are zero (`0x100000000`) | **refused** (`unsupported`): the spec reads it as true (4.5.3), the device as false, as for `setp` (`docs/deviations.md`, D4) | the probe records what the device gives for five such constants with each operator, for `.f16` and `.f16x2` |
| the same register as both destinations (`p\|p`, the packed types) | **refused** (`unsupported`) as a form: the section does not say which of the two results the register holds. `ptxas` takes it; the device gives the register the first result, `BoolOp(t[0], c)`, as for `setp` | the probe records it, twelve cases |
| a guard with the bit bucket as first destination | **refused** (`unsupported`): `ptxas` crashes on it, as for `setp` (`docs/deviations.md`, A11) | `scripts/probes/instructions.sh` (`setph-guarded-bucket`, `setph-guarded-bucket-first`) shows that `ptxas` does not assemble it (any nonzero exit); the crash was seen by hand on 2026-12-11: `ptxas -arch=sm_120 -o /dev/null` of a kernel with `@%p2 setp.eq.f16 _, %fh, %fh;`, and one with `@%p2 setp.eq.f16x2 _\|%p, %br, %br;`, each ended with "Segmentation fault" and exit status 139 |
| a comparison `lo`, `ls`, `hi`, `hs`; `.ftz` with `.bf16` or `.bf16x2`, or twice; a rounding modifier; two Boolean operators, an operator without `c` or `c` without one; a second type; the pair for `.f16` or `.bf16`; the bit bucket for both; a register of another type or size, a special register, a constant, a variable with an offset as a source; a third source that is not a predicate | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`) |
| a constant as `c` with `.bf16` or `.bf16x2` | invalid: `ptxas` is narrower than the text here ("Arguments mismatch"; it takes a predicate register and its complement), and the model follows it | `ptxas` |
| one destination, or the bit bucket alone, for `.f16x2` or `.bf16x2` | invalid (`STRICTER`): the syntax gives `p\|q` for the packed types. `ptxas` takes it, and the device writes `p` with the first result and nothing for `_` (the probe, eight cases of one destination marked `wider`, and twenty-six of the bit bucket alone, four of them marked `wider`: all run a form the model refuses, compared with that reading and not recorded as vectors) | `ptxas`, the probe |
| `p\|_` for `.f16` or `.bf16` | invalid (`STRICTER`): the syntax gives `p` alone for the scalar types. `ptxas` takes it (and refuses `_\|q` and `p\|q` there) | `ptxas` |
| an `.f16x2` register, or a component of a `.v2 .f16x2` register, as a source of `.f16x2` | invalid (`STRICTER`): "For instruction type `.f16x2`, operands `a` and `b` have type `.b32`". `ptxas` takes it; the device compares its bits as a `.b32` register's (the probe, twelve cases) | `ptxas`, the probe |
| the modifiers in another order than the syntax's (`CmpOp`, `BoolOp`, `.ftz`, the type); `.pred` as a modifier; the name of a device function or of the kernel as a source | invalid (`STRICTER`) | `ptxas` takes each (`units/9.7.8.2.marks`, `scripts/probes/instructions.sh`) |

**The comparisons** are those of `setp` (`Setp.Cmp.onFloat`): "If either operand is NaN, the
result is False" for the ordered ones, `ne` among them, the unordered ones are then true,
`num` is false and `nan` true; `+0` equals `-0`; a signalling NaN is a NaN like a quiet one.
`lo`, `ls`, `hi` and `hs` are not in the `.CmpOp` of this section, and `ptxas` refuses them
("Mismatch between instruction type and comparison qualifier"); the decoder takes the
comparisons `Setp.cmpsOf` gives a floating-point type, which are the fourteen. One element is
compared in its format (`holds`), the format of `.f16` and `.f16x2` binary16, that of `.bf16`
and `.bf16x2` the 16-bit format with 8 exponent bits; a packed type is taken apart as the
rest of the group takes it (`DataType.lane`, element 0 in the low 16 bits). For `.f16` the
comparison is the one `Setp.holds` makes for a 16-bit floating-point type (the tests show
it on the edges).

**`.ftz`** "flushes subnormal inputs to sign-preserving zero", for `.f16` and `.f16x2` only
("`setp.ftz.{f16,f16x2}`"; the syntax has no `.ftz` with the `.bf16` types). So
`setp.gt.ftz.f16` of `0x0001` and 0 is false, and without `.ftz` true.

**The third source** is read as for `setp` (`Setp.isThird`, `Setp.thirdAgrees`): a
predicate register, its complement, or a constant, "zero is False, non-zero is True" (4.5.3),
defined where the device reads it so (D4). A destination as `c` is read before the
instruction writes (the probe, with `p` and `q` as `c`).

**The destinations** are predicate registers, or the bit bucket for one of them: the
section does not name the sink symbol, which 9.3 gives "for some instructions"; `ptxas`
takes it here as it does for `setp`, and the bit bucket writes nothing. One destination for
`.f16` and `.bf16`, the pair for `.f16x2` and `.bf16x2`, as the syntax has them.

**The operands.** "For instruction type `.f16`, operands `a` and `b` have type `.b16` or
`.f16`. For instruction type `.f16x2`, operands `a` and `b` have type `.b32`. For instruction
type `.bf16`, operands `a` and `b` have type `.b16`. For instruction type `.bf16x2`, operands
`a` and `b` have type `.b32`": the list of the group (`Half.operandTypes`), registers or
components of vector registers of those types. A constant is not a source: `ptxas` rejects
every one tried (`0f`, hexadecimal, decimal, an integer), as for the rest of the group.

**What the probe ran.** `scripts/probes/setp-half.py`, on an RTX 5090 with the module
assembled by `ptxas -O0`, compares the device with the section as read in Python, not with
the model: 31,570 cases, every one as the section says but the thirty of D4 and the twelve of
`p|p`, which it records; with the optimizer on (`-O3`) the same.
`scripts/probes/setp-half-vectors.py` writes what the device gives into
`Tests/Instructions/SetpHalfVectors.lean` for the cases in which the instruction is
executed and whose form the model defines, and the model's `results` is checked against
it there. The cases under a guard that does not hold, and those with the bit bucket alone
(of `.f16` and `.bf16` a defined form that writes nothing), are compared with the spec by
the probe only.

**Random programs** are those of `lake exe instrfuzz`, whose generator `genSetpHalf` has the
four types, the fourteen comparisons, `.ftz`, the Boolean operators with a register, its
complement or a constant (`.f16` types), `.b16` and `.b32` registers and components of the
`.v4 .b32` register as sources, the destinations `p`, `p|q`, `p|_`, `_|q` (not the bit
bucket alone), and guards. A program does not record whether a guard held.

**Versions and targets.** "Introduced in PTX ISA version 4.2" and "Requires `sm_53` or
higher": the `.f16` forms name the feature of half-precision arithmetic and comparison
(`halfFeature`, PTX 4.2, `sm_53`; `ptxas` has one feature for both, "f16 arithemetic and
compare instructions"). "`setp.{bf16/bf16x2}` introduced in PTX ISA version 7.8" and
"requires `sm_90` or higher": those forms name the features `setp.bf16` and `setp.bf16x2`,
as `ptxas` calls them ("Feature 'setp.bf16' requires .target sm_90 or higher"; feature rows
in `Instructions/Features.lean`, and `scripts/probes/gating.py`).

**Shared with half-precision `set` (9.7.8.1).** The comparison of one element (`holds`) and
of each element of a type (`compares`) are for that section too, which compares in the same
way and writes the results to a register.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace SetpHalf

open Setp (Cmp BoolOp)

/-- `setp.cmp.t p[|q], a, b`, with `.ftz` if `ftz`, and a Boolean operator with a third
source. `q` is there exactly for the packed types. -/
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

/-- A `setp` is one of this file's: it names a half-precision type among its modifiers. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "setp" && i.mods.any (Half.typeNames.contains ·)

/-- The type is one of the four, `.ftz` goes with it, the comparison is one of the
floating-point ones, and the operands can be read and written. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && !(Half.brain f.t && f.ftz) && (Setp.cmpsOf f.t).contains f.cmp &&
    Sem.canWrite .pred f.p && f.q.all (Sem.canWrite .pred ·) &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b && f.comb.all fun (_, c) => Sem.canRead .pred c

/-- The types with two elements, which have the pair of destinations. -/
def pairs : List DataType := [.f16x2, .bf16x2]

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let cmps := i.mods.filterMap (Setp.cmpNames.lookup ·)
  let bools := i.mods.filterMap (Setp.boolNames.lookup ·)
  let ftzs := i.mods.filter (· == "ftz")
  let rest := i.mods.filter fun m =>
    (Setp.cmpNames.lookup m).isNone && (Setp.boolNames.lookup m).isNone && m != "ftz"
  if rest.any (Setp.rounding.contains ·) then invalid "setp: a rounding modifier"
  else if ftzs.length > 1 then invalid "setp: .ftz twice"
  else
    match cmps, rest with
    | [cmp], [name] =>
      if bools.length > 1 then invalid "setp: two Boolean operators"
      else if !Setp.inOrder i.mods then
        invalid "setp: the modifiers are not in the order of the syntax: CmpOp, BoolOp, .ftz, type"
      else
        match DataType.ofName? name with
        | none   => invalid "setp: not a type"
        | some t =>
          if !Half.types.contains t then invalid "setp: one type is expected"
          else if !ftzs.isEmpty && Half.brain t then
            invalid "setp: .ftz does not go with .bf16 and .bf16x2"
          else if !(Setp.cmpsOf t).contains cmp then
            invalid "setp: a comparison that does not go with the type"
          else
            let third : Except DecodeError (List LOperand × Option (BoolOp × LAtom)) :=
              match bools, i.operands with
              | [], [d, a, b]             => .ok ([d, a, b], none)
              | [op], [d, a, b, .atom c]  =>
                if !(Setp.isThird c && Sem.canRead .pred c) then
                  invalid "setp: the third source is not a predicate"
                else if Half.brain t && isConstant c then
                  -- `ptxas` takes no constant here ("Arguments mismatch").
                  invalid "setp: a constant third source with .bf16 or .bf16x2"
                else .ok ([d, a, b], some (op, c))
              | [], [_, _, _, _]          => invalid "setp: a third source needs a Boolean operator"
              | _, _ => invalid "setp: a destination and two sources are expected, and a \
                          third source with a Boolean operator"
            third.bind fun (ops, comb) =>
              match ops with
              | [d, .atom a, .atom b] =>
                match Setp.dests d with
                | none        => invalid "setp: the destination is not a predicate or a pair"
                | some (p, q) =>
                  if !(Setp.isDest p && q.all Setp.isDest) then
                    invalid "setp: a destination that is not a predicate register"
                  else if p == .bucket && q == some .bucket then
                    invalid "setp: the bit bucket for both destinations"
                  else if q.isSome != pairs.contains t then
                    invalid "setp: one destination for .f16 and .bf16, a pair for .f16x2 \
                      and .bf16x2"
                  else if !(Half.declaredIn (Half.operandTypes t) a &&
                      Half.declaredIn (Half.operandTypes t) b &&
                      Sem.canRead t a && Sem.canRead t b) then
                    invalid "setp: a source does not fit the half-precision type"
                  else if p != .bucket && q == some p then
                    unsupported "setp: the same register as both destinations"
                  else if i.guarded && p == .bucket then
                    unsupported "setp: a guard with the bit bucket as first destination"
                  else if !(comb.all fun (_, c) => Setp.thirdAgrees c) then
                    unsupported "setp: a constant third source of more than 32 bits"
                  else .ok ⟨cmp, !ftzs.isEmpty, t, p, q, a, b, comb⟩
              | _ => invalid "setp: a source that is not a register"
    | [], _ => invalid "setp: a comparison is required"
    | [_], _ => invalid "setp: one type is expected"
    | _, _ => invalid "setp: more than one comparison"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- The feature of `setp.bf16` (PTX 7.8, `sm_90`). -/
def bf16Feature : Feature := ⟨"setp.bf16"⟩

/-- The feature of `setp.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16x2Feature : Feature := ⟨"setp.bf16x2"⟩

/-- What the form needs to be available: its type, and the instruction with that type: for
`.f16` and `.f16x2` the half-precision arithmetic and comparisons (`halfFeature`, `sm_53`);
for the `.bf16` types a feature of its own. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .bf16 then [bf16Feature] else if f.t == .bf16x2 then [bf16x2Feature]
     else [halfFeature])

/-! ## What a comparison says

Also for half-precision `set` (9.7.8.1). -/

/-- An element as the comparison sees it: the value its bits stand for in the format, with
`ftz` a subnormal number a zero of its sign. -/
def input (fmt : FloatFormat) (ftz : Bool) {n : Nat} (v : BitVec n) : FVal :=
  if ftz then flush fmt (fmt.decode v) else fmt.decode v

/-- Whether the comparison holds of element `i` of two operands of type `t`, compared in
the format of `t` (`Setp.Cmp.onFloat`). -/
def holds (c : Cmp) (ftz : Bool) (t : DataType) (x y : BitVec t.width) (i : Nat) : Bool :=
  match formatOf t with
  | some fmt => c.onFloat (input fmt ftz (t.lane x i)) (input fmt ftz (t.lane y i))
  | none     => false

/-- The comparison of each element, element 0 first: `t[0]`, `t[1]` of the section. -/
def compares (c : Cmp) (ftz : Bool) (t : DataType) (x y : BitVec t.width) : List Bool :=
  (List.range t.count).map (holds c ftz t x y)

/-! ## What executing it does -/

/-- The two results of the form, for the bits of the sources and the third source as a
predicate: `BoolOp(t[0], c)` and `BoolOp(t[1], c)`, or `t[0]` and `t[1]` without a Boolean
operator. A scalar type has one element, and the second is not written. -/
def results (f : Form) (x y : BitVec f.t.width) (c : Bool) : Bool × Bool :=
  let r (i : Nat) : Bool :=
    match f.comb with
    | none         => holds f.cmp f.ftz f.t x y i
    | some (op, _) => op.apply (holds f.cmp f.ftz f.t x y i) c
  (r 0, r 1)

/-- The third source as a predicate; false where there is none, which is not read. -/
def third : Option (BoolOp × LAtom) → Prog Eff Bool
  | none        => Prog.pure false
  | some (_, c) => (Sem.read .pred c).bind fun v => Prog.pure (v != 0)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (third f.comb).bind fun c =>
      (Sem.write .pred f.p (BitVec.ofBool (results f x y c).1)).bind fun _ =>
        (match f.q with
         | some d => Sem.write .pred d (BitVec.ofBool (results f x y c).2)
         | none   => Prog.pure ()).bind fun _ => Prog.pure Control.next

section Laws

variable {d : Decls} {id : ThreadId}

/-- The third source of the form, if it has one, reads as a predicate that is `c`; without
one `c` is false. -/
def CombReads (d : Decls) (id : ThreadId) (f : Form) (s : Exec) (c : Bool) : Prop :=
  match f.comb with
  | none        => c = false
  | some (_, a) => ∃ v, Interp.Reads d id .pred a s v ∧ (v != 0) = c

/-- The state after the form wrote its results. -/
def after (id : ThreadId) (f : Form) (x y : BitVec f.t.width) (c : Bool) (s : Exec) : Exec :=
  let s1 := Interp.setDest id .pred f.p (BitVec.ofBool (results f x y c).1) s
  match f.q with
  | none    => s1
  | some dq => Interp.setDest id .pred dq (BitVec.ofBool (results f x y c).2) s1

/-- **What half-precision `setp` does.** If the sources read as `x` and `y`, the third
source (if there is one) as `c`, and the destinations can be written, the program has one
behaviour: the destinations are set to the results, nothing else changes, and control goes
on. -/
theorem behaves_exec {s : Exec} (f : Form) {x y : BitVec f.t.width} {c : Bool}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : CombReads d id f s c) (hp : Interp.Writes d id .pred f.p s)
    (hq : ∀ dq, f.q = some dq → Interp.Writes d id .pred dq s) :
    Interp.Behaves d id (exec f) s (.ok (.next, after id f x y c s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  have h3 : ∀ (k : Bool → Prog Eff Control) out,
      Interp.Behaves d id ((third f.comb).bind k) s out ↔ Interp.Behaves d id (k c) s out := by
    intro k out
    unfold CombReads at hc
    unfold third
    split
    · next h => rw [h] at hc; subst hc; simp only [Prog.pure_bind]
    · next op a h =>
      rw [h] at hc
      obtain ⟨v, hv, rfl⟩ := hc
      rw [Prog.bind_assoc, hv.behaves_bind]; simp only [Prog.pure_bind]
  rw [h3]
  refine (hp.behaves_bind _ _ _).mpr ?_
  unfold after
  cases hfq : f.q with
  | none => exact Interp.behaves_pure _ _
  | some dq =>
    exact (((hq dq hfq).after_setDest _ _ _).behaves_bind _ _ _).mpr (Interp.behaves_pure _ _)

end Laws

end SetpHalf

end Instructions

end PTX
