module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.CompareSelect

/-!
# `setp` (9.7.7.2)

```
setp.CmpOp{.ftz}.type         p[|q], a, b;
setp.CmpOp.BoolOp{.ftz}.type  p[|q], a, b, {!}c;

.CmpOp  = { eq, ne, lt, le, gt, ge, lo, ls, hi, hs, equ, neu, ltu, leu, gtu, geu, num, nan };
.BoolOp = { and, or, xor };
.type   = { .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64 };
```

"Compares two values and combines the result with another predicate value by applying a
Boolean operator. This result is written to the first destination operand. A related value
computed using the complement of the compare result is written to the second destination
operand": `t = (a CmpOp b) ? 1 : 0; p = BoolOp(t, c); q = BoolOp(!t, c)`. "The sink symbol
'_' may be used in place of any one of the destination operands."

| Form | | Checked |
|---|---|---|
| `.b16`, `.b32`, `.b64` with `eq`, `ne` | defined: the bits are equal, or not | the device: random programs, and the probe with every pair of eight edges of each type |
| `.u16`, `.u32`, `.u64` with `eq`, `ne`, `lt`, `le`, `gt`, `ge`, `lo`, `ls`, `hi`, `hs` | defined: the comparison of the two unsigned numbers; `lo`, `ls`, `hi`, `hs` are `lt`, `le`, `gt`, `ge` | the same, for each of the thirty forms |
| `.s16`, `.s32`, `.s64` with `eq`, `ne`, `lt`, `le`, `gt`, `ge` | defined: the comparison of the two signed numbers | the same, for each of the eighteen forms |
| `.f32` (with `.ftz` and without) and `.f64` with the fourteen floating-point comparisons | defined: the comparison of the values the bits stand for; with `.ftz` a subnormal operand is a zero of its sign | the device: random programs, and the probe with every pair of nineteen edges of the type, for each of the forty-two forms |
| any of these with `.and`, `.or`, `.xor` and a third source `c` or `!c` | defined: `p = BoolOp(t, c)`, `q = BoolOp(!t, c)` | the device: random programs, and the probe with each operator, a comparison that holds and one that does not, `c` true and false, complemented, a constant, and either destination itself |
| one destination, the pair `p\|q`, `p\|_`, `_\|q`, `_` | defined: `p` gets the first result, `q` the second, the bit bucket nothing | the device: random programs for `p`, `p\|q`, `p\|_` and `_\|q`, and the probe for all five, which reads both predicate registers after each case; the bit bucket alone only the probe (the generator does not write it, and the vectors leave it out: nothing is written) |
| any of them under a guard | defined (the core skips an instruction whose guard does not hold) | the probe: a guard that holds and one that does not, also negated |
| a constant third source that is not zero and whose low 32 bits are zero (`0x100000000`) | **refused** (`unsupported`): the spec reads it as true (4.5.3), the device as false (`docs/deviations.md`, D4) | the probe records what the device gives for five such constants with each operator |
| the same register as both destinations (`p\|p`) | **refused** (`unsupported`) as a form, whatever the operands: the section does not say which of the two results the register holds. It is refused also where the two results are equal (`setp.eq.or.u32 %p\|%p, %r, %r, 1`, both true). `ptxas` takes it without a warning. Seen on the device, of a form that is not defined: the register gets the first result, `BoolOp(t, c)`, also where that is neither the bare comparison nor the second result (`setp.lt.xor.u32 %p\|%p, a, b, 1` with `a < b` gives false) | the probe records what the device gives, for thirteen cases |
| a guard with the bit bucket as first destination (`@g setp.lt.u32 _, a, b`, `@g setp.lt.u32 _\|q, a, b`) | **refused** (`unsupported`): `ptxas` crashes on it (`docs/deviations.md`, A11), so no program with it reaches a device | `ptxas` (`scripts/probes/instructions.sh`) |
| `.f16`, `.f16x2`, `.bf16`, `.bf16x2` | **not defined** (`unsupported`): half-precision `setp` is section 9.7.8.2, a unit of its own. Its forms are told apart from what is not PTX all the same: the floating-point comparisons only, `.ftz` with `.f16` and `.f16x2` only, registers of the type as sources, one destination for a scalar type and the pair for a type with two lanes, and the modifiers in the order of its syntax, which is that of this section | `ptxas` |

The types are those of the group, `CompareSelect.types` (`Instructions/CompareSelect.lean`);
the comparisons, the form, its decoder and its program are this file's.

**The comparisons.** Which comparison goes with which type is what the Notes say. "The
signed and unsigned comparison operators are eq, ne, lt, le, gt, ge. For unsigned values,
the comparison operators lo, ls, hi, and hs for lower, lower-or-same, higher, and
higher-or-same may be used instead of lt, le, gt, ge, respectively. The untyped, bit-size
comparisons are eq and ne." The unordered comparisons, `num` and `nan` are those of the
Floating Point Notes. So `lo`, `ls`, `hi` and `hs` go with an unsigned type only, a bit type
has `eq` and `ne` only, and the unordered comparisons, `num` and `nan` go with `.f32` and
`.f64` only. The syntax block alone gives every comparison with every type; `ptxas` refuses
what the Notes rule out ("Mismatch between instruction type and comparison qualifier"),
and so does the decoder (`cmpsOf`). The type says whether `a` and `b` are signed, not the
declared type of their registers: `setp.lt.s32` of `0xffffffff` and 1 is true (-1 < 1),
and `setp.lt.u32` of the same bits is false.

**Floating point.** A comparison is exact, so there is nothing to round and nothing the
device may choose. It is made on the values the two encodings stand for
(`FloatFormat.decode`): `+0` equals `-0`, and minus infinity is below every number. "If
either operand is NaN, the result is False" for the ordered comparisons, `ne` among them;
the unordered ones are then true, `num` is false and `nan` true. A signalling NaN is a NaN
like a quiet one, of either sign. `.ftz` "flushes subnormal inputs to sign-preserving
zero": an operand below the smallest normal number is compared as a zero (`flush`, in
`Instructions/Floats.lean`); so `setp.gt.ftz.f32` of `0x00000001` and 0 is false and
`setp.gt.f32` of the same is true. "Modifier .ftz applies only to .f32 comparisons": with
another type it is not PTX, and `ptxas` refuses it.

**The third source.** `c` is a predicate register, its complement `!c`, or a constant,
which "is interpreted as a predicate: zero is False, non-zero is True" (4.5.3): `{!}c` and
"operands p, q, and c have type .pred" are the section's. It may be one of the
destinations: `c` is read before the instruction writes, so `setp.lt.or.u32 p|q, a, b, q`
uses the value `q` had. The device does that (the probe, `c` as `p` and as `q`). A
constant is read as the spec says where the device agrees (D4): zero, or with a bit among
its low 32.

**The destinations.** A predicate register, or the bit bucket for one of them: for `p`
alone (`_`), for the first of the pair (`_|q`) or for the second (`p|_`). For both (`_|_`)
it is not PTX: the sink symbol stands for "any one of the destination operands", and
`ptxas` refuses it.

**The modifiers** stand in the order of the syntax: the comparison, the Boolean operator,
`.ftz`, the type, each once. Another order is not PTX for the decoder (`inOrder`).

**Where this follows the spec, and `ptxas` takes more**: the modifiers in another order
(`setp.u32.eq`, `setp.ftz.lt.f32`, `setp.lt.f32.ftz`, `setp.and.lt.u32`,
`setp.lt.u32.and`, `setp.lt.ftz.and.f32`); `.pred` among the modifiers, once or twice and
anywhere (`setp.eq.pred.u32`, `setp.pred.eq.u32`, `setp.eq.u32.pred`,
`setp.eq.pred.pred.u32`); the address of a variable with an offset (`g+4`) and the name
of a device function or of the kernel as `a` or `b`, which the spec gives to the memory
instructions, to `call` and to `mov` (6.4.1, 6.4.4); and a single-precision constant
(`0f3f800000`) where `.f64` is expected, which the device then compares as its 32 bits
zero-extended, a subnormal double, and not as the number it stands for:
`setp.eq.f64 p|q, x, 0f3F800000` holds for `x` with the bits `0x000000003F800000` and not for
`x` 1.0, and the same with `0f3F000000` and 0.5 (the probe, four cases). Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`, and those the sweep tries are marks of
it (`units/9.7.7.2.marks`). What the device does with the other forms of this list was not
looked at.

**Where this follows `ptxas`, which is narrower than the text of the section**: nowhere
this unit found. A special register is not a source, which the spec says itself: special
registers are "accessed through mov or cvt instructions" (chapter 10). A variable with an
offset or a function name as `c` is not PTX, and `ptxas` refuses it too.

**The operands.** `a` and `b` are registers of the type, of another type of its size that
5.2.1 makes compatible (a bit-size type with any type of its size, an unsigned type with
the signed one), components of a vector register of such a type, or constants of the type:
an integer for an integer or bit-size type, its low bits ("converted to the appropriate
size", 4.5.1), and a floating-point constant for `.f32` and `.f64` (`Const.toBits?`: a
double is rounded to a single for `.f32`, and a NaN stays a NaN).

**What the probe ran.** `scripts/probes/setp.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the model.
It reads both predicate registers `p` and `q` after each case. Before the case each is set
to the complement of what the section gives for it, so that a write shows, and so does a
missing one; except where a destination is also the third source, where the value before
is the complement of the bare comparison for `p` and the comparison for `q`, and the result
can equal it (`setp.lt.and.u32 p|q, a, b, p` with `a < b` starts with `p` false and gives
false). For each operator, with `p` as `c` and with `q` as `c`, four of the eight cases
show the write to `p` and four the write to `q`.
For each of the ninety-six forms without a Boolean operator (each comparison with each
type it goes with, and `.ftz` with `.f32`), every pair of the edges of the type as `a` and
`b` from registers: for an integer type of `n` bits 0, 1, 2, `2^(n-1) - 1`, `2^(n-1)`,
`2^(n-1) + 1`, `2^n - 2` and `2^n - 1`, which meet where the signed and the unsigned
comparison differ; for `.f32` and `.f64` both zeros, 1, -1, 2, the smallest and the largest
subnormal number of either sign, the smallest normal number of either sign, the largest
finite number of either sign, both infinities, a quiet NaN of either sign and a signalling
NaN of either sign. Each Boolean operator with eight pairs of sources for seven forms of six
types, for which the comparison holds and for which it does not, with `c` a register that
is true or false, its complement, `p` or `q` itself, and twelve constants (those of `scripts/probes/pred-const.ptx`); the destinations
`p`, `p|q`, `p|_`, `_|q` and `_`, reading both predicate registers after each case, so that
a destination that is not named shows that it kept its value; a guard that holds, one that
does not, and both negated; integer constants as `a` and `b` within the type and beyond it,
negative ones and `WARP_SZ`, and floating-point constants (`0f`, `0d` and decimal, among
them NaNs, a signalling double NaN for `.f32`, a subnormal number, an infinity, a double
below the smallest single, and one that is the smallest subnormal single), with `.ftz` and
without; registers of the other types of the
size as sources, and components of a `.v2` register; the same register as both
destinations; a single-precision constant with `.f64`; and the two examples of the section.
That is 19,732 cases, and the device gives what the section says for every one but the
fifteen of D4; for the thirteen of `p|p`, of which the section says nothing, it gives the
register the first result; for the four of `0f` with `.f64` it compares the constant's bits
zero-extended. With the optimizer
on (`setp.py -O3`) it gives the same. `scripts/probes/setp-vectors.py` writes what the
device gives into `Tests/Instructions/SetpVectors.lean` for the cases in which the
instruction is executed and whose form the model defines: 19,010 rows, each a pair of
sources, a third source and the two results, against which the model's `results` is
checked. `Tests/Instructions/Setp.lean` has examples chosen by hand, and one for each case
of `setp` in `scripts/probes/instructions.sh`.

**Random programs** are those of `lake exe instrfuzz`, whose generator `genSetp` has every
type and every comparison that goes with it, registers, components of the `.v4 .u32`
register and constants as sources (the floating-point ones among them NaNs, infinities,
zeros and subnormal numbers), one destination, the pair, and the bit bucket first and
second (not the bit bucket alone), a Boolean operator with a predicate register, its complement or a constant, `.ftz`,
and guards. Not generated, because not defined: the same register as both destinations, a
guard with the bit bucket first, and the constants of D4. A program does not record whether
a guard held, so these programs do not show that a guard that does not hold was compared;
the probe compares it with the spec.

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "setp with .f64 source
type requires sm_13 or higher": a form names its type as a feature, and `.f64` is a type
from PTX 1.0 on `sm_13` and later (`Instructions/Features.lean`, `typeAvailability`). There
is no row for `setp` in the feature table. Asked of `ptxas` for PTX 9.2 and `sm_120` only.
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

/-- The types of `setp`: those of the group (`CompareSelect.types`). -/
def types : List DataType := CompareSelect.types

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

/-- Where a modifier stands in the syntax, `setp.CmpOp{.BoolOp}{.ftz}.type`: 0 for a
comparison, 1 for a Boolean operator, 2 for `.ftz`, 3 for anything else (the type). -/
def place (m : String) : Nat :=
  if (cmpNames.lookup m).isSome then 0
  else if (boolNames.lookup m).isSome then 1
  else if m == "ftz" then 2
  else 3

/-- The modifiers stand in the order of the syntax. With one comparison, one type and at
most one of the others, that is the order `CmpOp`, `BoolOp`, `.ftz`, type. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (m, n) => place m ≤ place n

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
      else if !inOrder i.mods then
        invalid "setp: the modifiers are not in the order of the syntax: CmpOp, BoolOp, .ftz, type"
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
