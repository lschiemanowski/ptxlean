module

public import PTXLean.Instructions.Address

/-!
# `createpolicy` (9.7.10.21)

```
createpolicy.range{.global}.level::primary_priority{.level::secondary_priority}.b64
                                   cache_policy, [a], primary-size, total-size;
createpolicy.range.fabric.level::primary_priority{.level::secondary_priority}.b64
                                   cache_policy, [aLe, aOff], primary-size, total-size;
createpolicy.fractional.level::primary_priority{.level::secondary_priority}.b64
                                   cache_policy{, fraction};
createpolicy.cvt.L2.b64            cache_policy, access-property;

.level::primary_priority =   { .L2::evict_last, .L2::evict_normal,
                               .L2::evict_first, .L2::evict_unchanged };
.level::secondary_priority = { .L2::evict_first, .L2::evict_unchanged };
```

| Form | Here | Checked |
|---|---|---|
| `createpolicy.range{.global}`, each of the 4 × 3 priorities | defined | `ptxas`; RTX 5090 (probe, random programs) |
| `createpolicy.fractional`, each of the 4 × 3 priorities, with a fraction and without | defined | `ptxas`; RTX 5090 (probe, random programs) |
| `createpolicy.cvt.L2` | defined | `ptxas`; RTX 5090 (probe, random programs) |
| `createpolicy.range.fabric` (PTX 9.4, `sm_100`) | **refused** (`unsupported`) | from the spec only |
| any form with `.address_size 32` | **refused** (`unsupported`) | |
| a component of a vector register as destination, under a guard | **refused** (`unsupported`; D1) | |

## The result

"The createpolicy instruction creates a cache eviction policy for the specified cache level
in an opaque 64-bit register specified by the destination operand cache_policy." The
caches are not part of the model's state (`docs/coverage.md`), and the section gives the
bits of the register no meaning. So the bits are what the oracle says (`Sem.choose` of 64
bits, which admits every value), asked at each execution: the section does not say that
two executions with the same operands give the same bits, and the model does not promise
it. Nothing else changes: no register but the destination, no memory.

What a program may do with the result in the model: no instruction of the set takes a
cache policy yet (the forms with `.L2::cache_hint` and a `cache_policy` operand are
refused, among them because on the device such an instruction can trap on a policy
register that `createpolicy` did not write, `docs/deviations.md`, D41). So in the model the
result is 64 bits of the oracle and nothing more: `createpolicy.cvt` takes it, and anything
else that reads it reads the bits the oracle chose; a theorem about such a program holds
for every choice. The oracle's bits are not limited to what the device was seen to give.

## The operands

**The destination** is a register of 64 bits of an integer or bit type, or a component of
a vector register of such a type ("an opaque 64-bit register"); `ptxas` refuses `.f64`,
other widths and the bit bucket ("Result discard mode is not allowed").

**Range-based** (`.range`). "The 32-bit operand primary-size specifies the size, in bytes,
of the primary range. The 32-bit operand total-size specifies the combined size [...]. The
value of primary-size must be less than or equal to the value of total-size. Maximum
allowed value of total-size is 4GB."

* The sizes are registers of 32 bits of an integer or bit type, or integer constants, of
  which the instruction reads the low 32 bits. They are byte counts, compared as unsigned
  numbers, as `ptxas` compares two constants (it takes `5, -1` and `1, 0x80000000`, and
  refuses `-1, 5` and `0x80000000, 1`). `ptxas` refuses a component of a vector register
  there ("Parsing error"), a special register, and a floating-point constant; the decoder
  follows it.
* `primary-size` greater than `total-size`: with two constants `ptxas` refuses the
  instruction ("must be less than or equal to"), and so does the decoder; otherwise the
  behaviour is undefined (`violated`), since the section states it as a requirement and
  gives no meaning to an instruction that breaks it.
* "Maximum allowed value of total-size is 4GB": a 32-bit size is at most `2^32 - 1`
  bytes, so this holds of every value, and nothing is checked.
* "If no state space is specified then Generic Addressing is used. If the specified
  address does not fall within the address window of .global state space then the
  behavior is undefined." Without `.global` the address is generic, and outside the window
  of `.global` the behaviour is undefined: that window is the core's
  (`Windows.inSpace .global`, which counts the window of the kernel parameters as global,
  as `isspacep.global` does, 6.4.1.1). A variable of `.shared` or `.local` is an address
  `ptxas` takes there, and it is in the window of its space: undefined. With `.global`
  the address is one of global memory by what the instruction says, and the section has
  no further rule: it need not be allocated, aligned or anything else, and nothing is
  accessed.
* The address is a register of 64 bits, or of 32 bits extended with zeros (6.4.1;
  `ptxas` takes it with `.global` and without, where it refuses it for `ld`), with an
  optional offset; or a variable of `.global` (with `.global`), or of `.global`,
  `.shared`, `.local` (without), with an optional offset. A register of 16 or 8 bits,
  a constant address, a variable of another space are refused by `ptxas`, and invalid.
  An array element is PTX and not defined (`Address.lean`).
* What the three ranges are, and which priority applies where, is about the cache, and
  no part of the model; so are the two priorities. The secondary priority "defaults to
  .L2::evict_unchanged".

**Fraction-based** (`.fractional`). "The valid range of values for the operand fraction is
(0.0,.., 1.0]. If the operand fraction is not specified, it defaults to 1.0." The fraction
is a register of `.f32` or `.b32`, a component of one, or a floating-point constant read
as `.f32` (a double rounded to nearest, `Const.toBits?`); `ptxas` refuses an integer
constant and the other types. A constant outside the range is refused by `ptxas` ("out of
range"), and invalid; a register that holds a value outside it, a NaN among them, is
undefined (`violated`), since "the valid range" is a requirement the section states. The
range is that of the bits: positive, not zero, at most `0x3F800000`; `0f00000001`, the
least subnormal number, is in it, and `ptxas` takes it. "The remainder of the cache
accesses get the eviction priority specified by .level::secondary_priority", "a
probability": about the cache.

**`.cvt`.** "The source operand access-property is a 64-bit opaque register." It is a
register of 64 bits of an integer or bit type, or a component of one. `ptxas` takes an
integer constant too, which the section does not have (STRICTER). The section says the
access property is one "created using the CUDA APIs" and refers to the CUDA programming
guide; for other bits it has no rule, and the model has none: the source is read (an
unwritten register is undefined, as everywhere) and the result is the oracle's. That the
device gives its source back unchanged is an observation (`scripts/probes/createpolicy.py
--observe`), which the model does not use.

**`.range.fabric`** is refused by name. "Fabric range-based policy [...] within a fabric
handle", with the address `[aLe, aOff]`. The core's syntax can write that operand (a
bracket of two atoms), so the form is in this version of the model. The section does not
say what `aLe` and `aOff` are, registers of which types or constants, and nothing at hand
can say it: `ptxas` of CUDA 13.2 takes PTX 9.2 at most and does not know `.fabric`, and
the test device is `sm_120`. So the decoder cannot tell which such instructions are PTX.
It checks the modifiers, the destination and the sizes as for `.range`, and a bracket of
two atoms; such an instruction is `unsupported`, any other shape `invalid`.

**Order of the modifiers.** As the syntax writes them: the kind, `.global` or `.fabric`,
the priorities, the type. `ptxas` takes `.global` after the priorities and the type before
them; the decoder follows the spec (STRICTER).

Versions and targets: "Introduced in PTX ISA version 7.4", "Requires sm_80 or higher";
"createpolicy.range.fabric introduced in PTX ISA version 9.4", "requires sm_100 or
higher" (`fabricFeature`, which no defined form names while the form is refused). Generic
addressing of `.range` without `.global` names `genericFeature`, as `discard` does.

## Evidence

The decoder against `ptxas` (the sweep of the section, and `scripts/probes/instructions.sh`
with an example for each case in `Tests/Instructions/Createpolicy.lean`). On an RTX 5090:
`scripts/probes/createpolicy.py`, whose kernels the model runs in the tests with the bits
the device gave as the answers of the oracle (the other registers and the memory are as
without the instruction; under a guard that fails the destination keeps its value); and
random programs (`genCreatepolicy`), in which the device logs each result and the model is
run with the logged bits as the answer of the oracle (`Harness/InstrFuzz.lean`,
`isLogged`): they show that the rest of a program agrees whatever the bits are, and not
that the bits are right, which the model does not say. `.range.fabric` is from the spec
only.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Createpolicy

/-- An eviction priority. -/
inductive Priority where
  | evictLast | evictNormal | evictFirst | evictUnchanged
deriving DecidableEq, Repr

/-- `.level::primary_priority`. -/
def primary? : String → Option Priority
  | "L2::evict_last"      => some .evictLast
  | "L2::evict_normal"    => some .evictNormal
  | "L2::evict_first"     => some .evictFirst
  | "L2::evict_unchanged" => some .evictUnchanged
  | _                     => none

/-- `.level::secondary_priority`. -/
def secondary? : String → Option Priority
  | "L2::evict_first"     => some .evictFirst
  | "L2::evict_unchanged" => some .evictUnchanged
  | _                     => none

/-- The priorities and the type, as they end the modifiers: the secondary priority
"defaults to .L2::evict_unchanged". -/
def priorities : List String → Option (Priority × Priority)
  | [p, "b64"]    => (primary? p).map fun a => (a, .evictUnchanged)
  | [p, s, "b64"] => (primary? p).bind fun a => (secondary? s).map fun b => (a, b)
  | _             => none

/-- The kind of policy, as the modifiers name it. -/
inductive Head where
  /-- `.range`, with `.global` or without. -/
  | range (global : Bool)
  | fabric
  | fractional
  | cvt
deriving DecidableEq, Repr

def head? : List String → Option (Head × Option (Priority × Priority))
  | ["cvt", "L2", "b64"]             => some (.cvt, none)
  | "range" :: "global" :: rest      => (priorities rest).map fun p => (.range true, some p)
  | "range" :: "fabric" :: rest      => (priorities rest).map fun p => (.fabric, some p)
  | "range" :: rest                  => (priorities rest).map fun p => (.range false, some p)
  | "fractional" :: rest             => (priorities rest).map fun p => (.fractional, some p)
  | _                                => none

/-- What a form takes besides the destination. -/
inductive Kind where
  /-- `.range`: the state space it names, the address, `primary-size` and `total-size`. -/
  | range (space : Option StateSpace) (addr : Addr) (primary total : LAtom)
  /-- `.fractional`, with the fraction if one is given. -/
  | fractional (fraction : Option LAtom)
  /-- `.cvt`: the access property. -/
  | cvt (src : LAtom)
deriving DecidableEq, Repr

structure Form where
  dst   : LAtom
  kind  : Kind
  /-- The primary and the secondary priority; none for `.cvt`. -/
  prios : Option (Priority × Priority)
  needs : List Feature
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 7.4", "requires `sm_80` or higher". -/
def feature : Feature := ⟨"createpolicy"⟩

/-- "createpolicy.range.fabric introduced in PTX ISA version 9.4", "requires sm_100 or
higher". No defined form names it: the form is refused. -/
def fabricFeature : Feature := ⟨"createpolicy.range.fabric"⟩

/-- The destination: "an opaque 64-bit register", of an integer or bit type. -/
def isDest (a : LAtom) : Bool := isRegister a && Sem.canWrite .u64 a

/-- A size: a 32-bit register of an integer or bit type, not a component of a vector
register, or an integer constant. -/
def isSize : LAtom → Bool
  | .reg r none => Sem.canRead .u32 (.reg r none)
  | .imm c      => Sem.canRead .u32 (.imm c)
  | _           => false

/-- The fraction: a register or a component of `.f32` or `.b32`, or a floating-point
constant. -/
def isFraction (a : LAtom) : Bool := (isRegister a || isConstant a) && Sem.canRead .f32 a

/-- The fraction is in "(0.0,.., 1.0]": positive, not zero, at most `1.0`. For the
encodings of positive numbers the order of the bits is that of the numbers, and a NaN is
above `0x7F800000`. -/
def inRange (v : BitVec 32) : Bool := 0 < v.toNat && v.toNat ≤ 0x3F800000

/-- The value of a constant as a 32-bit size or as a fraction. -/
def constBits (t : DataType) : LAtom → Option (BitVec t.width)
  | .imm c => c.toBits? t
  | _      => none

/-- The two sizes are constants and `primary-size` is greater. -/
def sizesWrong (p t : LAtom) : Bool :=
  match constBits .u32 p, constBits .u32 t with
  | some a, some b => decide (b.toNat < a.toNat)
  | _, _           => false

def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  match head? i.mods with
  | none => invalid "createpolicy: the modifiers are .range{.global}, .range.fabric or .fractional with the priorities and .b64, or .cvt.L2.b64"
  | some (h, prios) =>
    let ops := i.operands
    let dst? : Option LAtom := ops.head? >>= atom?
    match dst? with
    | none => invalid "createpolicy: the destination is a register of 64 bits"
    | some d =>
      if !isDest d then
        invalid "createpolicy: the destination is a register of 64 bits of an integer or bit type"
      else
        let guarded : Except DecodeError Unit :=
          if i.guarded && !Sem.guardSafe d then
            unsupported "createpolicy: a component of a vector register as destination, under a guard"
          else .ok ()
        let sizes (p t : LOperand) : Except DecodeError (LAtom × LAtom) :=
          match atom? p, atom? t with
          | some p, some t =>
            if !(isSize p && isSize t) then
              invalid "createpolicy: primary-size and total-size are registers of 32 bits or constants"
            else if sizesWrong p t then
              invalid "createpolicy: primary-size greater than total-size"
            else .ok (p, t)
          | _, _ => invalid "createpolicy: primary-size and total-size are registers of 32 bits or constants"
        match h, ops with
        | .range global, [_, a, p, t] =>
          let space : Option StateSpace := if global then some .global else none
          (sizes p t).bind fun (p, t) => (Addr.of a).bind fun q =>
            if !(q.target matches .reg) && !q.goesWith space then
              invalid "createpolicy: the address is a register, a .global variable, or without a state space a variable of .global, .shared or .local"
            -- `ptxas` fails on a register of 16 or 8 bits.
            else if (q.target matches .reg) && q.bits < 32 then
              invalid "createpolicy: an address register of 32 or 64 bits"
            else if cfg.addressSize != .a64 then unsupported "createpolicy: 32-bit addressing"
            else guarded.bind fun _ => q.getNarrow.map fun addr =>
              ⟨d, .range space addr p t, prios, if global then [] else [genericFeature]⟩
        | .range _, _ => invalid "createpolicy.range: a destination, an address and two sizes are expected"
        | .fabric, [_, .brackets [.atom _, .atom _], p, t] =>
          (sizes p t).bind fun _ =>
            unsupported "createpolicy.range.fabric: the section does not say what the operands aLe and aOff are, and neither ptxas of CUDA 13.2 (PTX 9.2) nor the test device (sm_120) has the form"
        | .fabric, _ => invalid "createpolicy.range.fabric: a destination, an address [aLe, aOff] and two sizes are expected"
        | .fractional, [_] =>
          guarded.bind fun _ => .ok ⟨d, .fractional none, prios, []⟩
        | .fractional, [_, x] =>
          match atom? x with
          | some x =>
            if !isFraction x then
              invalid "createpolicy.fractional: the fraction is an .f32 register or a floating-point constant"
            else if (constBits .f32 x).any (!inRange ·) then
              invalid "createpolicy.fractional: a fraction outside (0.0, 1.0]"
            else guarded.bind fun _ => .ok ⟨d, .fractional (some x), prios, []⟩
          | none => invalid "createpolicy.fractional: the fraction is an .f32 register or a floating-point constant"
        | .fractional, _ => invalid "createpolicy.fractional: a destination and a fraction, if wanted, are expected"
        | .cvt, [_, s] =>
          match atom? s with
          -- STRICTER: `ptxas` takes an integer constant; "the source operand
          -- access-property is a 64-bit opaque register".
          | some s =>
            if !(isRegister s && Sem.canRead .u64 s) then
              invalid "createpolicy.cvt: the access property is a register of 64 bits"
            else guarded.bind fun _ => .ok ⟨d, .cvt s, none, []⟩
          | none => invalid "createpolicy.cvt: the access property is a register of 64 bits"
        | .cvt, _ => invalid "createpolicy.cvt: a destination and an access property are expected"

/-- The operands can be read and written with their types. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .u64 f.dst &&
    match f.kind with
    | .range _ a p t     => a.typed && Sem.canRead .u32 p && Sem.canRead .u32 t
    | .fractional none   => true
    | .fractional (some x) => Sem.canRead .f32 x
    | .cvt s             => Sem.canRead .u64 s

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

def features (f : Form) : List Feature := feature :: f.needs

/-- The policy: 64 bits the oracle chooses, each time, to the destination. -/
def policy (f : Form) : Prog Eff Control :=
  (Sem.choose (.bits 64)).bind fun v => (Sem.write .u64 f.dst v).bind fun _ => .pure .next

/-- The address is in the window of `.global`: for a variable, its memory is global
memory; for a register, the generic address is in the window (`Windows.inSpace`). -/
def inGlobal (w : Windows) (a : Access × Nat) : Bool :=
  match a.1.space with
  | some s => s == .global
  | none   => w.inSpace .global a.2

/-- What the instruction does. The operands are read; what the section makes undefined
is; and the destination gets the oracle's bits. -/
def exec (f : Form) : Prog Eff Control :=
  match f.kind with
  | .range space addr p t =>
    (Sem.read .u32 p).bind fun pv => (Sem.read .u32 t).bind fun tv =>
      if tv.toNat < pv.toNat then
        Sem.undefined (.violated "createpolicy: primary-size greater than total-size")
      else
        (addr.eval space).bind fun a => Sem.ctx.bind fun c =>
          if space.isNone && !inGlobal c.windows a then
            Sem.undefined (.violated "createpolicy: an address that is not in the window of .global")
          else policy f
  | .fractional none => policy f
  | .fractional (some x) =>
    (Sem.read .f32 x).bind fun v =>
      if inRange v then policy f
      else Sem.undefined (.violated "createpolicy: a fraction outside (0.0, 1.0]")
  | .cvt s => (Sem.read .u64 s).bind fun _ => policy f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end Createpolicy

end Instructions

end PTX
