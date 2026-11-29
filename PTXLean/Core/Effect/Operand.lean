module

public import PTXLean.Core.Effect.Basic

/-!
# Operand access: definitions

How an instruction of type `t` reads a source operand and writes a destination, as
programs over the effects. Every instruction uses these two, so the rules that relate the
type of an instruction to the declared type of a register are applied in one place:

* the **ordinary rule** (`Fit.exact`): the types are compatible (5.2.1), so the register is
  exactly as wide as the instruction type;
* the **relaxed rule** of `ld`, `st` and `cvt` (`Fit.wide`): the register may be wider. A
  source is chopped to the instruction type; a result is sign-extended for a signed
  integer type and zero-extended otherwise (9.4.1, Tables 27 and 28);
* the **rule of `mov`** (`Fit.legacy`): the ordinary rule, and a few special registers may
  also be read with a narrower type they had in early versions of PTX, which gives the
  low bits (`SpecialReg.legacy`). Under the relaxed rule these reads are allowed anyway.

A component selector needs a vector with that component (`VarType.selects`): `r.x` is not
an operand if `r` is a scalar.

A decoder accepts an instruction only if its operands are typed correctly, and linking
rejects a selector that does not fit, so a program never meets an operand that does not
fit. If it does, the decoder is wrong, and the program stops as `unsupported` instead of
computing with the wrong bits. `Sem.canRead` and `Sem.canWrite` are the same conditions
as checks, for a decoder to use: an operand that passes is read or written, and one that
does not pass stops the program (`Sem.read_of_not_canRead`, `Sem.read_ne_unsupported`).

`Sem.read` handles a register, a component of a vector register, a special register or a
component of one, a constant, and for the type `.pred` the complement of a predicate
register (`!p`). `Sem.write` handles a register, a component of a vector
register, and the bit bucket. The other kinds of operand (a variable, a label, a
function) mean different things in different instructions, which read them themselves.

Which instructions take a special register at all is for their decoders to say. `ptxas`
takes one only as the source of `mov` and `cvt` (`scripts/probes/operands.sh`).
-/

@[expose] public section

namespace PTX

/-- How the declared type of a register must relate to the type of the instruction. -/
inductive Fit where
  /-- The ordinary rule: compatible types (5.2.1). -/
  | exact
  /-- The relaxed rule of `ld`, `st` and `cvt`: the register may be wider (9.4.1). -/
  | wide
  /-- The rule of `mov`: the ordinary rule, and the narrow reads of special registers
  that the spec keeps for old code (chapter 10). -/
  | legacy
deriving DecidableEq, Repr

/-- An operand declared with type `o` may be used with instruction type `t`. -/
def Fit.accepts : Fit → (t o : DataType) → Bool
  | .wide, t, o => t.acceptsWide o
  | _, t, o     => t.accepts o

/-- A special register, or a component of one, may be read with instruction type `t`.

Not with a floating-point type, although a bit-size register such as `%envreg0` is
compatible with one by 5.2.1: `ptxas` takes `mov.b32 f, %envreg0` and rejects
`mov.f32 f, %envreg0`, for every special register (`scripts/probes/instructions.sh`). -/
def Fit.acceptsSreg (fit : Fit) (t : DataType) (r : SpecialReg) : Bool :=
  !t.elem.isFloat &&
    (fit.accepts t r.type.base || (fit == .legacy && r.legacy.any fun o => t.accepts o))

namespace Sem

/-- An instruction of type `t` can read the operand: `Sem.read` gets to its value, and
does not stop because the operand does not fit. A decoder checks its sources with this. -/
def canRead (t : DataType) (a : LAtom) (fit : Fit := .exact) : Bool :=
  match a with
  | .reg r none      => r.type.len == 1 && fit.accepts t r.type.base
  | .reg r (some i)  => r.type.selects i.val && fit.accepts t r.type.base
  | .sreg r none     => r.type.len == 1 && fit.acceptsSreg t r
  | .sreg r (some i) => r.type.selects i.val && fit.acceptsSreg t r
  | .imm c           => (c.toBits? t).isSome
  | .notReg r        => t == .pred && r.type == ⟨.pred, 1⟩
  | _                => false

/-- An instruction of type `t` can write its result to the operand. A decoder checks its
destinations with this; whether the bit bucket is allowed is for the instruction to say. -/
def canWrite (t : DataType) (a : LAtom) (fit : Fit := .exact) : Bool :=
  match a with
  | .reg r none     => r.type.len == 1 && fit.accepts t r.type.base
  | .reg r (some i) => r.type.selects i.val && fit.accepts t r.type.base
  | .bucket         => true
  | _               => false

/-- An instruction under a guard can have this destination. A component of a vector
register cannot be trusted there: the spec says an instruction whose guard is false is not
executed, but with CUDA 13.2 on an RTX 5090 a guarded `mov` or `add` to `v.y`, `v.z` or
`v.w` whose guard is false leaves the value of `v.x` in that component
(`scripts/probes/component-writes.ptx`; `docs/deviations.md`, D1). Spec and device
disagree, so a decoder rejects the form (`LInstr.guarded`), and the model says nothing
about it. -/
def guardSafe : LAtom → Bool
  | .reg _ (some _) => false
  | _               => true

/-- The value of a source operand for an instruction of type `t`. -/
def read (t : DataType) (a : LAtom) (fit : Fit := .exact) : Prog Eff (BitVec t.width) :=
  match a with
  | .reg r none =>
    if r.type.len == 1 && fit.accepts t r.type.base then
      (readReg r).bind fun v => .pure (t.narrow v)
    else unsupported "a register operand that does not fit the instruction type"
  | .reg r (some i) =>
    if h : r.type.selects i.val = true ∧ fit.accepts t r.type.base = true then
      (readComp r ⟨i.val, VarType.lt_of_selects h.1⟩).bind fun v => .pure (t.narrow v)
    else unsupported "a vector component that does not fit the instruction type"
  | .sreg r none =>
    if r.type.len == 1 && fit.acceptsSreg t r then
      (sreg r).bind fun v => .pure (t.narrow v)
    else unsupported "a special register that does not fit the instruction type"
  | .sreg r (some i) =>
    if r.type.selects i.val && fit.acceptsSreg t r then
      (sreg r).bind fun v => .pure (t.narrow (r.type.component v i))
    else unsupported "a component of a special register that does not fit the instruction type"
  | .imm c =>
    match c.toBits? t with
    | some v => .pure v
    | none   => unsupported "a constant that has no value of the instruction type"
  | .notReg r =>
    if t == .pred && r.type == ⟨.pred, 1⟩ then
      (readReg r).bind fun v => .pure (t.narrow (~~~v))
    else unsupported "a complement of something that is not a predicate"
  | _ => unsupported "an operand that is not a value"

/-- Write the result `v` of an instruction of type `t` to a destination operand. -/
def write (t : DataType) (a : LAtom) (v : BitVec t.width) (fit : Fit := .exact) :
    Prog Eff Unit :=
  match a with
  | .reg r none =>
    if r.type.len == 1 && fit.accepts t r.type.base then writeReg r (t.widen _ v)
    else unsupported "a register operand that does not fit the instruction type"
  | .reg r (some i) =>
    if h : r.type.selects i.val = true ∧ fit.accepts t r.type.base = true then
      writeComp r ⟨i.val, VarType.lt_of_selects h.1⟩ (t.widen _ v)
    else unsupported "a vector component that does not fit the instruction type"
  | .bucket => .pure ()
  | _ => unsupported "an operand that is not a destination"

/-- The exact value an operand holds besides its bits (`Exact`): of a scalar register, or
of a component of a vector register. Any other operand holds none. -/
def exactAt : LAtom → Prog Eff (Option Exact)
  | .reg r none =>
    if h : r.type.len = 1 then exactOf r ⟨0, by omega⟩ else .pure none
  | .reg r (some i) =>
    if h : r.type.selects i.val = true then exactOf r ⟨i.val, VarType.lt_of_selects h⟩
    else .pure none
  | _ => .pure none

/-- Let a destination hold an exact value besides the bits that were just written to it,
or none. Only a scalar register or a component of a vector register holds one; a write
has already dropped what it held. -/
def keep (a : LAtom) : Option Exact → Prog Eff Unit
  | none   => .pure ()
  | some c =>
    match a with
    | .reg r none =>
      if h : r.type.len = 1 then keepExact r ⟨0, by omega⟩ c else .pure ()
    | .reg r (some i) =>
      if h : r.type.selects i.val = true then keepExact r ⟨i.val, VarType.lt_of_selects h⟩ c
      else .pure ()
    | _ => .pure ()

/-- The values of source operands, in order. Reading changes nothing, so the order does
not show. -/
def readAll (t : DataType) (fit : Fit := .exact) : List LAtom → Prog Eff (List (BitVec t.width))
  | []      => .pure []
  | a :: as => (read t a fit).bind fun v => (readAll t fit as).bind fun vs => .pure (v :: vs)

/-- Write values to destinations, one for one, in order. With no destination twice the
order does not show. -/
def writeAll (t : DataType) (fit : Fit := .exact) :
    List LAtom → List (BitVec t.width) → Prog Eff Unit
  | a :: as, v :: vs => (write t a v fit).bind fun _ => writeAll t fit as vs
  | _, _             => .pure ()

end Sem

end PTX
