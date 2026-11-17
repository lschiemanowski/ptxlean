module

public import PTXLean.Core.Linked

/-!
# Validity of a module: definitions

`check` decides whether a module is valid under an instruction set, and returns its linked
form if it is. A module is valid when

* every `.target` names a target that exists in the module's PTX version;
* it links: every name resolves, every constant expression has a value, blocks are
  balanced, and every instruction decodes, which includes the typing of its operands;
* every declared type is legal: a variable type of 5.4.2, predicates only as registers, and
  alignments that are powers of two;
* every feature an instruction uses is available under the configuration in force where the
  instruction stands.

`Module.Valid` is the same as a proposition. The dynamic semantics is defined on linked
modules, so everything it says about a module is conditional on validity.

Not checked yet: array shapes and initializers against their types, the rules on where each
state space may be declared, and the restrictions around `call` (7.1).
-/

@[expose] public section

namespace PTX

universe u

/-- Why a module is not valid. -/
inductive CheckError where
  /-- A `.target` that does not exist in this PTX version. -/
  | badTarget (arch : Arch) (version : Version)
  | link (e : LinkError)
  /-- A declaration with an illegal type or alignment; `where_` is the function, or empty. -/
  | badType (where_ name : String)
  /-- Instruction `pc` of a function uses a feature that is not available. -/
  | unavailable (where_ : String) (pc : Nat) (feature : Feature)
deriving DecidableEq, Repr

namespace Check

/-- A positive power of two. -/
def isPowerOfTwo (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/-- The targets named by a module: the header's and those of later `.target` directives. -/
def targets (m : Module) : List Arch :=
  m.target.arch :: m.items.filterMap fun
    | .target t => some t.arch
    | _         => none

/-- A variable in memory has a legal type and alignment. -/
def varOk (d : VarDecl) : Bool :=
  (match d.type with
    | .data t => t.valid && t.base != .pred
    | _       => true) &&
  (match d.align with
    | some a => isPowerOfTwo a
    | none   => true)

/-- The first element of a list that fails a test. -/
def firstBad {α : Type} (p : α → Bool) (l : List α) : Option α := l.find? fun a => !p a

variable {Form : Type u}

/-- The first instruction of a function that uses an unavailable feature. -/
def firstUnavailable (table : FeatureTable) (d : Decoder Form) (f : LFunction Form) :
    Option (Nat × Feature) :=
  ((f.body.getD []).zipIdx).findSome? fun (s, pc) =>
    ((d.features s.form).find? fun ft => !table.available f.config ft).map fun ft => (pc, ft)

/-- The declarations and features of one linked function. -/
def function (table : FeatureTable) (d : Decoder Form) (f : LFunction Form) :
    Except CheckError Unit :=
  if !f.regs.all (·.valid) then .error (.badType f.name "register")
  else match firstBad varOk f.vars with
    | some v => .error (.badType f.name v.name)
    | none =>
      match firstUnavailable table d f with
      | some (pc, ft) => .error (.unavailable f.name pc ft)
      | none => .ok ()

end Check

/-- Check a module against an instruction set (`d`) and a feature table, and link it. -/
def check {Form : Type u} (table : FeatureTable) (d : Decoder Form) (m : Module) :
    Except CheckError (LModule Form) :=
  match Check.firstBad (·.validAt m.version) (Check.targets m) with
  | some a => .error (.badTarget a m.version)
  | none =>
    match link d m with
    | .error e => .error (.link e)
    | .ok lm =>
      match Check.firstBad Check.varOk lm.vars with
      | some v => .error (.badType "" v.name)
      | none => (lm.funcs.forM (Check.function table d)).map fun _ => lm

/-- The module is valid under the instruction set and feature table. -/
def Module.Valid {Form : Type u} (table : FeatureTable) (d : Decoder Form) (m : Module) : Prop :=
  (check table d m).isOk = true

instance {Form : Type u} (table : FeatureTable) (d : Decoder Form) (m : Module) :
    Decidable (m.Valid table d) :=
  inferInstanceAs (Decidable (_ = _))

end PTX
