module

public import PTXLean.Core.Linked

/-!
# Validity of a module: definitions

`check` decides whether a module is valid under an instruction set, and returns its linked
form if it is. A module is valid when

* every `.target` names a target that exists in the module's PTX version, and its options
  are allowed: no `map_f64_to_f32` from `sm_13` on, and no texturing mode other than the
  module's (5.3: a module declares one texturing mode; it is unified if the header names
  none);
* every declaration is legal: a variable type of 5.4.2, predicates only as registers,
  `.samplerref` only in the independent texturing mode, alignments that are powers of two, a type that is available under the configuration in
  force, and a linking directive only where one is allowed (11.7): on the variables and
  functions of the module, `.common` only on a `.global` variable of a data type, and no
  initializer on an `.extern` variable;
* it links: every name resolves, every constant expression has a value, blocks are
  balanced, variables, functions and aliases are declared consistently, and every
  instruction decodes, which includes the typing of its operands;
* every feature an instruction uses is available under the configuration in force where the
  instruction stands. That is the features its decoder reports and, added by the core, the
  special registers among its guard and operands.

Declarations are checked on the module as written, so that all of them are seen with all
they say: registers, parameters of functions that are only declared, the parameters of a
`.callprototype`, alignments, linking directives.

The configuration in force changes with each `.target` directive in a function body, for
the rest of the module.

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
  /-- A `.target` with an option that is not allowed with it. -/
  | badTargetOptions (arch : Arch)
  | link (e : LinkError)
  /-- A declaration with an illegal type or alignment; `where_` is the function, or empty. -/
  | badType (where_ name : String)
  /-- A linking directive where none, or not this one, is allowed, or an `.extern` variable
  with an initializer. -/
  | badLinkage (where_ name : String)
  /-- A declaration whose type is not available. -/
  | unavailableType (where_ name : String) (feature : Feature)
  /-- Instruction `pc` of a function uses a feature that is not available. -/
  | unavailable (where_ : String) (pc : Nat) (feature : Feature)
deriving DecidableEq, Repr

namespace Check

/-- A positive power of two. -/
def isPowerOfTwo (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/-- An alignment, if given, is a power of two. -/
def alignOk : Option Nat → Bool
  | some a => isPowerOfTwo a
  | none   => true

/-- The `.target` directives after the first: the further ones of the header, then those in
function bodies. -/
def laterTargets (m : Module) : List Target :=
  m.moreTargets ++ m.functions.flatMap fun f =>
    (f.body.getD []).filterMap fun
      | .target t => some t
      | _         => none

/-- The targets named by a module. -/
def targets (m : Module) : List Arch := (m.target :: laterTargets m).map (·.arch)

/-- The texturing mode of a configuration: unified unless it says otherwise (5.3). -/
def texMode (cfg : Config) : TexMode := cfg.options.texMode.getD .unified

/-- The first `.target` with an option that is not allowed: `map_f64_to_f32` on `sm_13` or
later, or a texturing mode that is not the module's. The module's mode is the one its
header declares, or unified. -/
def badOptions (m : Module) : Option Arch :=
  let all := m.target :: laterTargets m
  let noMap (t : Target) : Bool := t.options.mapF64ToF32 && 13 ≤ t.arch.canonNum
  let otherMode (t : Target) : Bool :=
    match t.options.texMode with
    | some mode => mode != texMode m.config
    | none      => false
  ((all.find? noMap).or (all.find? otherMode)).map (·.arch)

/-- A declaration has a legal type and legal alignments. A predicate must be a register. -/
def declOk (d : VarDecl) : Bool :=
  (match d.type with
    | .data t => t.valid && (d.space == .reg || t.base != .pred)
    | _       => true) &&
  alignOk d.align &&
  (match d.ptr with
    | some p => alignOk p.align
    | none   => true)

/-- The linking directive of a declaration is allowed where it stands: none inside a
function; at module level `.common` only on a `.global` variable of a data type, and
`.extern` only without an initializer. -/
def linkageOk (atModule : Bool) (d : VarDecl) : Bool :=
  match d.linkage with
  | .none   => true
  | .extern => atModule && d.init.isEmpty
  | .common =>
    atModule && d.space == .global &&
      (match d.type with
        | .data _ => true
        | _       => false)
  | _       => atModule

/-- The features a declaration uses: its type. -/
def declFeatures (d : VarDecl) : List Feature :=
  match d.type with
  | .data t => t.base.feature?.toList
  | _       => []

/-- What is wrong with one declaration, if anything. `fn` is the function it stands in;
`atModule` says that it is a declaration of the module instead, and `fn` is empty. -/
def declError (table : FeatureTable) (cfg : Config) (atModule : Bool) (fn : String) (d : VarDecl) :
    Option CheckError :=
  if !declOk d || (d.type == .samplerref && texMode cfg != .independent) then
    some (.badType fn d.name)
  else if !linkageOk atModule d then some (.badLinkage fn d.name)
  else ((declFeatures d).find? fun ft => !table.available cfg ft).map (.unavailableType fn d.name)

/-- Check the declarations in a function body in order, those of its `.callprototype`
directives included, following its `.target` directives. The result is the configuration in
force after the body. -/
def body (table : FeatureTable) (fn : String) : List Stmt → Config → Except CheckError Config
  | [], cfg => .ok cfg
  | .target t :: rest, cfg => body table fn rest { cfg with arch := t.arch }
  | .decl d :: rest, cfg =>
    match declError table cfg false fn d with
    | some e => .error e
    | none   => body table fn rest cfg
  | .callPrototype _ ret params _ :: rest, cfg =>
    match (ret ++ params).findSome? (declError table cfg false fn) with
    | some e => .error e
    | none   => body table fn rest cfg
  | _ :: rest, cfg => body table fn rest cfg

/-- The first illegal declaration of a module. A function cannot be `.common`. -/
def declarations (table : FeatureTable) : List Item → Config → Option CheckError
  | [], _ => none
  | .var d :: rest, cfg =>
    match declError table cfg true "" d with
    | some e => some e
    | none   => declarations table rest cfg
  | .func f :: rest, cfg =>
    if f.linkage == .common then some (.badLinkage "" f.name) else
    match (f.ret ++ f.params).findSome? (declError table cfg false f.name) with
    | some e => some e
    | none   =>
      match body table f.name (f.body.getD []) cfg with
      | .error e => some e
      | .ok cfg  => declarations table rest cfg
  | _ :: rest, cfg => declarations table rest cfg

/-- The first element of a list that fails a test. -/
def firstBad {α : Type} (p : α → Bool) (l : List α) : Option α := l.find? fun a => !p a

variable {Form : Type u}

/-- The features of the special registers an instruction reads, in its guard and operands. -/
def specialRegFeatures (s : LStmt Form) : List Feature :=
  (match s.guard with
    | some (.sreg r, _) => [r.feature]
    | _                 => []) ++
  (s.instr.operands.flatMap (·.atoms)).filterMap fun
    | .sreg r _ => some r.feature
    | _         => none

/-- Every feature an instruction uses: those of its special registers and those its decoder
reports. -/
def features (d : Decoder Form) (s : LStmt Form) : List Feature :=
  specialRegFeatures s ++ d.features s.form

/-- The first instruction of a function that uses an unavailable feature. -/
def firstUnavailable (table : FeatureTable) (d : Decoder Form) (f : LFunction Form) :
    Option (Nat × Feature) :=
  ((f.body.getD []).zipIdx).findSome? fun (s, pc) =>
    ((features d s).find? fun ft => !table.available s.config ft).map fun ft => (pc, ft)

/-- The features of one linked function. -/
def function (table : FeatureTable) (d : Decoder Form) (f : LFunction Form) :
    Except CheckError Unit :=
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
    match Check.badOptions m with
    | some a => .error (.badTargetOptions a)
    | none =>
    match Check.declarations table m.items m.config with
    | some e => .error e
    | none =>
      match link d m with
      | .error e => .error (.link e)
      | .ok lm => (lm.funcs.forM (Check.function table d)).map fun _ => lm

/-- The module is valid under the instruction set and feature table. -/
def Module.Valid {Form : Type u} (table : FeatureTable) (d : Decoder Form) (m : Module) : Prop :=
  (check table d m).isOk = true

instance {Form : Type u} (table : FeatureTable) (d : Decoder Form) (m : Module) :
    Decidable (m.Valid table d) :=
  inferInstanceAs (Decidable (_ = _))

end PTX
