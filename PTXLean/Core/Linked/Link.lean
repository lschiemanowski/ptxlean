module

public import PTXLean.Core.Linked.Basic

/-!
# Linking: definitions

`link` turns a module as written into a linked module: it numbers registers and variables,
finds the position of every label, resolves every name in every operand, evaluates constant
expressions, and hands each instruction to the decoder.

## Names

Names are looked up in this order: the enclosing blocks of the function, innermost first;
the variables of the module; the functions of the module; the special registers.

At module level a name is known from its declaration on: a function can call the functions
declared before it and itself, and use the variables declared before it. Variables and
functions share one namespace, and the special registers are in it from the start: no
variable or function of the module can have the name of one. Inside a function such a name
can be declared anew.

A block holds registers, variables and labels alike, so a name can be declared once per
block, and an inner declaration hides an outer one. A name is known from its declaration
on, with one exception, the forward reference to a label:

* A name that is not declared at the point of use, or is declared as a position label, is
  a reference to a label. It is settled by the innermost enclosing block that declares the
  name anywhere, before or after the use. If that declaration is a position label, the
  reference goes there. So a branch can go forward, and inside a block a label of the block
  wins over a label of the same name outside it, even an earlier one. If it is anything
  else, say a register declared further down, the reference is an error.
* Anything else declared at the point of use wins over a label that only comes later:
  after `.reg .u32 L` or with a function `L` in the module, `L` is that register or
  function until a label `L` is reached.
* A label is not known outside its block.
* A `.branchtargets`, `.calltargets` or `.callprototype` directive is known by its name
  from the directive on. Its entries are resolved where it stands, with its own name
  already declared.

This is how `ptxas` behaves; the spec does not state it.

## Functions

Several declarations of one function may precede its definition. They must agree in kind,
return values and parameters (`Function.sameSignature`); nothing may follow the definition.
The first of them fixes the linkage: a later one repeats it or, unless it is `.extern`,
gives none.
A function that is declared and never defined must be `.extern`; it is kept without a body.
An `.extern` function cannot be defined in the same module.

`.alias a, b` makes `a` another name for `b` (11.3.3): `a` must be declared without a body,
`b` must be a device function defined in this module that is not `.weak`, and their
signatures must agree. Both must be declared before the directive; `b` may be defined after
it. The declaration of `a` is not a function of the linked module; the name resolves to `b`
wherever it is used.

## Variables of the module

A variable can be declared several times: any number of `.extern` declarations and at most
one definition (11.7.1). They are one variable. All of them must agree in state space, type,
array shape and alignment (`Link.sameVariable`), and a definition that goes with an
`.extern` declaration must be `.visible`, `.weak` or `.common`. The linked module keeps the
definition, or the first declaration if there is none.

## Variables in memory

Every variable that is not a register is linked into an `LVar`: its declaration under one
name, its complete array shape, and its initializer as a list of elements (`VarDecl.elems?`)
with the names in it resolved. A name in an initializer is known only if it is declared
before the variable, and stands for a `.global` or `.const` variable or for a function
(5.4.4).

## Targets

A `.target` directive in a function body changes the architecture in force from there on,
through the rest of the function and the functions after it, whatever block it stands in.
Each instruction is decoded under the configuration in force where it stands and keeps it.

Linking is per module. Combining several modules (`.extern`, `.weak`, `.common`) is not
modelled.
-/

@[expose] public section

namespace PTX

universe u

/-- Why a module could not be linked. `where_` names the function concerned, or is empty for
module scope. -/
inductive LinkError where
  /-- A name is used and not declared, or not known where it is used. -/
  | unknownName (where_ name : String)
  /-- A name is declared twice in one block or at module level, or a function is defined
  twice or declared after its definition. -/
  | duplicateName (where_ name : String)
  /-- A name is used where it makes no sense, e.g. a label with a vector component. -/
  | badUse (where_ name : String)
  /-- A constant expression has no value. -/
  | badConstant (where_ : String)
  /-- A declaration the core does not accept, e.g. a register array. -/
  | badDeclaration (where_ name : String)
  /-- `{` and `}` do not match. -/
  | unbalancedBlocks (where_ : String)
  /-- A guard that is not a predicate. -/
  | badGuard (where_ name : String)
  /-- Two declarations of a function, or a declaration and the definition, disagree in
  signature or in linkage. -/
  | inconsistentPrototypes (name : String)
  /-- A function declared `.extern` is defined in the same module, or an `.extern` function
  has a body. -/
  | externDefined (name : String)
  /-- A function that is declared, not `.extern`, and never defined. -/
  | undefinedFunction (name : String)
  /-- Two declarations of a module variable disagree, or a variable declared `.extern` is
  defined without `.visible`, `.weak` or `.common`. -/
  | inconsistentVariable (name : String)
  /-- An `.alias` that breaks a rule of 11.3.3; `name` is the alias. -/
  | badAlias (name : String)
  /-- The decoder rejected instruction number `pc`. -/
  | decode (where_ : String) (pc : Nat) (e : DecodeError)
deriving DecidableEq, Repr

/-- What a name declared in a function stands for. A label stands for a resolved atom: a
position, a branch table, a list of call targets or a prototype. -/
inductive Binding where
  | reg (r : RegRef)
  | var (v : VarRef)
  | label (a : LAtom)
deriving DecidableEq, Repr

/-- One block of a function. -/
structure Scope where
  /-- What is declared in the block so far, labels that were passed included. -/
  names  : List (String × Binding) := []
  /-- Every name the block declares, also those still to come: a position label with its
  position, anything else without. -/
  final  : List (String × Option Nat) := []

/-- The names in force at one point of a function. -/
structure Env where
  /-- The enclosing blocks, innermost first. -/
  scopes  : List Scope := [{}]
  globals : List (String × VarRef) := []
  funcs   : List (String × Nat) := []

/-- What a function has accumulated while being linked: the configuration in force, its
registers and variables, the number of `.callprototype` directives passed and the lists of
the `.calltargets` directives passed. -/
structure FuncState where
  cfg     : Config
  regs    : List VarType := []
  vars    : List LVar := []
  protos  : Nat := 0
  targets : List (List Nat) := []
  env     : Env := {}

namespace Link

/-- The names a declaration introduces: `name`, or `name0` to `name(N-1)` for `name<N>`. -/
def declNames (d : VarDecl) : List String :=
  match d.count with
  | none   => [d.name]
  | some n => (List.range n).map fun k => d.name ++ decimal k

/-- Add one name to the innermost block. -/
def bind (fn name : String) (b : Binding) (env : Env) : Except LinkError Env :=
  match env.scopes with
  | [] => .error (.unbalancedBlocks fn)
  | scope :: outer =>
    if (scope.names.lookup name).isSome then .error (.duplicateName fn name)
    else .ok { env with scopes := { scope with names := (name, b) :: scope.names } :: outer }

/-- The names the block whose statements start here declares, up to its closing brace (or
the end of the function body): a position label with its position, anything else without.
Names of inner blocks belong to those blocks and are left out. `depth` counts the inner
blocks open at this point, and `pc` the instructions before it. -/
def blockNames : List Stmt → (depth pc : Nat) → List (String × Option Nat)
  | [], _, _ => []
  | .blockOpen :: rest, depth, pc => blockNames rest (depth + 1) pc
  | .blockClose :: _, 0, _ => []
  | .blockClose :: rest, depth + 1, pc => blockNames rest depth pc
  | .instr _ :: rest, depth, pc => blockNames rest depth (pc + 1)
  | s :: rest, depth, pc =>
    let here : List (String × Option Nat) :=
      match s with
      | .label n               => [(n, some pc)]
      | .decl d                => (declNames d).map fun n => (n, none)
      | .branchTargets n _     => [(n, none)]
      | .callTargets n _       => [(n, none)]
      | .callPrototype n _ _ _ => [(n, none)]
      | _                      => []
    (if depth = 0 then here else []) ++ blockNames rest depth pc

/-- The first name that occurs twice in a list. -/
def firstDuplicate : List String → Option String
  | [] => none
  | n :: rest => if rest.contains n then some n else firstDuplicate rest

/-- The prototypes of a body, in order. -/
def prototypes (body : List Stmt) : List Prototype :=
  body.filterMap fun
    | .callPrototype _ ret params tuning => some { ret, params, tuning }
    | _ => none

/-- What a name is bound to, in general. -/
inductive Resolved where
  | reg (r : RegRef)
  | var (v : VarRef)
  | label (a : LAtom)
  | func (f : Nat)
  | sreg (r : SpecialReg)
  /-- A reference to a label that a declaration of another kind in the same block rules
  out. -/
  | hidden

/-- Look a name up; see the file header for the rules. -/
def lookup (env : Env) (name : String) : Option Resolved :=
  -- What the name is declared as at this point, if anything.
  let declared : Option Resolved :=
    match env.scopes.findSome? (fun (s : Scope) => s.names.lookup name) with
    | some (.reg r)   => some (.reg r)
    | some (.var v)   => some (.var v)
    | some (.label a) => some (.label a)
    | none =>
      match env.globals.lookup name with
      | some v => some (.var v)
      | none =>
        match env.funcs.lookup name with
        | some f => some (.func f)
        | none   => (SpecialReg.ofName? name).map .sreg
  -- As a reference to a label: what the innermost block that declares the name makes of it.
  let label : Option Resolved :=
    (env.scopes.findSome? fun (s : Scope) => s.final.lookup name).map fun
      | some pc => .label (.label pc)
      | none    => .hidden
  match declared with
  | some (.label (.label pc)) => label <|> some (.label (.label pc))
  | some r                    => some r
  | none                      => label

/-- Resolve one element of an initializer. A name in it is a `.global` or `.const` variable,
or a function, which takes no offset and has no generic address (5.4.4). (That the
variable is not an opaque one is asked by `check`, which sees its declaration.) -/
def resolveElem (fn : String) (env : Env) : InitElem → Except LinkError LInit
  | .bits v => .ok (.bits v)
  | .addr name off generic byte =>
    match lookup env name with
    | some (.var v) =>
      if v.space == .global || v.space == .const then .ok (.var v off generic byte)
      else .error (.badUse fn name)
    | some (.func f) =>
      if off == 0 && !generic then .ok (.func f byte) else .error (.badUse fn name)
    | some _ => .error (.badUse fn name)
    | none   => .error (.unknownName fn name)

/-- A variable in memory as linked, under the given name: its shape, and its initializer
with the names in it resolved. The names known are those declared before the variable. -/
def linkVar (fn : String) (env : Env) (d : VarDecl) (name : String) : Except LinkError LVar :=
  match d.elems? with
  | none => .error (.badDeclaration fn name)
  | some es =>
    (es.mapM (resolveElem fn env)).map fun init =>
      { decl := { d with name, count := none }, shape := d.shape?, init }

/-- Declare one name: a register if the declaration is in `.reg` space, otherwise a
variable in memory. -/
def declareOne (fn : String) (d : VarDecl) (st : FuncState) (name : String) :
    Except LinkError (FuncState × Binding) :=
  if d.space = .reg then
    match d.type with
    | .data t =>
      if d.dims = [] ∧ d.init = [] then
        let b := Binding.reg ⟨st.regs.length, t⟩
        (bind fn name b st.env).map fun env => ({ st with regs := st.regs ++ [t], env }, b)
      else .error (.badDeclaration fn name)
    | _ => .error (.badDeclaration fn name)
  else
    (linkVar fn st.env d name).bind fun v =>
      let b := Binding.var ⟨.function, st.vars.length, d.space⟩
      (bind fn name b st.env).map fun env => ({ st with vars := st.vars ++ [v], env }, b)

/-- Declare all the names of a declaration, in order. -/
def declare (fn : String) (d : VarDecl) (st : FuncState) :
    Except LinkError (FuncState × List Binding) :=
  (declNames d).foldlM (init := (st, []))
    fun (st, bs) name => (declareOne fn d st name).map fun (st, b) => (st, bs ++ [b])

/-- Declare a list of formal parameters. Only registers and variables come out of a
declaration. -/
def declareParams (fn : String) (ds : List VarDecl) (st : FuncState) :
    Except LinkError (FuncState × List ParamRef) :=
  ds.foldlM (init := (st, []))
    fun (st, ps) d => (declare fn d st).map fun (st, bs) =>
      (st, ps ++ bs.filterMap fun
        | .reg r   => some (ParamRef.reg r)
        | .var v   => some (ParamRef.var v)
        | .label _ => none)

/-- The position a label names. -/
def labelPc (fn : String) (env : Env) (name : String) : Except LinkError Nat :=
  match lookup env name with
  | some (.label (.label n)) => .ok n
  | some _                   => .error (.badUse fn name)
  | none                     => .error (.unknownName fn name)

/-- The index of the function a name stands for. -/
def funcIdx (fn : String) (env : Env) (name : String) : Except LinkError Nat :=
  match lookup env name with
  | some (.func f) => .ok f
  | some _         => .error (.badUse fn name)
  | none           => .error (.unknownName fn name)

/-- A component selector fits a register of type `t`: there is none, or the register is a
vector with that component. `ptxas` rejects `.x` on a scalar; on a vector of two it crashes
on a read of `.z` and accepts a write (`scripts/probes/linking.sh`). -/
def selectorOk (t : VarType) : Option (Fin 4) → Bool
  | none   => true
  | some i => t.selects i.val

/-- Resolve an atom. -/
def resolveAtom (fn : String) (env : Env) : Atom → Except LinkError LAtom
  | .bucket => .ok .bucket
  | .not name =>
    -- `ptxas`: "Illegal argument to predicate negation" for anything but a predicate
    -- register (`scripts/probes/instructions.sh`).
    match lookup env name with
    | some (.reg r) => if r.type = ⟨.pred, 1⟩ then .ok (.notReg r) else .error (.badUse fn name)
    | some _        => .error (.badUse fn name)
    | none          => .error (.unknownName fn name)
  | .imm e =>
    match e.eval with
    | some c => .ok (.imm c)
    | none   => .error (.badConstant fn)
  | .sum name off =>
    match off.eval with
    | none => .error (.badConstant fn)
    | some c =>
      match lookup env name with
      | some (.reg r) => .ok (.regOff r c)
      | some (.var v) => .ok (.var v c)
      | some _        => .error (.badUse fn name)
      | none          => .error (.unknownName fn name)
  | .ident name comp =>
    match lookup env name with
    | none => .error (.unknownName fn name)
    | some (.reg r)  =>
      if selectorOk r.type comp then .ok (.reg r comp) else .error (.badUse fn name)
    | some (.sreg r) =>
      if selectorOk r.type comp then .ok (.sreg r comp) else .error (.badUse fn name)
    | some other =>
      if comp.isSome then .error (.badUse fn name) else
      match other with
      | .var v   => .ok (.var v)
      | .func f  => .ok (.func f)
      | .label a => .ok a
      | .reg r   => .ok (.reg r)
      | .sreg r  => .ok (.sreg r)
      | .hidden  => .error (.badUse fn name)

/-- Resolve an operand: the same shape, with every atom resolved. -/
def resolveOperand (fn : String) (env : Env) : Operand → Except LinkError LOperand
  | .atom a => (resolveAtom fn env a).map .atom
  | .braces items => (items.mapM (resolveAtom fn env)).map .braces
  | .parens items => (items.mapM (resolveAtom fn env)).map .parens
  | .index b i => (resolveAtom fn env b).bind fun b => (resolveAtom fn env i).map fun i => .index b i
  | .alt a b => (resolveAtom fn env a).bind fun a => (resolveAtom fn env b).map fun b => .alt a b
  | .brackets items =>
    (items.mapM fun (item : BracketItem Atom) =>
      match item with
      | .atom a => (resolveAtom fn env a).map BracketItem.atom
      | .braces as => (as.mapM (resolveAtom fn env)).map BracketItem.braces).map .brackets

/-- Resolve a guard: it must name a scalar predicate, a register or a special register. -/
def resolveGuard (fn : String) (env : Env) (g : Guard) : Except LinkError (PredRef × Bool) :=
  match lookup env g.pred with
  | some (.reg r) =>
    if r.type = ⟨.pred, 1⟩ then .ok (.reg r, g.negated) else .error (.badGuard fn g.pred)
  | some (.sreg r) =>
    if r.type = ⟨.pred, 1⟩ then .ok (.sreg r, g.negated) else .error (.badGuard fn g.pred)
  | some _ => .error (.badGuard fn g.pred)
  | none   => .error (.unknownName fn g.pred)

variable {Form : Type u}

/-- Resolve and decode one instruction; `pc` is its position. -/
def linkInstr (d : Decoder Form) (cfg : Config) (fn : String) (env : Env) (pc : Nat) (i : Instr) :
    Except LinkError (LStmt Form) :=
  (i.operands.mapM (resolveOperand fn env)).bind fun operands =>
    let li : LInstr :=
      { opcode := i.opcode, mods := i.mods, operands, guarded := i.guard.isSome }
    let g : Except LinkError (Option (PredRef × Bool)) :=
      match i.guard with
      | none   => .ok none
      | some g => (resolveGuard fn env g).map some
    g.bind fun g =>
      match d.decode cfg li with
      | .ok form => .ok { config := cfg, guard := g, instr := li, form }
      | .error e => .error (.decode fn pc e)

/-- Link the statements of a body in order. `pc` counts the instructions so far and `acc`
holds them, the last one first. -/
def linkBody (d : Decoder Form) (fn : String) :
    List Stmt → FuncState → (pc : Nat) → (acc : List (LStmt Form)) →
      Except LinkError (FuncState × List (LStmt Form))
  | [], st, _, acc =>
    if st.env.scopes.length = 1 then .ok (st, acc.reverse) else .error (.unbalancedBlocks fn)
  | .instr i :: rest, st, pc, acc =>
    (linkInstr d st.cfg fn st.env pc i).bind fun s => linkBody d fn rest st (pc + 1) (s :: acc)
  | .decl v :: rest, st, pc, acc =>
    (declare fn v st).bind fun (st, _) => linkBody d fn rest st pc acc
  | .blockOpen :: rest, st, pc, acc =>
    let scope : Scope := { final := blockNames rest 0 pc }
    linkBody d fn rest { st with env := { st.env with scopes := scope :: st.env.scopes } } pc acc
  | .blockClose :: rest, st, pc, acc =>
    match st.env.scopes with
    | _ :: outer :: more =>
      linkBody d fn rest { st with env := { st.env with scopes := outer :: more } } pc acc
    | _ => .error (.unbalancedBlocks fn)
  | .label n :: rest, st, pc, acc =>
    -- From here on the label is declared.
    (bind fn n (.label (.label pc)) st.env).bind fun env =>
      linkBody d fn rest { st with env } pc acc
  | .branchTargets n ls :: rest, st, pc, acc =>
    -- The entries are read with the directive's own name declared (`named`).
    (bind fn n (.label .bucket) st.env).bind fun named =>
    (ls.mapM (labelPc fn named)).bind fun pcs =>
      (bind fn n (.label (.branchTargets pcs)) st.env).bind fun env =>
        linkBody d fn rest { st with env } pc acc
  | .callTargets n fs :: rest, st, pc, acc =>
    (bind fn n (.label .bucket) st.env).bind fun named =>
    (fs.mapM (funcIdx fn named)).bind fun is =>
      (bind fn n (.label (.callTargets is)) st.env).bind fun env =>
        linkBody d fn rest { st with env, targets := st.targets ++ [is] } pc acc
  | .callPrototype n _ _ _ :: rest, st, pc, acc =>
    (bind fn n (.label (.prototype st.protos)) st.env).bind fun env =>
      linkBody d fn rest { st with env, protos := st.protos + 1 } pc acc
  | .pragma _ :: rest, st, pc, acc => linkBody d fn rest st pc acc
  | .target t :: rest, st, pc, acc =>
    linkBody d fn rest { st with cfg := { st.cfg with arch := t.arch } } pc acc

/-- Link one function under the configuration in force where it begins. `globals` and
`funcs` are the module's names. Also returned is the configuration in force after it. -/
def linkFunction (d : Decoder Form) (cfg : Config) (globals : List (String × VarRef))
    (funcs : List (String × Nat)) (f : Function) : Except LinkError (LFunction Form × Config) :=
  let stmts := f.body.getD []
  let st : FuncState := { cfg, env := { globals, funcs } }
  (declareParams f.name f.ret st).bind fun (st, ret) =>
  (declareParams f.name f.params st).bind fun (st, params) =>
    let base : LFunction Form :=
      { name := f.name, kind := f.kind, linkage := f.linkage, config := cfg, ret, params,
        tuning := f.tuning, prototypes := prototypes stmts }
    match f.body with
    | none => .ok ({ base with regs := st.regs, vars := st.vars }, cfg)
    | some _ =>
      -- The parameters and the body share the outermost block.
      let scopes := st.env.scopes.map fun s => { s with final := blockNames stmts 0 0 }
      (linkBody d f.name stmts { st with env := { st.env with scopes } } 0 []).map fun (st, is) =>
        ({ base with regs := st.regs, vars := st.vars, callTargets := st.targets,
                     body := some is }, st.cfg)

/-! ### Variables of a module -/

/-- The declarations of a list with one name each: `name<N>` becomes `N` declarations. -/
def single (ds : List VarDecl) : List VarDecl :=
  ds.flatMap fun d => (declNames d).map fun n => { d with name := n, count := none }

/-- The array shapes of two declarations of a variable agree: the same dimensions, where a
dimension left open in an `.extern` declaration agrees with any size. A dimension a
definition leaves open is the one its initializer gives. -/
def sameShape (d e : VarDecl) : Bool :=
  d.knownDims.length == e.knownDims.length && (d.knownDims.zip e.knownDims).all fun (a, b) =>
    a == b || (a.isNone && d.linkage == .extern) || (b.isNone && e.linkage == .extern)

/-- Two declarations are of the same variable: they agree in state space, type, array shape,
alignment and attributes (so that which of them is kept does not decide whether the
variable is `.unified`). -/
def sameVariable (d e : VarDecl) : Bool :=
  d.space == e.space && d.type == e.type && sameShape d e && d.alignment == e.alignment &&
    d.attrs == e.attrs

/-- What is wrong with two declarations of one module variable, if anything. Two definitions
are a duplicate; a definition next to an `.extern` declaration must be visible to other
modules. -/
def varClash (d e : VarDecl) : Option LinkError :=
  let hidden (def_ other : VarDecl) : Bool := def_.linkage == .none && other.linkage == .extern
  if d.linkage != .extern && e.linkage != .extern then some (.duplicateName "" d.name)
  else if !sameVariable d e || hidden d e || hidden e d then some (.inconsistentVariable d.name)
  else none

/-- The first disagreement between two declarations of one variable. -/
def firstVarClash : List VarDecl → Option LinkError
  | [] => none
  | d :: rest =>
    match rest.findSome? (fun e => if e.name == d.name then varClash d e else none) with
    | some e => some e
    | none   => firstVarClash rest

/-- The module-scope variables, each once, with their names and references. Of several
declarations of one variable the definition is kept; if all are `.extern`, the first that
gives the size, so that the order of two such declarations does not decide whether the
variable has a size; else the first.
Registers at module scope are a pre-3.0 feature and are rejected. -/
def globals (decls : List VarDecl) : Except LinkError (List VarDecl × List (String × VarRef)) :=
  match decls.find? (·.space == .reg) with
  | some d => .error (.badDeclaration "" d.name)
  | none =>
    let all := single decls
    match firstVarClash all with
    | some e => .error e
    | none =>
      let vars := (all.map (·.name)).eraseDups.filterMap fun n =>
        ((all.find? fun d => d.name == n && d.linkage != .extern).or
          (all.find? fun d => d.name == n && d.shape?.isSome)).or (all.find? (·.name == n))
      .ok (vars, vars.zipIdx.map fun (d, i) => (d.name, ⟨.module, i, d.space⟩))

/-! ### Functions and aliases of a module -/

/-- What is wrong with two items for one function, `f` before `g`, if anything. `first` says
that `f` is the first item for the function, the one that fixes its linkage. -/
def clash (first : Bool) (f g : Function) : Option LinkError :=
  if !f.sameSignature g then some (.inconsistentPrototypes f.name)
  -- the attributes of a function are the same wherever it is declared (5.4.8)
  else if f.attrs != g.attrs then some (.inconsistentPrototypes f.name)
  else if f.body.isSome then some (.duplicateName "" f.name)
  else if first && f.linkage == .extern && g.body.isSome then some (.externDefined f.name)
  else if first && !(g.linkage == f.linkage || (g.linkage == .none && f.linkage != .extern)) then
    some (.inconsistentPrototypes f.name)
  else none

/-- The first disagreement between two items for one function; `seen` holds the names of
the functions before these. -/
def firstClash : List Function → (seen : List String) → Option LinkError
  | [], _ => none
  | f :: rest, seen =>
    let first := !seen.contains f.name
    if f.linkage == .extern && f.body.isSome then some (.externDefined f.name) else
    match rest.findSome? (fun g => if g.name == f.name then clash first f g else none) with
    | some e => some e
    | none   => firstClash rest (f.name :: seen)

/-- The linkage of a function: that of its first declaration. -/
def linkageOf (fs : List Function) (name : String) : Linkage :=
  ((fs.find? (·.name == name)).map (·.linkage)).getD .none

/-- The `.alias` directives of a module, as alias and aliasee. -/
def aliases (items : List Item) : List (String × String) :=
  items.filterMap fun
    | .alias a b => some (a, b)
    | _          => none

/-- `.alias a, b` keeps the rules of 11.3.3, apart from the order of declarations, which
`items` checks. -/
def aliasOk (fs : List Function) (a b : String) : Bool :=
  match fs.find? (fun g => g.name == b && g.body.isSome) with
  | none => false
  | some target =>
    target.kind == .func && linkageOf fs b != .weak && fs.any (·.name == a) &&
      (fs.filter (·.name == a)).all fun f => f.body.isNone && f.sameSignature target

/-- The first alias that is given twice or breaks a rule. -/
def firstBadAlias (m : Module) : Option String :=
  let al := aliases m.items
  match firstDuplicate (al.map (·.1)) with
  | some a => some a
  | none   => (al.find? fun (a, b) => !aliasOk m.functions a b).map (·.1)

/-- The first function that is declared, not `.extern`, not an alias, and never defined. -/
def firstUndefined (m : Module) : Option String :=
  let al := (aliases m.items).map (·.1)
  (m.functions.find? fun f =>
    f.body.isNone && linkageOf m.functions f.name != .extern && !al.contains f.name &&
      !m.functions.any fun g => g.name == f.name && g.body.isSome).map (·.name)

/-- Number the functions of a module by name; a declaration and its definition share a
number, and the declaration of an alias gets none. The second list gives each alias the
number of the function it stands for. -/
def funcNames (items : List Item) : List (String × Nat) × List (String × Nat) :=
  let al := aliases items
  let names := (items.filterMap fun
    | .func f => if al.any (·.1 == f.name) then none else some f.name
    | _       => none).eraseDups
  let table := names.zipIdx
  (table, al.filterMap fun (a, b) => (table.lookup b).map fun i => (a, i))

/-- The first name that a module declares both as a variable and as a function, or that is
the name of a special register. -/
def firstShared (m : Module) : Option String :=
  let vars := m.variables.flatMap declNames
  (vars.find? fun n => m.functions.any (·.name == n)).or
    ((vars ++ m.functions.map (·.name)).find? fun n => (SpecialReg.ofName? n).isSome)

/-- Where the pass over the items of a module stands: the configuration in force, the
variables and functions declared so far, and the functions linked so far. -/
structure ModState (Form : Type u) where
  cfg   : Config
  vars  : List (String × VarRef) := []
  funcs : List (String × Nat) := []
  /-- Every variable declaration passed, as linked. -/
  decls : List LVar := []
  acc   : List (LFunction Form) := []

/-- Link the items of a module in order. `allVars` and `allFuncs` give every module-level
name its number, aliases included; a name becomes usable when its declaration is reached.

* The initializer of a variable is resolved where the variable stands.
* A `.target` directive in a function body stays in force for the functions after it.
* A definition replaces the earlier declarations of the same function and keeps their
  linkage. The declarations of aliases (`skip`) are not functions of their own.
* Both names of an `.alias` must be declared before it. -/
def items (d : Decoder Form) (allVars : List (String × VarRef)) (allFuncs : List (String × Nat))
    (linkage : String → Linkage) (skip : List String) :
    List Item → ModState Form → Except LinkError (List LVar × List (LFunction Form))
  | [], st => .ok (st.decls, st.acc)
  | .var v :: rest, st =>
    -- The initializer sees the names declared before the variable.
    let env : Env := { scopes := [], globals := st.vars, funcs := st.funcs }
    ((declNames v).mapM (linkVar "" env v)).bind fun lvs =>
      let here := (declNames v).filterMap fun n => (allVars.lookup n).map fun r => (n, r)
      items d allVars allFuncs linkage skip rest
        { st with vars := st.vars ++ here, decls := st.decls ++ lvs }
  | .alias a b :: rest, st =>
    if (st.funcs.lookup a).isSome ∧ (st.funcs.lookup b).isSome then
      items d allVars allFuncs linkage skip rest st
    else .error (.badAlias a)
  | .func f :: rest, st =>
    -- The function is known inside its own body.
    let here := ((allFuncs.lookup f.name).map fun i => (f.name, i)).toList
    let st := { st with funcs := st.funcs ++ here }
    if skip.contains f.name then items d allVars allFuncs linkage skip rest st else
    (linkFunction d st.cfg st.vars st.funcs f).bind fun (lf, cfg) =>
      let lf := { lf with linkage := linkage f.name }
      let st := { st with cfg }
      if st.acc.any (·.name == f.name) then
        if lf.body.isSome then
          items d allVars allFuncs linkage skip rest
            { st with acc := st.acc.map fun g => if g.name == f.name then lf else g }
        else items d allVars allFuncs linkage skip rest st
      else items d allVars allFuncs linkage skip rest { st with acc := st.acc ++ [lf] }
  | .pragma _ :: rest, st => items d allVars allFuncs linkage skip rest st

/-- Every architecture a module names: in its header, then in its function bodies. -/
def archs (m : Module) : List Arch :=
  ((m.target :: m.moreTargets).map (·.arch) ++ m.functions.flatMap fun f =>
    (f.body.getD []).filterMap fun
      | .target t => some t.arch
      | _         => none).eraseDups

end Link

/-- Link a module. -/
def link {Form : Type u} (d : Decoder Form) (m : Module) : Except LinkError (LModule Form) :=
  match Link.firstClash m.functions [] with
  | some e => .error e
  | none =>
    match Link.firstBadAlias m with
    | some a => .error (.badAlias a)
    | none =>
      match Link.firstUndefined m with
      | some n => .error (.undefinedFunction n)
      | none =>
        (Link.globals m.variables).bind fun (vars, globals) =>
          match Link.firstShared m with
          | some n => .error (.duplicateName "" n)
          | none =>
            let (table, aliases) := Link.funcNames m.items
            (Link.items d globals (aliases ++ table) (Link.linkageOf m.functions)
              (aliases.map (·.1)) m.items { cfg := m.config }).map fun (decls, funcs) =>
              -- Each variable as linked where the declaration that is kept stands.
              let vars := vars.map fun v =>
                (decls.find? (·.decl == v)).getD { decl := v, shape := v.shape? }
              { version := m.version, config := m.config, archs := Link.archs m, vars, funcs,
                aliases }

end PTX
