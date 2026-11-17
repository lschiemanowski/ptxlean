module

public import PTXLean.Core.Linked.Basic

/-!
# Linking: definitions

`link` turns a module as written into a linked module: it numbers registers and variables,
finds the position of every label, resolves every name in every operand, evaluates constant
expressions, and hands each instruction to the decoder.

Names are looked up in this order: the enclosing blocks of the function, innermost first
(registers and variables, including the formal parameters); the labels of the function; the
variables of the module; the functions of the module; the special registers.

Linking is per module. Combining several modules (`.extern`, `.weak`, `.common`) is not
modelled; a function that is declared and never defined is kept without a body.
-/

@[expose] public section

namespace PTX

universe u

/-- Why a module could not be linked. `where_` names the function concerned, or is empty for
module scope. -/
inductive LinkError where
  /-- A name is used and not declared. -/
  | unknownName (where_ name : String)
  /-- A name is declared twice in one scope, or two labels or functions share a name. -/
  | duplicateName (where_ name : String)
  /-- A name is used where it makes no sense, e.g. a label with a vector component. -/
  | badUse (where_ name : String)
  /-- A constant expression has no value. -/
  | badConstant (where_ : String)
  /-- A declaration the core does not accept, e.g. a register array. -/
  | badDeclaration (where_ name : String)
  /-- `{` and `}` do not match. -/
  | unbalancedBlocks (where_ : String)
  /-- A guard that is not a predicate register. -/
  | badGuard (where_ name : String)
  /-- The decoder rejected instruction number `pc`. -/
  | decode (where_ : String) (pc : Nat) (e : DecodeError)
deriving DecidableEq, Repr

/-- What a name declared in a function stands for. -/
inductive Binding where
  | reg (r : RegRef)
  | var (v : VarRef)
deriving DecidableEq, Repr

/-- What a label stands for. -/
inductive LabelTarget where
  | pc (n : Nat)
  | branchTargets (labels : List String)
  | callTargets (funcs : List String)
  | prototype (idx : Nat)
deriving DecidableEq, Repr

/-- The names in force at one point of a function. -/
structure Env where
  /-- The enclosing blocks, innermost first. -/
  scopes  : List (List (String × Binding)) := [[]]
  labels  : List (String × LabelTarget) := []
  globals : List (String × VarRef) := []
  funcs   : List (String × Nat) := []

/-- The registers and variables a function has accumulated while being linked. -/
structure FuncState where
  regs : List VarType := []
  vars : List VarDecl := []
  env  : Env := {}

namespace Link

/-- The names a declaration introduces: `name`, or `name0` to `name(N-1)` for `name<N>`. -/
def declNames (d : VarDecl) : List String :=
  match d.count with
  | none   => [d.name]
  | some n => (List.range n).map fun k => d.name ++ decimal k

/-- Add one name to the innermost scope. -/
def bind (fn name : String) (b : Binding) (env : Env) : Except LinkError Env :=
  match env.scopes with
  | [] => .error (.unbalancedBlocks fn)
  | scope :: outer =>
    if (scope.lookup name).isSome then .error (.duplicateName fn name)
    else .ok { env with scopes := ((name, b) :: scope) :: outer }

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
    let b := Binding.var ⟨.function, st.vars.length, d.space⟩
    (bind fn name b st.env).map fun env =>
      ({ st with vars := st.vars ++ [{ d with name, count := none }], env }, b)

/-- Declare all the names of a declaration, in order. -/
def declare (fn : String) (d : VarDecl) (st : FuncState) :
    Except LinkError (FuncState × List Binding) :=
  (declNames d).foldlM (init := (st, []))
    fun (st, bs) name => (declareOne fn d st name).map fun (st, b) => (st, bs ++ [b])

/-- Declare a list of formal parameters. -/
def declareParams (fn : String) (ds : List VarDecl) (st : FuncState) :
    Except LinkError (FuncState × List ParamRef) :=
  ds.foldlM (init := (st, []))
    fun (st, ps) d => (declare fn d st).map fun (st, bs) =>
      (st, ps ++ bs.map fun
        | .reg r => ParamRef.reg r
        | .var v => ParamRef.var v)

/-- The labels of a body. A label directly before a `.branchtargets`, `.calltargets` or
`.callprototype` directive names that directive; any other label names the position of the
next instruction. `pc` counts instructions and `k` prototypes. -/
def scanLabels : List Stmt → (pc k : Nat) → List (String × LabelTarget)
  | [], _, _ => []
  | .label n :: .branchTargets ls :: rest, pc, k => (n, .branchTargets ls) :: scanLabels rest pc k
  | .label n :: .callTargets fs :: rest, pc, k => (n, .callTargets fs) :: scanLabels rest pc k
  | .label n :: .callPrototype _ _ _ :: rest, pc, k =>
    (n, .prototype k) :: scanLabels rest pc (k + 1)
  | .label n :: rest, pc, k => (n, .pc pc) :: scanLabels rest pc k
  | .instr _ :: rest, pc, k => scanLabels rest (pc + 1) k
  | .callPrototype _ _ _ :: rest, pc, k => scanLabels rest pc (k + 1)
  | _ :: rest, pc, k => scanLabels rest pc k

/-- The first name that occurs twice in a list. -/
def firstDuplicate : List String → Option String
  | [] => none
  | n :: rest => if rest.contains n then some n else firstDuplicate rest

/-- The prototypes of a body, in order. -/
def prototypes (body : List Stmt) : List Prototype :=
  body.filterMap fun
    | .callPrototype ret params tuning => some { ret, params, tuning }
    | _ => none

/-- What a name is bound to, in general. -/
inductive Resolved where
  | reg (r : RegRef)
  | var (v : VarRef)
  | label (t : LabelTarget)
  | func (f : Nat)
  | sreg (r : SpecialReg)

/-- Look a name up; see the file header for the order. -/
def lookup (env : Env) (name : String) : Option Resolved :=
  match env.scopes.findSome? (fun (s : List (String × Binding)) => s.lookup name) with
  | some (.reg r) => some (.reg r)
  | some (.var v) => some (.var v)
  | none =>
    match env.labels.lookup name with
    | some t => some (.label t)
    | none =>
      match env.globals.lookup name with
      | some v => some (.var v)
      | none =>
        match env.funcs.lookup name with
        | some f => some (.func f)
        | none => (SpecialReg.ofName? name).map .sreg

/-- The position a label names. -/
def labelPc (fn : String) (env : Env) (name : String) : Except LinkError Nat :=
  match env.labels.lookup name with
  | some (.pc n) => .ok n
  | some _       => .error (.badUse fn name)
  | none         => .error (.unknownName fn name)

/-- The index of a function. -/
def funcIdx (fn : String) (env : Env) (name : String) : Except LinkError Nat :=
  match env.funcs.lookup name with
  | some f => .ok f
  | none   => .error (.unknownName fn name)

/-- Resolve an atom. -/
def resolveAtom (fn : String) (env : Env) : Atom → Except LinkError LAtom
  | .bucket => .ok .bucket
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
    | some (.reg r)  => .ok (.reg r comp)
    | some (.sreg r) => .ok (.sreg r comp)
    | some other =>
      if comp.isSome then .error (.badUse fn name) else
      match other with
      | .var v => .ok (.var v)
      | .func f => .ok (.func f)
      | .label (.pc n) => .ok (.label n)
      | .label (.prototype p) => .ok (.prototype p)
      | .label (.branchTargets ls) => (ls.mapM (labelPc fn env)).map .branchTargets
      | .label (.callTargets fs) => (fs.mapM (funcIdx fn env)).map .callTargets
      | .reg r => .ok (.reg r)
      | .sreg r => .ok (.sreg r)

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

/-- Resolve a guard: it must name a scalar predicate register. -/
def resolveGuard (fn : String) (env : Env) (g : Guard) : Except LinkError (RegRef × Bool) :=
  match lookup env g.pred with
  | some (.reg r) =>
    if r.type = ⟨.pred, 1⟩ then .ok (r, g.negated) else .error (.badGuard fn g.pred)
  | some _ => .error (.badGuard fn g.pred)
  | none   => .error (.unknownName fn g.pred)

variable {Form : Type u}

/-- Resolve and decode one instruction; `pc` is its position. -/
def linkInstr (d : Decoder Form) (cfg : Config) (fn : String) (env : Env) (pc : Nat) (i : Instr) :
    Except LinkError (LStmt Form) :=
  (i.operands.mapM (resolveOperand fn env)).bind fun operands =>
    let li : LInstr := { opcode := i.opcode, mods := i.mods, operands }
    let g : Except LinkError (Option (RegRef × Bool)) :=
      match i.guard with
      | none   => .ok none
      | some g => (resolveGuard fn env g).map some
    g.bind fun g =>
      match d.decode cfg li with
      | .ok form => .ok { guard := g, instr := li, form }
      | .error e => .error (.decode fn pc e)

/-- Link the statements of a body in order; `acc` holds the instructions so far. -/
def linkBody (d : Decoder Form) (cfg : Config) (fn : String) :
    List Stmt → FuncState → List (LStmt Form) → Except LinkError (FuncState × List (LStmt Form))
  | [], st, acc =>
    if st.env.scopes.length = 1 then .ok (st, acc) else .error (.unbalancedBlocks fn)
  | .instr i :: rest, st, acc =>
    (linkInstr d cfg fn st.env acc.length i).bind fun s => linkBody d cfg fn rest st (acc ++ [s])
  | .decl v :: rest, st, acc =>
    (declare fn v st).bind fun (st, _) => linkBody d cfg fn rest st acc
  | .blockOpen :: rest, st, acc =>
    linkBody d cfg fn rest { st with env := { st.env with scopes := [] :: st.env.scopes } } acc
  | .blockClose :: rest, st, acc =>
    match st.env.scopes with
    | _ :: outer :: more =>
      linkBody d cfg fn rest { st with env := { st.env with scopes := outer :: more } } acc
    | _ => .error (.unbalancedBlocks fn)
  | _ :: rest, st, acc => linkBody d cfg fn rest st acc

/-- Link one function. `globals` and `funcs` are the module's names. -/
def linkFunction (d : Decoder Form) (cfg : Config) (globals : List (String × VarRef))
    (funcs : List (String × Nat)) (f : Function) : Except LinkError (LFunction Form) :=
  let stmts := f.body.getD []
  let labels := scanLabels stmts 0 0
  match firstDuplicate (labels.map (·.1)) with
  | some n => .error (.duplicateName f.name n)
  | none =>
    let st : FuncState := { env := { labels, globals, funcs } }
    (declareParams f.name f.ret st).bind fun (st, ret) =>
    (declareParams f.name f.params st).bind fun (st, params) =>
      let base : LFunction Form :=
        { name := f.name, kind := f.kind, linkage := f.linkage, config := cfg, ret, params,
          tuning := f.tuning, prototypes := prototypes stmts }
      match f.body with
      | none => .ok { base with regs := st.regs, vars := st.vars }
      | some _ =>
        (linkBody d cfg f.name stmts st []).map fun (st, is) =>
          { base with regs := st.regs, vars := st.vars, body := some is }

/-- The module-scope variables, each declared once, with their names and references.
Registers at module scope are a pre-3.0 feature and are rejected. -/
def globals : List VarDecl → (idx : Nat) → Except LinkError (List VarDecl × List (String × VarRef))
  | [], _ => .ok ([], [])
  | d :: rest, idx =>
    if d.space = .reg then .error (.badDeclaration "" d.name) else
    let names := declNames d
    let here := names.zipIdx.map fun (n, k) => (n, (⟨.module, idx + k, d.space⟩ : VarRef))
    (globals rest (idx + names.length)).map fun (ds, refs) =>
      (names.map (fun n => { d with name := n, count := none }) ++ ds, here ++ refs)

/-- Number the functions of a module by name; a declaration and its definition share a
number. Aliases get the number of the function they name. -/
def funcNames (items : List Item) : List (String × Nat) :=
  let names := (items.filterMap fun
    | .func f => some f.name
    | _       => none).eraseDups
  let table := names.zipIdx
  table ++ items.filterMap fun
    | .alias a b => (table.lookup b).map fun i => (a, i)
    | _          => none

/-- Link the functions of a module in order, following later `.target` directives. A
definition replaces an earlier declaration of the same function. -/
def functions (d : Decoder Form) (globals : List (String × VarRef)) (funcs : List (String × Nat)) :
    List Item → Config → List (LFunction Form) → Except LinkError (List (LFunction Form))
  | [], _, acc => .ok acc
  | .target t :: rest, cfg, acc =>
    functions d globals funcs rest { cfg with arch := t.arch, options := t.options } acc
  | .func f :: rest, cfg, acc =>
    (linkFunction d cfg globals funcs f).bind fun lf =>
      match acc.find? (·.name == f.name) with
      | none => functions d globals funcs rest cfg (acc ++ [lf])
      | some old =>
        if old.body.isSome ∧ lf.body.isSome then .error (.duplicateName "" f.name)
        else if lf.body.isSome then
          functions d globals funcs rest cfg (acc.map fun g => if g.name == f.name then lf else g)
        else functions d globals funcs rest cfg acc
  | _ :: rest, cfg, acc => functions d globals funcs rest cfg acc

end Link

/-- Link a module. -/
def link {Form : Type u} (d : Decoder Form) (m : Module) : Except LinkError (LModule Form) :=
  (Link.globals m.variables 0).bind fun (vars, globals) =>
    match Link.firstDuplicate (globals.map (·.1)) with
    | some n => .error (.duplicateName "" n)
    | none =>
      (Link.functions d globals (Link.funcNames m.items) m.items m.config []).map fun funcs =>
        { version := m.version, config := m.config, vars, funcs }

end PTX
