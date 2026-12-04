module

public import PTXLean.Core.Config
public import PTXLean.Core.Syntax.Instr

/-!
# Modules as written: definitions

The tree a PTX source file denotes: the header, then variable declarations and functions;
a function has parameters and a body of statements.

A module can name more than one target. `ptxas` takes further `.target` directives in two
places: directly after the first one in the header (`Module.moreTargets`), and as a
statement in a function body (`Stmt.target`).

Two things are flat lists with markers where the text nests, so that every type here is
free of self-nesting and equality is decidable: a block `{ ... }` in a function body appears
as `Stmt.blockOpen` and `Stmt.blockClose` around its statements, and an initializer
`{ {1, 2}, {3} }` is a list of `InitItem`s with `open` and `close`. `Check` requires the
markers to be balanced.

Left out because they carry no meaning for execution: comments, the debugging directives
(`.file`, `.loc`, `.section` and the like) and metadata sections. The parser drops them.
-/

@[expose] public section

namespace PTX

/-- State spaces (spec Table 6). -/
inductive StateSpace where
  | reg | sreg | const | global | «local» | param | shared | tex
deriving DecidableEq, Repr

/-- Linking directives (11.7). -/
inductive Linkage where
  /-- no directive: visible in this module only -/
  | none
  | extern | visible | weak | common
deriving DecidableEq, Repr

/-- What a variable is declared as: data of a variable type, or one of the opaque texture,
sampler and surface types (5.3). -/
inductive DeclType where
  | data (t : VarType)
  | texref | samplerref | surfref
deriving DecidableEq, Repr

/-- The `.ptr` attribute of a kernel parameter (5.1.6.3): the parameter is a pointer into
`space` (a generic address if none is given) to memory aligned to `align` bytes. -/
structure PtrAttr where
  space : Option StateSpace := none
  align : Option Nat := none
deriving DecidableEq, Repr

/-- An attribute from `.attribute(...)` (5.4.8), e.g. `.managed`, or `.unified(19, 95)` with
its two integers. -/
structure Attribute where
  name : String
  args : List ConstExpr := []
deriving DecidableEq, Repr

/-- One element of an initializer (5.4.4). -/
inductive InitValue where
  /-- A constant expression. -/
  | const (e : ConstExpr)
  /-- The address of a variable or function plus an offset: its offset within its state
  space, or its generic address when written `generic(name)`. -/
  | addr (name : String) (offset : ConstExpr) (generic : Bool := false)
deriving DecidableEq, Repr

/-- A piece of an initializer: a brace, or a value, optionally under the `mask()` operator
(e.g. `0xFF00(foo)`, which selects one byte of the value). -/
inductive InitItem where
  | «open»
  | close
  | value (v : InitValue) (mask : Option Nat := none)
deriving DecidableEq, Repr

/-- A variable declaration, at module scope, in a function body or as a parameter. -/
structure VarDecl where
  linkage : Linkage := .none
  space   : StateSpace
  /-- `.align N` -/
  align   : Option Nat := none
  attrs   : List Attribute := []
  type    : DeclType
  /-- `.ptr`, on kernel parameters -/
  ptr     : Option PtrAttr := none
  name    : String
  /-- `name<N>` declares `name0` to `name(N-1)` (5.4.6). -/
  count   : Option Nat := none
  /-- Array dimensions; `none` is an unsized dimension `[]`. -/
  dims    : List (Option Nat) := []
  init    : List InitItem := []
deriving DecidableEq, Repr

/-- The alignment of a declared variable in bytes: the one given, or by default the size of
the base type for scalars and arrays and the size of the whole vector for vectors (5.4.5).
The opaque types have none. -/
def VarDecl.alignment (d : VarDecl) : Option Nat :=
  match d.align, d.type with
  | some a, _       => some a
  | none,   .data t => some (t.width / 8)
  | none,   _       => none

/-- A directive with numeric arguments that tunes or constrains a function, such as
`.maxntid 16, 16, 4`, `.reqntid 256`, `.noreturn` or `.explicitcluster`. The name is kept
without the dot. -/
structure Tuning where
  name : String
  args : List Nat := []
deriving DecidableEq, Repr

/-- What follows `.target`: an architecture and platform options (11.1.2). -/
structure Target where
  arch    : Arch
  options : TargetOptions := {}
deriving DecidableEq, Repr

/-- A statement in a function body. -/
inductive Stmt where
  /-- `name:` -/
  | label (name : String)
  | instr (i : Instr)
  | decl (d : VarDecl)
  /-- `{` -/
  | blockOpen
  /-- `}` -/
  | blockClose
  /-- `name: .branchtargets L1, L2, ...`: the possible targets of an indexed branch (11.4.1).
  The three directives that follow are written with a label, which is how instructions refer
  to them; the label is part of the statement here. -/
  | branchTargets (name : String) (labels : List String)
  /-- `name: .calltargets f1, f2, ...`: the possible targets of an indirect call (11.4.2). -/
  | callTargets (name : String) (funcs : List String)
  /-- `name: .callprototype (ret) _ (params)`: the signature of an indirect call (11.4.3). -/
  | callPrototype (name : String) (ret params : List VarDecl) (tuning : List Tuning := [])
  /-- `.pragma "text"` -/
  | pragma (text : String)
  /-- A later `.target` directive: from here on, in this function and in those after it,
  features are checked against this architecture (11.1.2). It is not tied to the block it
  stands in. `ptxas` accepts the directive here and not between the items of a module. -/
  | target (t : Target)
deriving DecidableEq, Repr

inductive FuncKind where
  /-- `.entry`: a kernel -/
  | entry
  /-- `.func`: a device function -/
  | func
deriving DecidableEq, Repr

/-- A kernel or device function. Without a body it is a declaration. -/
structure Function where
  kind    : FuncKind
  linkage : Linkage := .none
  attrs   : List Attribute := []
  name    : String
  /-- Return parameters; at most one on the targets in scope. -/
  ret     : List VarDecl := []
  params  : List VarDecl := []
  tuning  : List Tuning := []
  body    : Option (List Stmt) := none
deriving DecidableEq, Repr

namespace Function

/-- Two parameters agree as far as a signature is concerned: state space, type, array shape
and alignment. Names do not matter. -/
def sameParam (d e : VarDecl) : Bool :=
  d.space == e.space && d.type == e.type && d.dims == e.dims && d.count == e.count &&
    d.alignment == e.alignment

/-- Two parameter lists agree. -/
def sameParams (ds es : List VarDecl) : Bool :=
  ds.length == es.length && (ds.zip es).all fun (d, e) => sameParam d e

/-- The directives of a device function that are part of its prototype: `.noreturn` and
the two that say how many registers it preserves (11.3.2). Those of a kernel are about
its launch and are not compared. -/
def promises (f : Function) : List Tuning :=
  if f.kind == .func then
    f.tuning.filter fun t =>
      t.name == "noreturn" || t.name == "abi_preserve" || t.name == "abi_preserve_control"
  else []

/-- Two functions have the same signature: both kernels or both device functions, with
return values and parameters that agree, and for device functions the same directives of
the prototype: "directives, if any specified, for a function, e.g. `.noreturn`, must be
specified consistently between function declaration and definition" (11.3.2). Linkage is
not part of it. -/
def sameSignature (f g : Function) : Bool :=
  f.kind == g.kind && sameParams f.ret g.ret && sameParams f.params g.params &&
    f.promises.all (g.promises.contains ·) && g.promises.all (f.promises.contains ·)

end Function

/-- A top-level item of a module. -/
inductive Item where
  | var (d : VarDecl)
  | func (f : Function)
  /-- `.alias a, b`: `a` is another name for the function `b` (11.3.3). -/
  | «alias» (name aliasee : String)
  /-- A module-scope `.pragma`. -/
  | pragma (text : String)
deriving DecidableEq, Repr

/-- A PTX module. -/
structure Module where
  version     : Version
  target      : Target
  /-- Further `.target` directives of the header, which may follow the first directly. -/
  moreTargets : List Target := []
  /-- `.address_size`; 32 if absent (11.1.3). -/
  addressSize : Option AddrSize := none
  items       : List Item := []
deriving DecidableEq, Repr

namespace Module

/-- The texturing mode the header declares, if it does: that of the first `.target` of the
header that names one. The others must not name another (`Check`). -/
def texMode? (m : Module) : Option TexMode :=
  (m.target :: m.moreTargets).findSome? (·.options.texMode)

/-- The configuration a module starts under: the architecture of the last `.target` of the
header, the texturing mode the header declares, and the other options of the first
`.target`. -/
def config (m : Module) : Config where
  version     := m.version
  arch        := ((m.moreTargets.getLast?).getD m.target).arch
  addressSize := m.addressSize.getD .a32
  options     := { m.target.options with texMode := m.texMode? }

/-- The functions of a module, declarations included. -/
def functions (m : Module) : List Function :=
  m.items.filterMap fun
    | .func f => some f
    | _       => none

/-- The module-scope variable declarations. -/
def variables (m : Module) : List VarDecl :=
  m.items.filterMap fun
    | .var d => some d
    | _      => none

/-- The kernels a module defines. -/
def entries (m : Module) : List Function :=
  m.functions.filter fun f => f.kind == .entry && f.body.isSome

end Module

namespace Function

/-- The instructions of a function body, in order. -/
def instrs (f : Function) : List Instr :=
  (f.body.getD []).filterMap fun
    | .instr i => some i
    | _        => none

end Function

end PTX
