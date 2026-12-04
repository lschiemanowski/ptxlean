module

public import PTXLean.Core.Syntax
public import PTXLean.Core.Linked.Features

/-!
# Linked programs: definitions

The form of a program that is executed. Compared with the syntax:

* every name is resolved: a register is a number with its type, a variable is a reference
  into a table of declarations, a label is a position, a function is an index;
* every constant expression is evaluated, in operands and in initializers;
* a function body is its instructions only, so a position (`pc`) is an index into it;
  declarations, labels and block markers are gone;
* every instruction is decoded once, into a `Form`.

`Form` is a parameter. The core does not know what a decoded instruction looks like; the
instruction set supplies the type together with a `Decoder`, the static half of the
instruction interface. Its dynamic half, what a form does when executed, is supplied to the
kernel (layer 3) for the same `Form`.
-/

@[expose] public section

namespace PTX

universe u

/-- A register of a function: its number in the function's register file, and its type. -/
structure RegRef where
  id   : Nat
  type : VarType
deriving DecidableEq, Repr

/-- Whether a variable is declared at module scope or inside a function. -/
inductive VarScope where
  | module
  | function
deriving DecidableEq, Repr

/-- A variable in memory: an index into the module's or the function's table of variables,
with its state space. -/
structure VarRef where
  scope : VarScope
  idx   : Nat
  space : StateSpace
deriving DecidableEq, Repr

/-- A resolved atom. -/
inductive LAtom where
  /-- A register, or one component of a vector register. -/
  | reg (r : RegRef) (comp : Option (Fin 4) := none)
  /-- A special register, or one component of it. -/
  | sreg (r : SpecialReg) (comp : Option (Fin 4) := none)
  /-- The value of a register plus a constant (inside an address). -/
  | regOff (r : RegRef) (offset : Const)
  /-- The address of a variable plus a constant. -/
  | var (v : VarRef) (offset : Const := .s64 0)
  /-- A constant. -/
  | imm (c : Const)
  /-- A position in the current function. -/
  | label (pc : Nat)
  /-- The table of an indexed branch: the label of a `.branchtargets` directive. -/
  | branchTargets (pcs : List Nat)
  /-- A function, as an index into the module's functions. -/
  | func (f : Nat)
  /-- The possible targets of an indirect call: the label of a `.calltargets` directive. -/
  | callTargets (fs : List Nat)
  /-- The signature of an indirect call: the label of a `.callprototype` directive, as an
  index into the function's prototypes. -/
  | prototype (p : Nat)
  /-- The bit bucket. -/
  | bucket
  /-- The complement of a predicate register (`!p`), as a source. -/
  | notReg (r : RegRef)
deriving DecidableEq, Repr

/-- A resolved operand: the same shapes as in the syntax, over resolved atoms. -/
abbrev LOperand := OperandOf LAtom

/-- An instruction with resolved operands, not yet decoded. This is what a decoder sees.

The guard is evaluated by the kernel, the same way for every instruction, and is not part
of what an instruction does. But whether there is one is a fact a decoder may need: PTX
forbids a guard on some instructions, such as a `st.param` that passes an argument (7.1;
`ptxas` rejects it, `scripts/probes/operands.sh`). So `guarded` says whether the
instruction stands under a guard, and no more. -/
structure LInstr where
  opcode   : String
  mods     : List String := []
  operands : List LOperand := []
  /-- The instruction stands under a guard (`@p` or `@!p`). -/
  guarded  : Bool := false
deriving DecidableEq, Repr

/-- Why an instruction could not be decoded. -/
inductive DecodeError where
  /-- No instruction has this opcode. -/
  | unknownOpcode (opcode : String)
  /-- The instruction exists in PTX, but this instruction set does not define it (yet). -/
  | unsupported (reason : String)
  /-- This is not a valid instruction: wrong modifiers, operand shapes or operand types. -/
  | invalid (reason : String)
deriving DecidableEq, Repr

/-- The static half of the instruction interface: how instructions are decoded and which
features each decoded form uses. It is supplied by the instruction set. -/
structure Decoder (Form : Type u) where
  /-- Decode an instruction under the configuration in force. This is also where operands
  are checked against the instruction's type. -/
  decode   : Config → LInstr → Except DecodeError Form
  /-- The features a form depends on; each must be available for the module to be valid. -/
  features : Form → List Feature

/-- What a guard reads: a predicate register, or a special register that is a predicate
(`%is_explicit_cluster` is the only one). -/
inductive PredRef where
  | reg (r : RegRef)
  | sreg (r : SpecialReg)
deriving DecidableEq, Repr

/-- One instruction of a linked function. -/
structure LStmt (Form : Type u) where
  /-- The configuration in force where the instruction stands: the module's, with the
  architecture of the last `.target` directive before it. The instruction was decoded under
  it, and its features are checked against it. -/
  config : Config
  /-- The guard: a predicate, and whether it is negated. -/
  guard : Option (PredRef × Bool) := none
  /-- The instruction as resolved, kept for reports and static checks. -/
  instr : LInstr
  /-- The instruction as decoded. -/
  form  : Form

/-- One element of an initializer, resolved. -/
inductive LInit where
  /-- The low bits of `v`, as many as the element has. -/
  | bits (v : BitVec 64)
  /-- The address of a `.global` or `.const` variable plus `offset`: its offset in its state
  space, or its generic address. With `byte`, only that byte of the address, counted from
  the least significant (the `mask()` operator). -/
  | var (v : VarRef) (offset : BitVec 64 := 0) (generic : Bool := false)
      (byte : Option Nat := none)
  /-- The address of a function, as an index into the module's functions. -/
  | func (f : Nat) (byte : Option Nat := none)
deriving DecidableEq, Repr

/-- A variable in memory, of a module or of a function. -/
structure LVar where
  /-- The declaration, under one name. -/
  decl  : VarDecl
  /-- The array dimensions, complete; empty for a variable that is not an array. `none`
  where the declaration leaves the size open: an `.extern` variable or a formal parameter
  declared with `[]`. -/
  shape : Option (List Nat) := some []
  /-- The elements of the initializer in order, each of the variable's base type. The
  elements after them are zero. -/
  init  : List LInit := []
deriving DecidableEq, Repr

namespace LVar

def name (v : LVar) : String := v.decl.name

def space (v : LVar) : StateSpace := v.decl.space

/-- The number of bytes of one element of the base type. -/
def elemBytes (v : LVar) : Nat := v.decl.elemBytes / v.decl.vecLen

/-- The number of bytes the variable occupies, if its shape is complete. -/
def size? (v : LVar) : Option Nat :=
  v.shape.map fun dims => dims.foldl (· * ·) v.decl.elemBytes

/-- The functions of a call table (9.7.14.5): "an array initialized to a list of function
names". `none` for a variable that is none: one that is not an array of one dimension, one
without an initializer, or one with an element that is not the address of a function.
(`ptxas` takes none of these as the list of targets of an indirect call: for a variable
that is not an array, or an array of arrays, it says "Label or .u32/.u64/.u8 array
expected".) -/
def callTable? (v : LVar) : Option (List Nat) :=
  if v.decl.dims.length != 1 || v.init.isEmpty then none
  else v.init.mapM fun
    | .func f none => some f
    | _            => none

end LVar

/-- A formal parameter: a register or a variable of the function. -/
inductive ParamRef where
  | reg (r : RegRef)
  | var (v : VarRef)
deriving DecidableEq, Repr

/-! ## Call sites

What a `call` instruction says, as data. The kernel makes the call from it (`Step.call`),
so the instruction set only decodes it. -/

/-- What a call passes for a parameter: a register or a `.param` variable of the caller, or
a constant (7.1). -/
inductive Arg where
  | reg (r : RegRef)
  | var (v : VarRef)
  | const (c : Const)
deriving DecidableEq, Repr

/-- Where a call wants a return value: a register or a `.param` variable of the caller. -/
inductive RetDest where
  | reg (r : RegRef)
  | var (v : VarRef)
deriving DecidableEq, Repr

/-- A call: the function, as an index into the module's functions, what is passed for each
of its parameters, and where each of its return values goes.

`proto` is for an indirect call through a `.callprototype` directive: the index of the
prototype among those of the caller. The function must then have the signature of the
prototype, whatever the operands are (9.7.14.5). -/
structure Call where
  func  : Nat
  args  : List Arg := []
  rets  : List RetDest := []
  proto : Option Nat := none
deriving DecidableEq, Repr

/-- The signature given by a `.callprototype` directive. -/
structure Prototype where
  ret    : List VarDecl
  params : List VarDecl
  tuning : List Tuning := []
deriving DecidableEq, Repr

/-- A linked function. -/
structure LFunction (Form : Type u) where
  name       : String
  kind       : FuncKind
  linkage    : Linkage := .none
  /-- The configuration in force where the function begins. A `.target` directive in the
  body changes it for the instructions that follow; each carries its own. -/
  config     : Config
  /-- The register file: register `i` has type `regs[i]`. -/
  regs       : List VarType := []
  /-- The function's variables in memory, each declared once (a declaration `x<3>` gives
  three): parameters in `.param` space, the parameter blocks of call sites, `.local`
  variables, and the `.global`, `.const` and `.shared` variables declared in the body. -/
  vars       : List LVar := []
  ret        : List ParamRef := []
  params     : List ParamRef := []
  tuning     : List Tuning := []
  prototypes : List Prototype := []
  /-- The lists of its `.calltargets` directives, in order: the functions each names. An
  indirect call carries the list it uses (`LAtom.callTargets`); the lists are kept here so
  that a rule on the directive can be checked where no call uses it. -/
  callTargets : List (List Nat) := []
  /-- The instructions; `none` for a function that is declared and not defined. -/
  body       : Option (List (LStmt Form)) := none

/-- A linked module. -/
structure LModule (Form : Type u) where
  version : Version
  /-- The configuration given by the module header. -/
  config  : Config
  /-- Every architecture the module names, in its header and in later `.target` directives.
  The module runs only on devices that support the features of the highest of them
  (11.1.2). -/
  archs   : List Arch := []
  /-- The module-scope variables, each once. -/
  vars    : List LVar := []
  /-- The functions. A function that is only declared (`.extern`) has no body. -/
  funcs   : List (LFunction Form) := []
  /-- The names given by `.alias`, each with the index of the function it stands for. -/
  aliases : List (String × Nat) := []

namespace LModule

variable {Form : Type u}

/-- The function with the given name or alias. -/
def func? (m : LModule Form) (name : String) : Option (LFunction Form) :=
  match m.aliases.lookup name with
  | some i => m.funcs[i]?
  | none   => m.funcs.find? (·.name == name)

/-- The kernels the module defines. -/
def entries (m : LModule Form) : List (LFunction Form) :=
  m.funcs.filter fun f => f.kind == .entry && f.body.isSome

/-- **The scope of the model.** The module is of PTX 7.0 to 9.5, and every function and
every instruction of it stands under a target that has semantics here (`sm_70` or higher;
`Config.hasSemantics`). A version above 9.5 is one the spec this follows does not
describe ("tools that support an equal or greater version number", 11.1.1). And no
variable of it is declared `.unified`: such a variable is read-only and loaded with a
qualifier that is not defined here, so a module that has one is given no launch.

This is asked of all the code of the module and not only of what a kernel can reach: what
a launch can reach through a call table or a pointer is not known from its text, and a
module that mixes targets from both sides of the floor is not one the model is for. A
`.target` directive in a function body can lower the target for the instructions that
follow it, so the configuration of the entry alone does not say it (found in a review,
2026-12-02): a kernel for `sm_80` could go on with `.target sm_60` and execute a
collective instruction by the rule of `sm_70`, where the spec asks more of the older
targets. A module of an older version is PTX with forms that were removed since. -/
def inScope (m : LModule Form) : Bool :=
  decide ((⟨7, 0⟩ : Version) ≤ m.version) && decide (m.version ≤ (⟨9, 5⟩ : Version)) &&
  -- A variable with `.attribute(.unified(..))` is "read-only and must be loaded by
  -- specifying `.unified` qualifier" (5.4.8), which no load here can say.
  (m.vars ++ m.funcs.flatMap (·.vars)).all (fun v => !v.decl.attrs.any (·.name == "unified")) &&
  m.funcs.all fun f =>
    f.config.hasSemantics && (f.body.getD []).all fun st => st.config.hasSemantics

end LModule

end PTX
