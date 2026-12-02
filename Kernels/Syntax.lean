module

public import PTXLean.Core

/-!
# Writing a kernel as a syntax tree

Short names for the parts of a module, so that a kernel written in Lean reads like its PTX
text. Nothing here has a meaning of its own: each is a constructor of `PTX.Module` with
the usual fields filled in.
-/

@[expose] public section

namespace PTX.Kernels.Syntax

/-- A scalar declaration. -/
def decl (space : StateSpace) (t : DataType) (name : String) : VarDecl :=
  { space, type := .data ⟨t, 1⟩, name }

/-- `.reg .t name;` -/
def reg (t : DataType) (name : String) : Stmt := .decl (decl .reg t name)

/-- `.param .t name`, in the parameter list of a function. -/
def par (t : DataType) (name : String) : VarDecl := decl .param t name

/-- An instruction, under a guard `@pred` if one is given. -/
def ins (opcode : String) (mods : List String) (operands : List Operand)
    (guard : Option String := none) : Stmt :=
  .instr { guard := guard.map fun pred => { pred }, opcode, mods, operands }

/-- A register, a variable or a label by its name. -/
def r (name : String) : Operand := .name name

/-- An integer constant. -/
def n (k : Nat) : Operand := .const (.int k)

/-- A single-precision constant by its bits, `0f...`. -/
def fbits (bits : BitVec 32) : Operand := .const (.f32Bits bits)

/-- `[name]`: the memory at a variable, or at the address a register holds. -/
def at_ (name : String) : Operand := .brackets [.atom (.ident name)]

/-- `[name+off]`: the memory `off` bytes behind that. -/
def atOff (name : String) (off : Nat) : Operand := .brackets [.atom (.sum name (.int off))]

/-- A kernel that the host can launch by its name. -/
def entry (name : String) (params : List VarDecl) (body : List Stmt) : Item :=
  .func { kind := .entry, linkage := .visible, name, params, body := some body }

end PTX.Kernels.Syntax
