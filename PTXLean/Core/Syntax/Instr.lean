module

public import PTXLean.Core.Syntax.Const

/-!
# Instructions and operands as written: definitions

An instruction statement is kept uniform: an opcode, the dotted modifiers after it, and a
list of operands. The core does not know the instructions; it only fixes this shape. What an
opcode with given modifiers and operands means is decided by the instruction set: its
decoder (`Decoder`, in `PTXLean.Core.Linked`) and its semantics, supplied by
`PTXLean.Instructions`.

Names are not resolved here. An identifier in operand position may be a register, a special
register, a variable (standing for its address), a label or a function; `Linked` sorts that
out.

The operand grammar is deliberately shallow. It has atoms (a name, a constant, a name plus
an offset, the bit bucket `_`) and five ways to group them, which cover every operand form
found in the spec:

| Written | Used for |
|---|---|
| `{a, b, c, d}` | vector tuples, matrix fragments |
| `[a]`, `[a+4]`, `[t, s, {x, y}]` | addresses; texture and tensor operands |
| `(a, b)` | argument and return lists of `call` |
| `v[i]` | array elements |
| `a\|b` | a pair of destinations, as in `setp ... p\|q` |

A predicate operand can be written with `!` before it, for its complement: the last
operand of `set` and `setp` in the spec (`{!}c`, 9.7.7.2), and `ptxas` takes it wherever a
predicate is a source (`mov.pred p, !q`).
-/

@[expose] public section

namespace PTX

/-- An operand that contains no other operand. -/
inductive Atom where
  /-- A name, optionally with a vector component: `.x`/`.r` is 0, up to `.w`/`.a` is 3. -/
  | ident (name : String) (comp : Option (Fin 4) := none)
  /-- A constant expression. -/
  | imm (e : ConstExpr)
  /-- `name + offset`; a subtraction is a negative offset expression. -/
  | sum (name : String) (offset : ConstExpr)
  /-- The bit bucket `_`: a destination whose value is discarded. -/
  | bucket
  /-- `!name`: the complement of a predicate register, as a source. -/
  | not (name : String)
deriving DecidableEq, Repr

/-- An item inside square brackets: an atom or a brace list. -/
inductive BracketItem (α : Type) where
  | atom (a : α)
  | braces (items : List α)
deriving DecidableEq, Repr

/-- An operand over atoms of type `α`: an atom, or one of five groupings of atoms. The
written form uses `Atom`; the linked form uses resolved atoms with the same groupings. -/
inductive OperandOf (α : Type) where
  | atom (a : α)
  /-- `{a, b, ...}` -/
  | braces (items : List α)
  /-- `[...]` -/
  | brackets (items : List (BracketItem α))
  /-- `(a, b, ...)` -/
  | parens (items : List α)
  /-- `base[index]` -/
  | index (base idx : α)
  /-- `a|b` -/
  | alt (a b : α)
deriving DecidableEq, Repr

/-- The atoms of an operand, in the order written. -/
def OperandOf.atoms {α : Type} : OperandOf α → List α
  | .atom a => [a]
  | .braces items => items
  | .brackets items => items.flatMap fun
    | .atom a => [a]
    | .braces as => as
  | .parens items => items
  | .index base idx => [base, idx]
  | .alt a b => [a, b]

/-- An operand as written. -/
abbrev Operand := OperandOf Atom

namespace Operand

/-- A register, variable, label or function name. -/
def name (n : String) : Operand := .atom (.ident n)

/-- A constant operand. -/
def const (e : ConstExpr) : Operand := .atom (.imm e)

/-- An address operand in one of the forms of 6.4.1, as base name and offset: `[name]`,
`[name+off]` and `[off]`. -/
def asAddress? : Operand → Option (Option String × ConstExpr)
  | .brackets [.atom (.ident n none)] => some (some n, .int 0)
  | .brackets [.atom (.sum n off)]    => some (some n, off)
  | .brackets [.atom (.imm e)]        => some (none, e)
  | _ => none

end Operand

/-- The guard of an instruction: `@p` runs it when `p` is true, `@!p` when `p` is false. -/
structure Guard where
  pred    : String
  negated : Bool := false
deriving DecidableEq, Repr

/-- An instruction statement as written, e.g. `@%p1 ld.global.v2.b32 {%r1, %r2}, [%rd4+8];`
has guard `%p1`, opcode `ld`, modifiers `global`, `v2`, `b32`, and two operands. A modifier
is the text between two dots, so `shared::cta` is one modifier. -/
structure Instr where
  guard    : Option Guard := none
  opcode   : String
  mods     : List String := []
  operands : List Operand := []
deriving DecidableEq, Repr

end PTX
