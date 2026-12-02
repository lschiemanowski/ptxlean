module

public import PTXLean.Core

/-!
# What the instruction files share

Each instruction, or family of instructions, has a file of its own in
`PTXLean/Instructions/`, with the same parts:

* `Form`: the decoded instruction;
* `decode`: from a resolved instruction to a form, with the operands checked against the
  type; it answers accepted, invalid, or valid PTX that is not defined here
  (`unsupported`). The two refusals are claims and are kept apart: `invalid` says the
  instruction is not PTX, `unsupported` says it is. So a decoder first recognizes which
  form of the instruction it has before it says that the form is not defined;
* `features`: what a form needs to be available, at least the type of the instruction,
  so that the instruction is checked against the target and not only its registers;
* `exec`: what a form does, as a program over the effects of the core;
* `Form.typed` and `typed_of_decode`: what the decoder accepts, its program can execute.
  A decoder is a parser followed by `checked Form.typed`, which makes this theorem one
  line whatever the parser does.

The header of each file says which part of the instruction it defines, where that follows
`ptxas` instead of the text of the spec, and how it was checked. `Instructions/Set.lean`
puts the files together into one instruction set.

Here are the small things several of them use.
-/

@[expose] public section

namespace PTX

namespace Instructions

/-- The operand, if it is a single atom. -/
def atom? : LOperand → Option LAtom
  | .atom a => some a
  | _       => none

/-- A register, or a component of one. -/
def isRegister : LAtom → Bool
  | .reg _ _ => true
  | _        => false

/-- A whole vector register. -/
def isVector : LAtom → Bool
  | .reg r none  => r.type.len != 1
  | .sreg r none => r.type.len != 1
  | _            => false

/-- A register, a component of one, or a constant. -/
def isValue : LAtom → Bool
  | .reg _ _ => true
  | .imm _   => true
  | _        => false

/-- A constant. -/
def isConstant : LAtom → Bool
  | .imm _ => true
  | _      => false

/-- The opcodes of PTX: the reserved instruction keywords of the spec (Table 2). An
instruction is named by the first of them it is written with, as in `cp.async.bulk`. -/
def opcodes : List String :=
  ["abs", "activemask", "add", "addc", "alloca", "and", "applypriority", "atom", "bar",
   "barrier", "bfe", "bfi", "bfind", "bmsk", "bra", "brev", "brkpt", "brx", "call", "clmad",
   "clusterlaunchcontrol", "clz", "cnot", "copysign", "cos", "cp", "createpolicy", "cvt",
   "cvta", "discard", "div", "dp2a", "dp4a", "elect", "ex2", "exit", "fence", "fma", "fns",
   "getctarank", "griddepcontrol", "isspacep", "istypep", "ld", "ldmatrix", "ldu", "lg2",
   "lop3", "mad", "mad24", "madc", "mapa", "match", "max", "mbarrier", "membar", "min",
   "mma", "mov", "movmatrix", "mul", "mul24", "multimem", "nanosleep", "neg", "not", "or",
   "pmevent", "popc", "prefetch", "prefetchu", "prmt", "rcp", "red", "redux", "rem", "ret",
   "rsqrt", "sad", "selp", "set", "setmaxnreg", "setp", "shf", "shfl", "shl", "shr", "sin",
   "slct", "spcompress", "spdecompress", "sqrt", "st", "stackrestore", "stacksave",
   "stmatrix", "sub", "subc", "suld", "suq", "sured", "sust", "szext", "tanh", "tcgen05",
   "tensormap", "testp", "tex", "tld4", "trap", "txq", "vabsdiff", "vabsdiff2", "vabsdiff4",
   "vadd", "vadd2", "vadd4", "vavrg2", "vavrg4", "vmad", "vmax", "vmax2", "vmax4", "vmin",
   "vmin2", "vmin4", "vote", "vset", "vset2", "vset4", "vshl", "vshr", "vsub", "vsub2",
   "vsub4", "wgmma", "wmma", "xor"]

/-- Not a valid instruction. -/
def invalid {α : Type} (why : String) : Except DecodeError α := .error (.invalid why)

/-- No destination is there twice. "When specified as destination operand, all elements in
vector expression must be unique, otherwise behavior is undefined" (6.4.3). -/
def unique : List LAtom → Bool
  | []      => true
  | a :: as => !as.contains a && unique as

/-- Valid PTX that is not defined here. -/
def unsupported {α : Type} (why : String) : Except DecodeError α := .error (.unsupported why)

/-- Accept a form only if it is well typed. Every decoder ends with this, so that what it
accepts is well typed whatever came before (`typed_of_checked`). -/
def checked {Form : Type} (typed : Form → Bool) (f : Form) : Except DecodeError Form :=
  if typed f then .ok f else invalid "an operand does not fit the type"

theorem typed_of_checked {Form : Type} {typed : Form → Bool} {f g : Form}
    (h : checked typed g = .ok f) : typed f = true := by
  unfold checked at h
  split at h
  · next ht => cases h; exact ht
  · cases h

/-- The same through a parser: if parsing and then checking accepts a form, it is well
typed. -/
theorem typed_of_bind_checked {Form : Type} {typed : Form → Bool} {p : Except DecodeError Form}
    {f : Form} (h : p.bind (checked typed) = .ok f) : typed f = true := by
  cases p with
  | error e => cases h
  | ok g => exact typed_of_checked h

end Instructions

end PTX
