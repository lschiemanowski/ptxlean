module

public import PTXLean.Instructions.Common

/-!
# `stacksave`, `stackrestore`, `alloca` (9.7.19)

**Status: pilots.** "The stack manipulation instructions can be used to dynamically
allocate and deallocate memory on the stack frame of the current function."

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `stacksave.u64 d` | the type `.u32` (with 64-bit addressing an address has 64 bits); 32-bit addressing; a component of a vector register as destination |
| `stackrestore.u64 a` | |
| `alloca.u64 ptr, size{, immAlign}` | |

The stack of a call is the kernel's (`Thread.Stack`, `Interp.stackOf`): where its top is
the oracle says when the call first uses it, and each allocation is where the oracle
says, below the stack pointer.

* **`stacksave`**: "`d = stackptr`".
* **`alloca`** "dynamically allocates memory on the stack frame of the current function
  and updates the stack pointer accordingly. The returned pointer `ptr` points to local
  memory and can be used in the address operand of `ld.local` and `st.local`
  instructions." So `ptr` is an address of the local state space, and the new stack
  pointer. `immAlign` "is an integer constant, must be a power of 2 and must not exceed
  2^23", with "default value being 8 which is the minimum guaranteed alignment". What the
  bytes hold at first the oracle says. "It is automatically deallocated when the function
  exits."
* **`stackrestore`**: "`stackptr = a`", which frees what was allocated since `a` was the
  stack pointer. "If `stackrestore` is used with an arbitrary value of `a`, it may cause
  corruption of stack pointer": undefined behaviour here for a value that is not the top
  of the stack of the call or the beginning of an allocation that lives.
* "`size = 0` may not lead to a valid memory allocation": not defined (the kernel stops
  as `unsupported`). On an RTX 5090 it returns the stack pointer and allocates nothing.
* "If sufficient memory is unavailable for allocation on the stack, then execution of
  `alloca` may result in stack overflow": then no answer of the oracle fits, and the
  model has no run, as for a call that has no room (`docs/design.md`, 9.1, point 6).

On an RTX 5090 (`scripts/probes/stack.py`): the stack grows down; the pointer of an
allocation is the stack pointer afterwards, a multiple of 8 and of `immAlign`; it is an
address for `ld.local` and `st.local` and not a generic one (`ld.u64 [ptr]` is an illegal
access); `stackrestore` gives the bytes back, and so does the return of a call.

Follows `ptxas` where it is narrower than the text: the destination and the source are
registers of 64 bits of an integer or bit type, not the bit bucket and not a constant;
the size is such a register or a constant.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Stack.lean`); the feature on every version and
target (`scripts/probes/gating.py`); kernels on an RTX 5090 (`scripts/probes/stack.py`),
the same in the model.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Stack

/-- A decoded instruction. -/
inductive Form where
  /-- `stacksave.u64 d` -/
  | save (dst : LAtom)
  /-- `stackrestore.u64 a` -/
  | restore (src : LAtom)
  /-- `alloca.u64 ptr, size{, immAlign}`, with the alignment. -/
  | alloca (dst size : LAtom) (align : Nat)
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 7.3", and each "requires `sm_52` or higher". -/
def feature : Feature := ⟨"stacksave, stackrestore, alloca"⟩

/-- The instruction is one of these. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "stacksave" || i.opcode == "stackrestore" || i.opcode == "alloca"

/-- A register of 64 bits of an integer or bit type, as a whole. -/
def isWord (a : LAtom) : Bool := isRegister a && Sem.canRead .u64 a && Sem.canWrite .u64 a

def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  if i.mods != ["u64"] && i.mods != ["u32"] then
    invalid "stacksave, stackrestore, alloca: the type is .u32 or .u64"
  else
    let dest (d : LAtom) (k : Form) : Except DecodeError Form :=
      if !(isRegister d && Sem.canWrite (if i.mods == ["u64"] then DataType.u64 else .u32) d) then
        invalid "the destination is a register of the size of the type"
      else if i.mods == ["u32"] then unsupported "the type .u32"
      else if cfg.addressSize != .a64 then unsupported "32-bit addressing"
      else if !Sem.guardSafe d then
        unsupported "a component of a vector register as destination"
      else .ok k
    match i.opcode, i.operands.mapM atom? with
    | "stacksave", some [d] => dest d (.save d)
    | "stackrestore", some [a] =>
      if !(isRegister a && Sem.canRead (if i.mods == ["u64"] then DataType.u64 else .u32) a) then
        invalid "stackrestore: the source is a register of the size of the type"
      else if i.mods == ["u32"] then unsupported "the type .u32"
      else if cfg.addressSize != .a64 then unsupported "32-bit addressing"
      else .ok (.restore a)
    | "alloca", some (d :: size :: rest) =>
      let t : DataType := if i.mods == ["u64"] then .u64 else .u32
      if !(isValue size && Sem.canRead t size) then
        invalid "alloca: the size is a register of the size of the type or a constant"
      else
        match rest with
        | [] => dest d (.alloca d size 8)
        | [.imm c] =>
          match c.int?.map (·.1.toNat) with
          | some al =>
            if al == 0 || al &&& (al - 1) != 0 then
              invalid "alloca: the alignment is a power of two"
            else if 2 ^ 23 < al then invalid "alloca: the alignment does not exceed 2^23"
            else dest d (.alloca d size al)
          | none => invalid "alloca: the alignment is an integer constant"
        | _ => invalid "alloca: a pointer, a size and an alignment if wanted are expected"
    | _, _ => invalid "stacksave, stackrestore, alloca: the operands do not fit"

/-- The operands of the form can be read and written. -/
def Form.typed : Form → Bool
  | .save d         => Sem.canWrite .u64 d
  | .restore a      => Sem.canRead .u64 a
  | .alloca d n _   => Sem.canWrite .u64 d && Sem.canRead .u64 n

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

def features (_ : Form) : List Feature := [feature]

/-- What the instructions do. -/
def exec : Form → Prog Eff Control
  | .save d =>
    Sem.stackptr.bind fun p =>
      (Sem.write .u64 d (BitVec.ofNat 64 p)).bind fun _ => .pure .next
  | .restore a =>
    (Sem.read .u64 a).bind fun (p : BitVec 64) =>
      (Sem.restore p.toNat).bind fun _ => .pure .next
  | .alloca d size align =>
    (Sem.read .u64 size).bind fun (n : BitVec 64) =>
      (Sem.alloca n.toNat align).bind fun p =>
        (Sem.write .u64 d (BitVec.ofNat 64 p)).bind fun _ => .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end Stack

end Instructions

end PTX
