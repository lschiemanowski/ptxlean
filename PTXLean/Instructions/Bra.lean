module

public import PTXLean.Instructions.Common

/-!
# `bra` (9.7.14.3)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `bra` with or without a guard; `bra.uni` without a guard | `bra.uni` under a guard |

The program only names the target: control goes to the label. That the position exists
in the function is checked by the kernel when it applies the jump
(`PTXLean/Core/Step/Basic.lean`). A conditional branch is a branch under a guard, and the
kernel handles guards: if the guard is false the thread goes to the next instruction.

**`.uni`** is a promise of the program: "all active threads in a warp that are currently
executing this instruction have identical values for the guard predicate and branch
target". Without a guard there is nothing to promise: there is no predicate, and the
target is a label, the same for every thread. So `bra.uni L` means what `bra L` means.
Under a guard the promise is about the predicates of the other threads of the warp, which
a program of one thread cannot see; what an execution is that breaks the promise is not
settled (`docs/design.md`, 8.5), so that form is not defined.

Stricter than `ptxas`, which accepts `.uni` twice (`bra.uni.uni`).

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Bra.lean`); the program against an RTX 5090 on
random programs with forward branches and counted loops (`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Bra

/-- `bra tgt`, or `bra.uni tgt` if `uni`: go to position `pc` of the function. -/
structure Form where
  uni : Bool
  pc  : Nat
deriving DecidableEq, Repr

def decode (i : LInstr) : Except DecodeError Form :=
  match i.operands with
  | [.atom (.label pc)] =>
    match i.mods with
    | []      => .ok ⟨false, pc⟩
    | ["uni"] =>
      if i.guarded then unsupported "bra.uni under a guard" else .ok ⟨true, pc⟩
    | _       => invalid "bra: the only modifier is .uni"
  | _ => invalid "bra: one label is expected"

/-- The form needs nothing to be available. -/
def features (_ : Form) : List Feature := []

def exec (f : Form) : Prog Eff Control := pure (.jump f.pc)

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `bra` does**: nothing to the state, and control goes to the position. -/
theorem behaves_exec (f : Form) (s : Exec) :
    Interp.Behaves d id (exec f) s (.ok (.jump f.pc, s)) :=
  Interp.behaves_pure _ _

end Laws

end Bra

end Instructions

end PTX
