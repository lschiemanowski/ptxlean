module

public import PTXLean.Instructions.Common

/-!
# `ret` (9.7.14.6)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `ret` | `ret.uni`: what the promise of `.uni` means is not settled (`docs/design.md`, 8.5) |

The program only says that control returns. What a return does is the kernel's: in the
kernel function the thread ends; a return from a call comes with `call`
(`PTXLean/Core/Step/Basic.lean`).

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with examples in
`Tests/Instructions/Ret.lean`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Ret

/-- `ret` -/
inductive Form where
  | ret
deriving DecidableEq, Repr

def decode (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands with
  | [], []      => .ok .ret
  | ["uni"], [] => unsupported "ret.uni"
  | _, _        => invalid "ret: no operands are expected"

/-- The form needs nothing to be available. -/
def features (_ : Form) : List Feature := []

def exec (_ : Form) : Prog Eff Control := pure .ret

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `ret` does**: nothing to the state, and control returns. -/
theorem behaves_exec (f : Form) (s : Exec) : Interp.Behaves d id (exec f) s (.ok (.ret, s)) :=
  Interp.behaves_pure _ _

end Laws

end Ret

end Instructions

end PTX
