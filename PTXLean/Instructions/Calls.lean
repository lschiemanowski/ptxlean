module

public import PTXLean.Instructions.Set

/-!
# The rules around calls (7.1)

What a module must satisfy where its instructions call functions and use parameter
memory. A decoder sees one instruction, and these rules are about an instruction and the
function it calls, or about the instructions next to it. So they are a check on the
linked module, made after the core's (`Instructions.check`).

**A call matches the function it calls** (`Call.fits`, in the core): an argument for
every parameter and a destination for every return value, of matching type, and for an
array of matching size and alignment; the function is a device function, not a kernel.
The kernel refuses a call that does not match, so this rule only moves the refusal from
the execution to the module.

**The `.param` variables of a function** are of three kinds, and each is used in one
way:

| A `.param` variable that is | can be |
|---|---|
| a parameter of the function (of a kernel too) | read with `ld.param` |
| a return value of the function | written with `st.param` |
| declared in the body, to pass an argument or receive a result | written directly before the call it is an argument of, and read directly after the call it receives a result of |

For the third kind the spec says: "All `st.param` instructions used for passing arguments
to function call must immediately precede the corresponding `call` instruction and
`ld.param` instruction used for collecting return value must immediately follow the
`call` instruction without any control flow alteration. `st.param` and `ld.param`
instructions used for argument passing cannot be predicated." Here that is:

* a store to such a variable has no guard, and after it come only other such stores and
  then a call that has the variable among its arguments;
* a load from such a variable has no guard, and before it come only other such loads and
  before them a call that has the variable among its return values;
* no branch of the function goes to a position between the first of these stores and the
  call, or between the call and the last of these loads;
* no other instruction names such a variable.

Where this follows the spec against `ptxas` (`docs/deviations.md`, section 3): `ptxas`
enforces only that these stores and loads have no guard. It accepts a store that is not
followed by a call, instructions and labels in between, and a store to a variable that
receives a result. It crashes on a load from a variable that passes an argument, and on
a load before the call.

An access that runs over the end of such a variable is not a matter of these rules: when
it is executed it is a fault, which is undefined behaviour (`ptxas` accepts it).

Where this follows `ptxas`, the spec being silent: a parameter of a function is not
written, and a return value is not read ("Illegal to write to function input parameter",
"Illegal to read function return parameter").

Checked against `ptxas` (`scripts/probes/instructions.sh`, the probes on `call`, with an
example for each in `Tests/Instructions/Call.lean`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Calls

/-- Why a module breaks the rules around calls: the function and the position of the
instruction. -/
inductive Error where
  /-- A call that does not match the function it calls. -/
  | mismatch (fn : String) (pc : Nat)
  /-- A use of a `.param` variable where 7.1 does not allow it. -/
  | misplaced (fn : String) (pc : Nat)
deriving DecidableEq, Repr

/-- The `.param` variable of the function that an address names, with the offset. -/
def named? : Addr → Option (VarRef × BitVec 64)
  | .var v off => if v.scope == .function && v.space == .param then some (v, off) else none
  | _          => none

/-- The variable is among these formal parameters. -/
def isFormal (ps : List ParamRef) (v : VarRef) : Bool :=
  ps.any fun
    | .var w => w.idx == v.idx
    | .reg _ => false

/-- The positions a branch of the body can go to. -/
def targets (body : List (LStmt Form)) : List Nat :=
  body.flatMap fun st => (st.instr.operands.flatMap (·.atoms)).flatMap fun
    | .label pc          => [pc]
    | .branchTargets pcs => pcs
    | _                  => []

/-- The variable a store passes as an argument: a store without a guard to a variable
declared for calls. -/
def passes (fn : LFunction Form) (st : LStmt Form) : Option VarRef :=
  match st.form with
  | .st f =>
    (named? f.addr).bind fun (v, _) =>
      if fn.isCallVar v && st.guard.isNone then some v else none
  | _ => none

/-- The variable a load collects a result from: a load without a guard from a variable
declared for calls. -/
def collects (fn : LFunction Form) (st : LStmt Form) : Option VarRef :=
  match st.form with
  | .ld f =>
    (named? f.addr).bind fun (v, _) =>
      if fn.isCallVar v && st.guard.isNone then some v else none
  | _ => none

/-- The call that follows from position `pc` on, after only stores that pass arguments,
with no position a branch goes to on the way. -/
def callAfter (fn : LFunction Form) (body : List (LStmt Form)) (tg : List Nat) :
    Nat → Nat → Option PTX.Call
  | 0, _ => none
  | k + 1, pc =>
    if tg.contains pc then none
    else
      match body[pc]? with
      | none    => none
      | some st =>
        match st.form with
        | .call f => some f.site
        | _       => if (passes fn st).isSome then callAfter fn body tg k (pc + 1) else none

/-- The call before the load at position `pc`, with only loads that collect results in
between, and no position a branch goes to after the call. -/
def callBefore (fn : LFunction Form) (body : List (LStmt Form)) (tg : List Nat) :
    Nat → Nat → Option PTX.Call
  | 0, _ => none
  | _, 0 => none
  | k + 1, pc + 1 =>
    if tg.contains (pc + 1) then none
    else
      match body[pc]? with
      | none    => none
      | some st =>
        match st.form with
        | .call f => some f.site
        | _       => if (collects fn st).isSome then callBefore fn body tg k pc else none

/-- An operand names a variable declared for calls. -/
def namesCallVar (fn : LFunction Form) (st : LStmt Form) : Bool :=
  (st.instr.operands.flatMap (·.atoms)).any fun
    | .var v _ => fn.isCallVar v
    | _        => false

/-- What is wrong with the instruction at position `pc` of function `idx`, if
anything. -/
def errorAt (m : LModule Form) (idx : Nat) (fn : LFunction Form) (body : List (LStmt Form))
    (tg : List Nat) (pc : Nat) (st : LStmt Form) : Option Error :=
  let misplaced (ok : Bool) : Option Error := if ok then none else some (.misplaced fn.name pc)
  match st.form with
  | .call f => if f.site.fits m idx then none else some (.mismatch fn.name pc)
  | .st f =>
    match named? f.addr with
    | none        => none
    | some (v, _) =>
      if isFormal fn.params v then misplaced false
      else if isFormal fn.ret v then none
      else misplaced ((passes fn st).isSome &&
        (callAfter fn body tg body.length (pc + 1)).any (·.args.contains (.var v)))
  | .ld f =>
    match named? f.addr with
    | none        => none
    | some (v, _) =>
      if isFormal fn.ret v then misplaced false
      else if isFormal fn.params v then none
      else misplaced ((collects fn st).isSome &&
        (callBefore fn body tg body.length pc).any (·.rets.contains (.var v)))
  | _ => misplaced (!namesCallVar fn st)

/-- The first instruction of the module that breaks a rule, if there is one. -/
def firstError (m : LModule Form) : Option Error :=
  m.funcs.zipIdx.findSome? fun (fn, idx) =>
    match fn.body with
    | none      => none
    | some body =>
      -- The positions branches go to are found once for the function, not for each
      -- instruction.
      let tg := targets body
      body.zipIdx.findSome? fun (st, pc) => errorAt m idx fn body tg pc st

end Calls

/-- Why a module is not one of this instruction set. -/
inductive Rejected where
  /-- The core rejects it: it does not link, or it is not valid under its version and
  target. -/
  | core (e : CheckError)
  /-- It breaks a rule around calls. -/
  | calls (e : Calls.Error)
deriving DecidableEq, Repr

/-- Check a module for this instruction set: the core's check, with the decoder and the
feature table, and then the rules around calls. -/
def check (table : FeatureTable) (m : Module) : Except Rejected (LModule Form) :=
  match PTX.check table decoder m with
  | .error e => .error (.core e)
  | .ok lm   =>
    match Calls.firstError lm with
    | some e => .error (.calls e)
    | none   => .ok lm

end Instructions

end PTX
