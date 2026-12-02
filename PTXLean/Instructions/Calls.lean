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
For the kernel a call that does not match is undefined behaviour, so this rule excludes
it for a direct call.

**An indirect call matches what it can reach** (`callOk`): every function of its
`.calltargets` list or of its call table, of which there is at least one, and with a
prototype the prototype itself (`fitsProto`). "The call operands are type-checked against
the type signature of the functions indicated by `flist`", respectively "against the
prototype" (9.7.14.5). A call table is an array of one dimension in constant or global
memory whose initializer has only function names (`LVar.callTable?`). Through a prototype
the function is only known when the call is made, and one that does not match the
prototype is undefined behaviour.

**The functions of a list have one signature** (`oneSignature`). For a `.calltargets`
directive the spec says so: "all functions must have the same type signature" (11.4.2).
This is a rule on the directive, checked for every one of a function whether a call uses
it or not. For a call table it follows from the sentence above, which speaks of the one
type signature of the functions of `flist`; a table is a variable like any other until a
call names it, so there the rule is checked at the call. That every function matches the
call does not give this: the constant `1` is an argument for a `.u32` and for a `.u64`
parameter. `ptxas` checks only the operands against each function, and accepts such a
list and such a table (`docs/deviations.md`, section 3).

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
  /-- A `.calltargets` directive of the function that names functions with different
  signatures; `idx` counts the directives of the function. -/
  | targets (fn : String) (idx : Nat)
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

/-- The address of a store, scalar or vector. -/
def storeAddr? : Form → Option Addr
  | .st f    => some f.addr
  | .stVec f => some f.addr
  | _        => none

/-- The variable a store passes as an argument: a store without a guard to a variable
declared for calls. A vector store passes like a scalar one. -/
def passes (fn : LFunction Form) (st : LStmt Form) : Option VarRef :=
  (storeAddr? st.form).bind fun addr =>
    (named? addr).bind fun (v, _) =>
      if fn.isCallVar v && st.guard.isNone then some v else none

/-- The address of a load, scalar or vector. -/
def loadAddr? : Form → Option Addr
  | .ld f    => some f.addr
  | .ldVec f => some f.addr
  | _        => none

/-- The variable a load collects a result from: a load without a guard from a variable
declared for calls. A vector load collects like a scalar one. -/
def collects (fn : LFunction Form) (st : LStmt Form) : Option VarRef :=
  (loadAddr? st.form).bind fun addr =>
    (named? addr).bind fun (v, _) =>
      if fn.isCallVar v && st.guard.isNone then some v else none

/-- The call that follows from position `pc` on, after only stores that pass arguments,
with no position a branch goes to on the way. -/
def callAfter (fn : LFunction Form) (body : List (LStmt Form)) (tg : List Nat) :
    Nat → Nat → Option Call.Form
  | 0, _ => none
  | k + 1, pc =>
    if tg.contains pc then none
    else
      match body[pc]? with
      | none    => none
      | some st =>
        match st.form with
        | .call f => some f
        | _       => if (passes fn st).isSome then callAfter fn body tg k (pc + 1) else none

/-- The call before the load at position `pc`, with only loads that collect results in
between, and no position a branch goes to after the call. -/
def callBefore (fn : LFunction Form) (body : List (LStmt Form)) (tg : List Nat) :
    Nat → Nat → Option Call.Form
  | 0, _ => none
  | _, 0 => none
  | k + 1, pc + 1 =>
    if tg.contains (pc + 1) then none
    else
      match body[pc]? with
      | none    => none
      | some st =>
        match st.form with
        | .call f => some f
        | _       => if (collects fn st).isSome then callBefore fn body tg k pc else none

/-- An operand names a variable declared for calls. -/
def namesCallVar (fn : LFunction Form) (st : LStmt Form) : Bool :=
  (st.instr.operands.flatMap (·.atoms)).any fun
    | .var v _ => fn.isCallVar v
    | _        => false

/-- The operands of a call match a prototype: an argument for every parameter and a
destination for every return value, each of which can be passed and fits. -/
def fitsProto (caller : LFunction Form) (p : Prototype) (f : Call.Form) : Bool :=
  f.args.length == p.params.length && f.rets.length == p.ret.length &&
  ((p.params.zip f.args).all fun (d, a) =>
    (Prototype.shape? d).any fun sh => sh.passable && a.fits caller sh) &&
  ((p.ret.zip f.rets).all fun (d, r) =>
    (Prototype.shape? d).any fun sh => sh.passable && r.fits caller sh)

/-- The functions of the call table a variable is, as function `fn` sees it. A call table
is in constant or global memory (9.7.14.5). -/
def tableOf (m : LModule Form) (fn : LFunction Form) (v : VarRef) : Option (List Nat) :=
  if v.space == .const || v.space == .global then
    (match v.scope with
      | .module   => m.vars[v.idx]?
      | .function => fn.vars[v.idx]?).bind (·.callTable?)
  else none

/-- The functions of a list have one type signature (`LFunction.sameSignature`). -/
def oneSignature (m : LModule Form) : List Nat → Bool
  | []      => true
  | g :: gs =>
    (m.funcs[g]?).any fun f => gs.all fun h => (m.funcs[h]?).any f.sameSignature

/-- The call matches what it can reach, when function `idx` of the module makes it: the
function of a direct call; every function of a list or of a call table, of which there is
at least one and which have one signature; the prototype. -/
def callOk (m : LModule Form) (idx : Nat) (fn : LFunction Form) (f : Call.Form) : Bool :=
  match f.callee with
  | .direct g              => (f.site g).fits m idx
  | .indirect _ (.list gs) =>
    !gs.isEmpty && oneSignature m gs && gs.all fun g => (f.site g).fits m idx
  | .indirect _ (.table v) =>
    match tableOf m fn v with
    | some gs => oneSignature m gs && gs.all fun g => (f.site g).fits m idx
    | none    => false
  | .indirect _ (.proto p) => (fn.prototypes[p]?).any fun pr => fitsProto fn pr f

/-- What is wrong with the instruction at position `pc` of function `idx`, if
anything. -/
def errorAt (m : LModule Form) (idx : Nat) (fn : LFunction Form) (body : List (LStmt Form))
    (tg : List Nat) (pc : Nat) (st : LStmt Form) : Option Error :=
  let misplaced (ok : Bool) : Option Error := if ok then none else some (.misplaced fn.name pc)
  let load (addr : Addr) : Option Error :=
    match named? addr with
    | none        => none
    | some (v, _) =>
      if isFormal fn.ret v then misplaced false
      else if isFormal fn.params v then none
      else misplaced ((collects fn st).isSome &&
        (callBefore fn body tg body.length pc).any (·.rets.contains (.var v)))
  let store (addr : Addr) : Option Error :=
    match named? addr with
    | none        => none
    | some (v, _) =>
      if isFormal fn.params v then misplaced false
      else if isFormal fn.ret v then none
      else misplaced ((passes fn st).isSome &&
        (callAfter fn body tg body.length (pc + 1)).any (·.args.contains (.var v)))
  match st.form with
  | .call f => if callOk m idx fn f then none else some (.mismatch fn.name pc)
  | .st f    => store f.addr
  | .stVec f => store f.addr
  | .ld f    => load f.addr
  | .ldVec f => load f.addr
  | _ => misplaced (!namesCallVar fn st)

/-- The first `.calltargets` directive of a function that names functions with different
signatures. -/
def targetsError (m : LModule Form) (fn : LFunction Form) : Option Error :=
  (fn.callTargets.findIdx? fun gs => !oneSignature m gs).map (.targets fn.name)

/-- The first thing in the module that breaks a rule, if there is one: in each function
its `.calltargets` directives first, then its instructions. -/
def firstError (m : LModule Form) : Option Error :=
  m.funcs.zipIdx.findSome? fun (fn, idx) =>
    (targetsError m fn).or <|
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

/-- A module that passes the check is the module linked with the decoder. -/
theorem link_of_check {table : FeatureTable} {m : Module} {lm : LModule Form}
    (h : check table m = .ok lm) : link decoder m = .ok lm := by
  unfold check at h
  split at h
  · cases h
  · rename_i lm' hc
    split at h
    · cases h
    · cases h; exact PTX.link_of_check hc

end Instructions

end PTX
