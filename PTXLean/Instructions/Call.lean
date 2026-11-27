module

public import PTXLean.Instructions.Common

/-!
# `call` (9.7.14.5)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| a direct call, `call (ret), func, (args)` and its shorter forms, with or without a guard; `call.uni` without a guard | indirect calls (through a register, with a list of targets or a prototype); `call.uni` under a guard |

The program only hands the call site to the kernel: which function, what is passed for
each parameter, where each return value goes. The kernel makes the call
(`PTXLean/Core/Step/Call.lean`): it reads the arguments, begins the frame of the callee
and passes them, and at the `ret` of the callee brings the results back. So the calling
convention is in one place, and this file cannot get it wrong.

An argument is a register, a constant or a `.param` variable of the function; a return
value goes to a register or a `.param` variable (7.1). Whether they match the function
that is called is not for the decoder to say, which sees one instruction and not the
function: it is a rule on the module (`Instructions/Calls.lean`, with `Call.fits` of the
core), and the kernel refuses a call that does not match.

**`.uni`**, as for `bra`: without a guard there is nothing to promise, because the target
of a direct call is the same for every thread. Under a guard the form is not defined
(`Instructions/Bra.lean`).

Stricter than `ptxas`, which accepts `.uni` twice and the bit bucket for a return value;
the spec has neither.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Call.lean`); calls with registers, constants and
`.param` variables against an RTX 5090 on random programs (`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Call

/-- `call (rets), func, (args)`, or `call.uni` if `uni`. -/
structure Form where
  uni  : Bool
  site : PTX.Call
deriving DecidableEq, Repr

/-- A `.param` variable of the function, named without an offset. -/
def paramVar? : LAtom → Option VarRef
  | .var v off =>
    if v.scope == .function && v.space == .param && off == .s64 0 then some v else none
  | _ => none

/-- An argument: a register, a constant, or a `.param` variable. -/
def arg? (a : LAtom) : Option Arg :=
  match a with
  | .reg r none => some (.reg r)
  | .imm c      => some (.const c)
  | a           => (paramVar? a).map .var

/-- A destination for a return value: a register or a `.param` variable. -/
def ret? (a : LAtom) : Option RetDest :=
  match a with
  | .reg r none => some (.reg r)
  | a           => (paramVar? a).map .var

/-- The parts of the operands: return values, what is called, arguments, and for an
indirect call the list of targets or the prototype. -/
def parts : List LOperand → Option (List LAtom × LAtom × List LAtom × Option LAtom)
  | [.atom f]                                   => some ([], f, [], none)
  | [.atom f, .parens args]                     => some ([], f, args, none)
  | [.parens rets, .atom f, .parens args]       => some (rets, f, args, none)
  | [.atom f, .atom l]                          => some ([], f, [], some l)
  | [.atom f, .parens args, .atom l]            => some ([], f, args, some l)
  | [.parens rets, .atom f, .parens args, .atom l] => some (rets, f, args, some l)
  | _                                           => none

/-- What says which functions an indirect call can reach: the label of a `.calltargets`
or `.callprototype` directive, or a table of functions in memory. -/
def isTargets : LAtom → Bool
  | .callTargets _ => true
  | .prototype _   => true
  | .var _ _       => true
  | _              => false

def decode (i : LInstr) : Except DecodeError Form :=
  if !(i.mods == [] || i.mods == ["uni"]) then invalid "call: the only modifier is .uni"
  else
    match parts i.operands with
    | none => invalid "call: a function is expected, with its arguments and return values \
                in parentheses"
    | some (rets, f, args, list) =>
      match rets.mapM ret?, args.mapM arg? with
      | some rs, some as =>
        match f, list with
        | .func fn, none =>
          if i.mods == ["uni"] && i.guarded then unsupported "call.uni under a guard"
          else .ok ⟨i.mods == ["uni"], { func := fn, args := as, rets := rs }⟩
        | .reg _ none, some l =>
          if isTargets l then unsupported "call: indirect calls"
          else invalid "call: a list of targets or a prototype is expected"
        | _, _ => invalid "call: a function is expected"
      | _, _ => invalid "call: an argument is a register, a constant or a .param variable, \
                  and a return value goes to a register or a .param variable"

/-- The form needs nothing to be available. -/
def features (_ : Form) : List Feature := []

def exec (f : Form) : Prog Eff Control := pure (.call f.site)

end Call

end Instructions

end PTX
