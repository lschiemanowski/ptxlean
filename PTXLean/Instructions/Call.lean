module

public import PTXLean.Instructions.Common
public import PTXLean.Instructions.Address

/-!
# `call` (9.7.14.5)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| a direct call, `call (ret), func, (args)` and its shorter forms, with or without a guard; a direct `call.uni` without a guard; an indirect call through a 64-bit register, with a `.calltargets` label, a call table or a `.callprototype` label | `call.uni` under a guard; an indirect `call.uni`; an indirect call through a register that is not 64 bits wide |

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

**An indirect call** names a register that holds the address of a function, and says
what can be called: the functions of a `.calltargets` directive, those of a call table (an
array initialized with function names), or any function with the signature of a
`.callprototype` directive. The program finds the function: it reads the register and
looks the address up among the addresses of the functions (`Ctx.funcs`). Then it hands
the kernel a call of that function, as for a direct call. Undefined behaviour:

* an address that is not that of a function;
* a function that is not among those listed, with a list or a table. The spec requires
  that the register "holds the address of a function listed in the call table or
  `.calltargets` list" and says no more;
* through a prototype, a function that does not match it: "if a function that doesn't
  match the prototype is called, the behavior is undefined". The call site names the
  prototype, and the kernel compares the signature of the function with it when it makes
  the call (`Call.fits`). It is the signatures that are compared and not only the
  operands: the constant `1` fits a `.u32` and a `.u64` parameter alike.

The address register is of integer or bit type, as `ptxas` has it; one of 32 bits, which
`ptxas` takes under 64-bit addressing, is not defined, as for `ld` and `st`.

Checked on an RTX 5090 (`scripts/probes/indirect-call.ptx`): the three kinds call the
function whose address the register holds, and the address `mov` gives for a function is
the one a call table holds for it.

**`.uni`** promises that "all active threads in a warp that are currently executing this
instruction have identical values for the guard predicate and call target". As for `bra`:
for a direct call without a guard there is nothing to promise, because the target is the
same for every thread. Under a guard the form is not defined (`Instructions/Bra.lean`).
An indirect `call.uni` is not defined either, with or without a guard: the target is what
each thread has in its register, and the model has no way yet to say what happens when
the promise is broken.

**Availability.** "Indirect call introduced in PTX ISA version 2.1" and "requires `sm_20`
or higher"; a direct call is available everywhere. So an indirect call names the feature
`indirect call` for the feature table.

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

/-- What an indirect call says about the functions it can reach. -/
inductive Among where
  /-- The functions of a `.calltargets` directive. -/
  | list (fs : List Nat)
  /-- The functions of a call table: an array initialized with function names. -/
  | table (v : VarRef)
  /-- Any function with the signature of this `.callprototype` directive of the caller. -/
  | proto (p : Nat)
deriving DecidableEq, Repr

/-- What is called: a function, or the function whose address a register holds. -/
inductive Callee where
  | direct (f : Nat)
  | indirect (r : RegRef) (among : Among)
deriving DecidableEq, Repr

/-- `call (rets), callee, (args)`, with the list or prototype of an indirect call in the
callee; `call.uni` if `uni`. -/
structure Form where
  uni    : Bool
  callee : Callee
  args   : List Arg := []
  rets   : List RetDest := []
deriving DecidableEq, Repr

/-- The call site of the form when it calls function `fn`. A call through a prototype
names the prototype, for the kernel to compare the function with. -/
def Form.site (f : Form) (fn : Nat) : PTX.Call :=
  { func := fn, args := f.args, rets := f.rets,
    proto := match f.callee with
      | .indirect _ (.proto p) => some p
      | _                      => none }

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
or `.callprototype` directive, or a table of functions in memory, named without an
offset. -/
def among? : LAtom → Option Among
  | .callTargets fs => some (.list fs)
  | .prototype p    => some (.proto p)
  | .var v off      => if off == .s64 0 then some (.table v) else none
  | _               => none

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
          else .ok ⟨i.mods == ["uni"], .direct fn, as, rs⟩
        | .reg r none, some l =>
          match among? l with
          | none    => invalid "call: a list of targets or a prototype is expected"
          | some am =>
            if !Addr.isPointer r then
              invalid "call: an address register of integer or bit type is expected"
            else if r.type.base.width != 64 then
              unsupported "call: an address register that is not 64 bits wide"
            else if i.mods == ["uni"] then unsupported "call.uni through a register"
            else .ok ⟨false, .indirect r am, as, rs⟩
        | _, _ => invalid "call: a function is expected"
      | _, _ => invalid "call: an argument is a register, a constant or a .param variable, \
                  and a return value goes to a register or a .param variable"

/-- The feature of calling through a register (PTX 2.1, `sm_20`). -/
def indirectFeature : Feature := ⟨"indirect call"⟩

/-- What the form needs to be available: nothing for a direct call. -/
def features (f : Form) : List Feature :=
  match f.callee with
  | .direct _     => []
  | .indirect _ _ => [indirectFeature]

/-- A function is one the indirect call can reach. Through a prototype every function is;
whether it matches the prototype is for the kernel to say. -/
def Among.allows (ctx : Ctx) : Among → Nat → Bool
  | .list fs, fn => fs.contains fn
  | .table v, fn => (ctx.tables.lookup v).any (·.contains fn)
  | .proto _, _  => true

/-- The function that is called: the one named, or the one whose address the register
holds. -/
def target (f : Form) : Prog Eff Nat :=
  match f.callee with
  | .direct fn => pure fn
  | .indirect r among => do
    let a ← Sem.read r.type.base (.reg r)
    let ctx ← Sem.ctx
    match ctx.funcs.findIdx? (· == a.toNat) with
    | none    => Sem.undefined (.violated "an indirect call of an address that is not a function")
    | some fn =>
      if among.allows ctx fn then pure fn
      else Sem.undefined (.violated "an indirect call of a function that is not among its targets")

def exec (f : Form) : Prog Eff Control := do
  let fn ← target f
  pure (.call (f.site fn))

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What a direct `call` does**: it asks the kernel for a call of the function it
names, and changes nothing. -/
theorem behaves_exec (f : Form) {fn : Nat} (hc : f.callee = .direct fn) (s : Exec) :
    Interp.Behaves d id (exec f) s (.ok (.call (f.site fn), s)) := by
  unfold exec target
  rw [hc]
  exact Interp.behaves_pure _ _

/-- **What an indirect `call` does.** If the register holds the address the launch gives
function `fn`, and the call can reach `fn`, it asks the kernel for a call of `fn`, and
changes nothing. -/
theorem behaves_exec_indirect (f : Form) {r : RegRef} {among : Among}
    (hc : f.callee = .indirect r among) {s : Exec} {a : BitVec r.type.base.width}
    (hr : Interp.Reads d id r.type.base (.reg r) s a) {fn : Nat}
    (hfn : s.machine.launch.layout.funcs.findIdx? (· == a.toNat) = some fn)
    (hal : among.allows (Ctx.mk d.config s.machine.launch.layout.windows
      s.machine.launch.layout.funcs d.tables d.elems) fn = true) :
    Interp.Behaves d id (exec f) s (.ok (.call (f.site fn), s)) := by
  unfold exec target
  rw [hc]
  show Interp.Behaves d id (((Sem.read r.type.base (.reg r)).bind fun a =>
    Sem.ctx.bind fun ctx =>
      match ctx.funcs.findIdx? (· == a.toNat) with
      | none    => Sem.undefined (.violated "an indirect call of an address that is not a function")
      | some fn =>
        if among.allows ctx fn then Prog.pure fn
        else Sem.undefined
          (.violated "an indirect call of a function that is not among its targets")).bind
    fun fn => Prog.pure (Control.call (f.site fn))) s _
  rw [Prog.bind_assoc, hr.behaves_bind, Prog.bind_assoc, Interp.behaves_ctx_bind]
  simp only [hfn, hal, ↓reduceIte]
  exact Interp.behaves_pure _ _

end Laws

end Call

end Instructions

end PTX
