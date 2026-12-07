module

public import PTXLean.Core.InstrDef
public import PTXLean.Core.Interp

/-!
# Calls and returns: definitions

The calling convention, which is the kernel's. A `call` instruction only says what it
calls, what it passes and where it wants the results (`Call`, in `Linked/Basic.lean`);
the kernel makes the call. So an instruction definition cannot get the convention wrong.

```
Step.call                                   Step.ret
├─ the call must match the function         ├─ in the kernel function: the thread ends
├─ read the arguments in the caller         ├─ read the return values in the callee
├─ ask the oracle where the frame           ├─ end the call of the callee: its frame and
│  variables of the callee are, and what    │  its frame variables go
│  they hold at first                       ├─ write the values where the call wanted them
├─ begin the frame of the callee            └─ the caller goes on after its `call`
├─ write the arguments into its parameters
└─ the caller remembers where the results go
```

**One transition each.** A call is one step of the thread and a return is one step. In
between, the caller stays at its `call` instruction: "execution of the `ret` instruction
... transfers control to the instruction following the call" (7.1).

**Parameters** are registers or `.param` variables, on both sides, and a value in one can
be passed to the other if the types agree (7.1). A value is passed as its bits: a
register as a whole, a variable as all its bytes, a constant converted to the type of the
formal parameter. A `.param` variable of a call is in the local memory of the thread
(`Thread/Basic.lean`), so passing is a copy between two frames of one thread.

**Matching a call** (`Call.fits`). Whether a call matches the function it calls is a
property of the module, the same for every execution: the number of arguments and of
results, and for each the type, and for an array also the size and the alignment. This is
what `ptxas` checks (`scripts/probes/instructions.sh`, the probes on `call`). The
instruction set checks every call of a module with this predicate, and the kernel refuses
a call that does not match, so that nothing here depends on a module having been checked.
The predicate also says that the registers and variables the call names are declared by
the caller as the call site says: the kernel reads and writes them, and a call site is
data it is handed by an instruction set.

**A return does not wait.** The spec says: "A divergent return suspends threads until all
threads are ready to return to the caller" (9.7.14.6). Here a return is one step of one
thread, taken whenever the thread is chosen to step. That is on purpose:

* On an RTX 5090 a thread that returns does not wait: with two lanes of a warp in one
  function, the first returns and goes on in the caller, and what it then writes is read
  by the second, which is still in the function (`scripts/probes/divergent-ret.ptx`;
  `docs/deviations.md`, D5). The sentence describes the processors before `sm_70`, where
  a warp had one program counter (3.2); the dynamic semantics here are for `sm_70` and
  later.
* A return that waited would be this return, taken later. So every execution in which
  the threads wait as the spec says is among the executions of this model (the thread is
  simply not chosen while it would wait), and so is what the device does. A statement
  about every execution of a program covers both.
* What is not covered is a statement that needs the wait: that a program ends or is free
  of deadlock on a processor that suspends returning threads.

**The frame of the callee** is not computed, as at a launch (`Thread/Basic.lean`): the
spec fixes no stack layout, and a program can observe the addresses of its variables and
what memory holds before it is written (8.2.6: unknown but constant). So the kernel asks
the oracle: for every frame variable of the callee, its offset in local memory and its
first contents. An answer must be one that can be: every region inside the local window,
aligned, apart from everything the thread has allocated (`Frame.fits`, `Thread.push`).
With another answer there is no step (`Stop.noAnswer`), as with any answer the oracle
cannot give. A statement about a program holds for every answer that fits.

Every frame variable of the callee gets a region. (At a launch one that the code does not
use may have none.) If the local window has no room for them there is no answer that
fits, and the model says nothing: that the device has room for the calls of a program is
an assumption (`docs/design.md`, 9.1). `Step.frameAnswers` gives answers that fit if
there is room above what is allocated; it is for running programs.

**An unwritten return register.** The return reads the return parameters of the callee.
A register that was never written has no value, and reading it is undefined behaviour, as
everywhere: "any values returned from a function should be moved into the return
parameter variables prior to executing the `ret` instruction" (9.7.14.6).

**The carry flag** has no value after a call begins and after it returns (9.7.2); that is
in `Thread.push` and `Thread.pop`.

**A call that does not match the function it reaches** is undefined behaviour. For a
direct call the rules on modules exclude it. For an indirect call through a prototype it
can happen in a valid module, since the function is only known when the call is made: "if
a function that doesn't match the prototype is called, the behavior is undefined"
(9.7.14.5). So the call site of such a call names the prototype (`Call.proto`), and the
function must have its signature (`LFunction.hasSignature`): the same shapes, one for one.
That the operands fit the function is not enough, because a constant fits parameters of
several types. Two signatures that differ only in compatible types (`.u32` and `.s32`) do
not match here. The spec does not say what matching is, and the strict reading only makes
more calls undefined.

**Indirect calls** need nothing more here. The call site names a function, and the
program of the instruction finds it: it reads the register that holds the address and
looks it up among the addresses of the functions (`Ctx.funcs`).

Not here yet: a parameter declared without a size (`[]`, 7.2); functions without a body,
which belong to another module.
-/

@[expose] public section

namespace PTX

universe u

/-! ## Matching a call against a function -/

/-- What a parameter is, as far as passing a value needs it. -/
inductive ParamShape where
  /-- A register, or a variable that is not an array: a value of this type, with its
  alignment. A register has the alignment of its type. -/
  | value (t : VarType) (align : Nat)
  /-- An array in parameter memory: its element type, its dimensions if the declaration
  gives them, and its alignment. -/
  | array (t : VarType) (dims : Option (List Nat)) (align : Nat)
deriving DecidableEq, Repr

namespace ParamShape

/-- A formal parameter of this shape takes what has the shape `a`.

* Values: the same number of components, compatible types (5.2.1) and the same alignment.
  `ptxas` compares the alignment also between a variable and a register: a formal
  `.param .align 8 .u32` takes neither a plain `.param .u32` variable nor a `.u32`
  register.
* Arrays: "matching type, size, and alignment" (7.1): the same element type, the same
  dimensions, the same alignment. A formal declared without a size takes an array of any
  dimensions. (`ptxas` is looser when one of the two is an array of a bit type.) -/
def takes : ParamShape → ParamShape → Bool
  | .value t al, .value a bl      => t.len == a.len && t.base.compatible a.base && al == bl
  | .array t ds al, .array a es bl => t == a && al == bl && (ds.isNone || ds == es)
  | _, _                          => false

/-- A value of this shape can be passed at all. A value of less than 32 bits cannot: "in
ABI compilation, passing predicate, 8-bit and 16-bit parameters to device functions is not
supported" (`ptxas`, for registers and for `.param` variables; the spec says it of
registers, 7.1). -/
def passable : ParamShape → Bool
  | .value t _     => decide (32 ≤ t.width)
  | .array _ _ _   => true

end ParamShape

namespace LVar

/-- The shape of a variable in parameter memory. -/
def shape? (v : LVar) : Option ParamShape :=
  match v.decl.type with
  | .data t =>
    if v.shape == some [] then some (.value t (v.decl.alignment.getD 1))
    else some (.array t v.shape (v.decl.alignment.getD 1))
  | _ => none

end LVar

namespace LFunction

variable {Form : Type u}

/-- The shape of a formal parameter, or of what stands for one at a call. -/
def shape? (f : LFunction Form) : ParamRef → Option ParamShape
  | .reg r => some (.value r.type (r.type.width / 8))
  | .var v => (f.vars[v.idx]?).bind (·.shape?)

/-- Variable `v` is one the function declares to pass an argument or receive a result: a
`.param` variable of the function, declared as the reference says, that is not one of its
own parameters. "A `.param` argument must be declared within the local scope of the
caller" (7.1). -/
def isCallVar (f : LFunction Form) (v : VarRef) : Bool :=
  v.scope == .function && v.space == .param && (f.vars[v.idx]?).any (·.space == .param) &&
    !((f.params ++ f.ret).any fun
      | .var w => w.idx == v.idx
      | .reg _ => false)

/-- The signature of the function: the shapes of its return values and of its
parameters. -/
def signature? (f : LFunction Form) : Option (List ParamShape × List ParamShape) :=
  (f.ret.mapM f.shape?).bind fun rs => (f.params.mapM f.shape?).map fun ps => (rs, ps)

/-- Two functions have the same type signature: their return values and parameters have
the same shapes, one for one. A register and a `.param` variable of the same type and
alignment are the same here, since each can be passed for the other (7.1). -/
def sameSignature (f g : LFunction Form) : Bool :=
  f.signature?.isSome && f.signature? == g.signature?

/-- The register is one the function declares, with this type. A call site is data an
instruction set hands to the kernel, and the kernel reads and writes the registers it
names; so, like the handler of the effects (`Decls.hasReg`), it takes none on trust. -/
def hasReg (f : LFunction Form) (r : RegRef) : Bool := f.regs[r.id]? == some r.type

end LFunction

namespace Prototype

/-- The shape of a parameter or return value of a `.callprototype` directive. -/
def shape? (d : VarDecl) : Option ParamShape :=
  match d.type with
  | .data t =>
    if d.space == .reg then some (.value t (t.width / 8))
    else if d.dims.isEmpty then some (.value t (d.alignment.getD 1))
    else some (.array t (d.dims.mapM id) (d.alignment.getD 1))
  | _ => none

/-- The signature of the prototype, as that of a function (`LFunction.signature?`). -/
def signature? (p : Prototype) : Option (List ParamShape × List ParamShape) :=
  (p.ret.mapM shape?).bind fun rs => (p.params.mapM shape?).map fun ps => (rs, ps)

end Prototype

namespace LFunction

variable {Form : Type u}

/-- The directives that are part of a prototype: `.noreturn` and the two that say how many
registers the function preserves (11.4.3, 11.5.8, 11.5.9). -/
def _root_.PTX.Tuning.promised (ts : List Tuning) : List Tuning :=
  ts.filter fun t =>
    t.name == "noreturn" || t.name == "abi_preserve" || t.name == "abi_preserve_control"

/-- The function has the signature of the prototype, and the two say the same directives
of a prototype: one with `.noreturn` "indicates that the function does not return to the
caller function" (11.4.3), and the numbers of registers a function preserves are what its
caller relies on. A call through a prototype the function does not have is undefined. -/
def hasSignature (f : LFunction Form) (p : Prototype) : Bool :=
  f.signature?.isSome && f.signature? == p.signature? &&
    (Tuning.promised f.tuning).all ((Tuning.promised p.tuning).contains ·) &&
    (Tuning.promised p.tuning).all ((Tuning.promised f.tuning).contains ·)

end LFunction

/-- **The constant can be represented in the type**: it is a number the type has. An
argument of a call may be "a constant that can be represented in the type of the formal
parameter" (7.1); elsewhere a constant "is converted to the appropriate size" (4.5.1),
which cuts it, and `ptxas` takes and cuts a call argument too.

* An integer constant is signed or unsigned (4.5.1) and has that value. For an unsigned
  type of `n` bits the value is from 0 to `2^n - 1`, for a signed one from `-2^(n-1)` to
  `2^(n-1) - 1`, and for a type of bits either. So `-1` cannot be passed for a `.u32`
  parameter and can for `.s32` and `.b32`; `0xffffffff` can for `.u32` and `.b32` and
  not for `.s32`; `0x123456789` for none of them. For a type of more than 64 bits a
  negative constant is none: its bits are extended with zeros (`Const.toBits?`).
* A double constant for a `.f32` parameter is one only if it is a number of single
  precision, exactly; a NaN is none. (Where an instruction takes such a constant it is
  rounded, 4.5.2; a call asks for more.)
* Otherwise, what `Const.toBits?` converts. -/
def _root_.PTX.Const.represented (c : Const) (t : DataType) : Bool :=
  (c.toBits? t).isSome &&
  match c with
  | .s64 v =>
    t == .pred ||
      (if t.elem.isSignedInt then
        decide (-(2 ^ (t.width - 1) : Int) ≤ v.toInt ∧ v.toInt < 2 ^ (t.width - 1))
      else if t.elem.isInt || decide (64 < t.width) then
        decide (0 ≤ v.toInt ∧ v.toInt < 2 ^ t.width)
      else decide (-(2 ^ (t.width - 1) : Int) ≤ v.toInt ∧ v.toInt < 2 ^ t.width))
  | .u64 v =>
    t == .pred ||
      (if t.elem.isSignedInt then decide (v.toNat < 2 ^ (t.width - 1))
      else decide (v.toNat < 2 ^ t.width))
  | .f64 v =>
    t != .f32 ||
      (!(FloatFormat.binary64.decode v).isNaN &&
        FloatFormat.binary32.convert .rn (FloatFormat.binary64.decode v)
          == FloatFormat.binary64.decode v)
  | _ => true

namespace Arg

variable {Form : Type u}

/-- The argument can be passed for a formal parameter of shape `formal`, in a call made
by `caller`: it names a register or a variable the caller declares, of a shape the
formal takes. A constant goes with a parameter that is one value, if it can be
represented in that type (`Const.represented`); its alignment is not asked for. -/
def fits (caller : LFunction Form) (formal : ParamShape) : Arg → Bool
  | .reg r   => caller.hasReg r && formal.takes (.value r.type (r.type.width / 8))
  | .var v   => caller.isCallVar v && (caller.shape? (.var v)).any formal.takes
  | .const c =>
    match formal with
    | .value t _ => t.len == 1 && c.represented t.base
    | _          => false

end Arg

namespace RetDest

variable {Form : Type u}

/-- The destination can take a return value of shape `formal`. -/
def fits (caller : LFunction Form) (formal : ParamShape) : RetDest → Bool
  | .reg r => caller.hasReg r && formal.takes (.value r.type (r.type.width / 8))
  | .var v => caller.isCallVar v && (caller.shape? (.var v)).any formal.takes

end RetDest

namespace Call

variable {Form : Type u}

/-- The call matches the function it calls, when function `caller` of the module makes
it: the callee is a device function; it is given an argument for every parameter and a
destination for every return value; each can be passed and fits; every register and
variable the call names is one the caller declares; and, for a call through a prototype,
the callee has the signature of that prototype of the caller.

The last is not a consequence of the others. A constant fits a parameter of every type it
has a value of, so the operands of a call can fit both a prototype and a function with
another signature. -/
def fits (m : LModule Form) (caller : Nat) (c : Call) : Bool :=
  match m.funcs[caller]?, m.funcs[c.func]? with
  | some cf, some f =>
    f.kind == .func &&
    c.args.length == f.params.length && c.rets.length == f.ret.length &&
    ((f.params.zip c.args).all fun (p, a) =>
      (f.shape? p).any fun sh => sh.passable && a.fits cf sh) &&
    ((f.ret.zip c.rets).all fun (p, d) =>
      (f.shape? p).any fun sh => sh.passable && d.fits cf sh) &&
    (match c.proto with
      | none   => true
      | some p => (cf.prototypes[p]?).any f.hasSignature)
  | _, _ => false

end Call

namespace Step

variable {Form : Type u}

/-! ## Values in frames -/

/-- Bytes as a number, the byte at the lowest address in the low bits. -/
def natOfBytes : List (BitVec 8) → Nat
  | []      => 0
  | b :: bs => b.toNat + 256 * natOfBytes bs

/-- The `n` low bytes of a number, lowest first. -/
def bytesOfNat (n x : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (x >>> (8 * i))

/-- The bits of a register of a frame, as a number. Undefined behaviour if a component
was never written. -/
def regValue (fr : Frame) (r : RegRef) : Except Stop Nat :=
  match fr.readReg r with
  | some v => .ok v.toNat
  | none   => Interp.undefined (.unwritten r)

/-- The bytes of a frame variable, as a number. Undefined behaviour if it has no
storage. -/
def varValue (t : Thread) (fr : Frame) (v : VarRef) : Except Stop Nat :=
  match fr.places[v.idx]?.bind id with
  | none   => Interp.undefined (.noStorage v)
  | some p =>
    match t.local.readBytes p.offset p.size with
    | .ok bs   => .ok (natOfBytes bs)
    | .error f => Interp.undefined (.fault .local f)

/-- Write a number to all the bytes of a variable of frame `fr`. -/
def setVar (t : Thread) (fr : Frame) (v : VarRef) (x : Nat) : Except Stop Thread :=
  match fr.places[v.idx]?.bind id with
  | none   => Interp.undefined (.noStorage v)
  | some p =>
    match t.local.writeBytes p.offset (bytesOfNat p.size x) with
    | .ok mem  => .ok { t with «local» := mem }
    | .error f => Interp.undefined (.fault .local f)

/-- Write a value to a parameter of the call the thread is executing. -/
def setParam (t : Thread) (p : ParamRef) (x : Nat) : Except Stop Thread :=
  match p, t.top? with
  | .reg r, _       => .ok (t.writeReg r (BitVec.ofNat _ x))
  | .var v, some fr => setVar t fr v x
  | .var _, none    => Interp.unsupported "a thread that has exited"

/-- The value of a parameter of frame `fr`. -/
def paramValue (t : Thread) (fr : Frame) : ParamRef → Except Stop Nat
  | .reg r => regValue fr r
  | .var v => varValue t fr v

/-- The value an argument passes for a formal parameter of shape `formal`, read in the
frame `fr` of the caller. -/
def argValue (t : Thread) (fr : Frame) (formal : ParamShape) : Arg → Except Stop Nat
  | .reg r   => regValue fr r
  | .var v   => varValue t fr v
  | .const c =>
    match formal with
    | .value ty _ =>
      match c.toBits? ty.base with
      | some b => .ok b.toNat
      | none   => Interp.unsupported "a constant that has no value of the type of the parameter"
    | _ => Interp.unsupported "a constant for an array parameter"

/-- Write a return value where the call wanted it, in the call the thread is executing. -/
def setDest (t : Thread) (d : RetDest) (x : Nat) : Except Stop Thread :=
  match d, t.top? with
  | .reg r, _       => .ok (t.writeReg r (BitVec.ofNat _ x))
  | .var v, some fr => setVar t fr v x
  | .var _, none    => Interp.unsupported "a thread that has exited"

/-! ## The frame of a callee -/

/-- A region of `n` bytes at `base` that holds the low bytes of `x`. -/
def regionOf (base n x : Nat) : Region := { base, bytes := (bytesOfNat n x).toArray }

/-- Ask the oracle where the frame variables of a call of `f` are and what they hold at
first: for each, in order, an offset in the local window and the contents as one number.
An answer outside these ranges is none (`Stop.noAnswer`). Whether the regions can be
together is for `Thread.push` to say. -/
def askFrame (f : LFunction Form) (w : Windows) :
    List (LVar × Nat) → List Nat → Except Stop (List (Option Region) × List Nat)
  | [], o => .ok ([], o)
  | (v, i) :: rest, o =>
    if f.inFrame i v then
      match v.size? with
      | none   => Interp.unsupported "a call of a function with a parameter without a size"
      | some n =>
        match o with
        | base :: x :: o' =>
          if base < w.local.size ∧ x < 2 ^ (8 * n) then
            (askFrame f w rest o').map fun (rs, o'') => (some (regionOf base n x) :: rs, o'')
          else .error .noAnswer
        | _ => .error .noAnswer
    else (askFrame f w rest o).map fun (rs, o') => (none :: rs, o')

/-- Answers for `askFrame` that fit if the local window has room above everything the
thread has allocated: each frame variable of function `fn` at the next multiple of its
alignment, holding zeros. For running programs; what is said about a program is said for
every answer that fits. -/
def frameAnswers (m : LModule Form) (t : Thread) (fn : Nat) : List Nat :=
  match m.funcs[fn]? with
  | none   => []
  | some f =>
    let top := t.local.regions.foldl (fun a r => max a (r.base + r.size)) 0
    (f.vars.zipIdx.foldl (init := (top, []))
      fun (top, out) (v, i) =>
        match f.inFrame i v, v.size? with
        | true, some n =>
          let a := max 1 (v.decl.alignment.getD 1)
          let base := (top + a - 1) / a * a
          (base + n, out ++ [base, 0])
        | _, _ => (top, out)).2

/-! ## Passing values -/

/-- The values a call passes: each argument, read in the frame `fr` of the caller, for the
parameter of `f` it stands for. -/
def argValues (f : LFunction Form) (t : Thread) (fr : Frame) (args : List Arg) :
    Except Stop (List Nat) :=
  (f.params.zip args).mapM fun (p, a) =>
    match f.shape? p with
    | some sh => argValue t fr sh a
    | none    => Interp.unsupported "a parameter that is not a value or an array"

/-- Write values to parameters of the call the thread is executing, one for one, in
order. -/
def setParams (t : Thread) (ps : List ParamRef) (vals : List Nat) : Except Stop Thread :=
  (ps.zip vals).foldlM (fun t (p, x) => setParam t p x) t

/-- Write return values where the call wanted them, one for one, in order. -/
def setDests (t : Thread) (ds : List RetDest) (vals : List Nat) : Except Stop Thread :=
  (ds.zip vals).foldlM (fun t (d, x) => setDest t d x) t

/-! ## Call and return -/

/-- Make a call for the thread, which is at the `call` instruction: the state of the
thread with the callee begun, and the answers of the oracle that are left. -/
def call (m : LModule Form) (w : Windows) (t : Thread) (c : Call) (o : List Nat) :
    Except Stop (Thread × List Nat) :=
  match t.top?, m.funcs[c.func]? with
  | none, _ => Interp.unsupported "a thread that has exited"
  | _, none => Interp.unsupported "a call of a function the module does not have"
  | some fr, some f =>
    if f.body.isNone then Interp.unsupported "a call of a function without a body"
    else if !c.fits m fr.func then
      Interp.undefined (.violated "a call that does not match the function")
    else
      -- The arguments are read in the caller, before the callee has a frame.
      (argValues f t fr c.args).bind fun vals =>
        (askFrame f w f.vars.zipIdx o).bind fun (rs, o') =>
          match (t.modifyTop fun fr => { fr with rets := c.rets }).push m c.func w rs with
          | none    => .error .noAnswer
          | some t1 => (setParams t1 f.params vals).map (·, o')

/-- Return from the call the thread is executing. In the kernel function the thread ends:
"a return instruction executed in a top-level entry routine will terminate thread
execution" (9.7.14.6). Otherwise the return values go where the `call` of the caller
wanted them, and the caller goes on with its next instruction. Not from a function that
says `.noreturn`: "if a function with `.noreturn` directive returns to the caller function
at runtime, then the behavior is undefined" (11.5.6). -/
def ret (m : LModule Form) (t : Thread) : Except Stop Thread :=
  match t.frames with
  | []  => Interp.unsupported "a thread that has exited"
  | [_] => .ok t.halt
  | callee :: caller :: _ =>
    match m.funcs[callee.func]? with
    | none   => Interp.unsupported "a return from a function the module does not have"
    | some f =>
      if f.tuning.any (·.name == "noreturn") then
        Interp.undefined (.violated "a return from a function that says .noreturn")
      else if f.ret.length != caller.rets.length then
        Interp.unsupported "a return that does not match its call"
      else
        (f.ret.mapM (paramValue t callee)).bind fun vals =>
          match t.pop with
          | none    => Interp.unsupported "a thread that has exited"
          | some t1 =>
            (setDests t1 caller.rets vals).map
              fun (t2 : Thread) => t2.modifyTop fun fr => { fr.advance with rets := [] }

end Step

end PTX
