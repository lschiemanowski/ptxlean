module

public import PTXLean.Core.Linked
public import PTXLean.Core.Memory.Address

/-!
# Memory layout and the initial memory of a module: definitions

A program can observe addresses: `mov` gives the offset of a variable in its state space,
`cvta` its generic address, and an initializer can store either (5.4.4). Neither the spec
nor the toolchain promises particular addresses (5.1.6). So the core does not compute them.
A `Layout` is an **input** that says where things are, and the core says what a layout must
satisfy (`Layout.admissible`). A theorem about a program holds for every admissible layout;
a test supplies the layout it observed on the device.

A layout places **names**, and a name is not always an allocation of its own. Two variables
the module defines never overlap. But an `.extern .shared` array of open size names the
shared memory the launch provides, and all such names may have the same address
(`LVar.isLaunchShared`).

A layout places the **static** variables of a module: those in `.global`, `.const` and
`.shared` space, whether declared at module scope or in a function body. They exist once
(`.shared` ones once per CTA), not once per call. The place of a `.shared` variable is its
offset in the slice of a CTA; its address in the CTA of rank `r` of a cluster is that plus
`Windows.sliceBase r` (`Memory/Address.lean`). `.local` variables and parameters live in
call frames and are placed with the thread state.

**A variable may have no storage.** A layout may leave a static variable without a place.
The spec gives every declared variable storage, but `ptxas` drops a variable the code does
not use, and then nothing the core asks of that variable (its size, its alignment, room in
a window) holds on the device: with an unused `.shared` byte aligned to 32 MB the device
still runs a cluster with slices 16 MB apart (`scripts/probes/run.sh`). A variable without
a place has no address (`Layout.addr?`), and an instruction that names it has undefined
behaviour. So what a theorem needs is said by the theorem: `Layout.placesNamed` says that
every static variable the code of some functions names has storage, which the device
provides because the assembler keeps what the code uses; `Layout.complete` says that
every one has. The functions that matter for a launch are those its kernel can reach
(`LModule.reach`): `ptxas` gives each kernel the `.shared` variables it uses, so a variable
only another kernel names may be without storage too.

A place means storage: when a launch begins, there is a region for every placed variable
(`Layout.holds`, `Start.sharedOk`), also for one the module only declares (`.extern`),
which another module or the toolchain provides. Only the `.extern .shared` arrays of open
size are names without storage of their own.

From a layout and a linked module, `Layout.image` builds the initial contents of global and
constant memory: one region per placed variable the module defines, holding its
initializer and zero elsewhere (5.1.3, 5.1.4). Constant memory is read-only. Variables the
module only declares (`.extern`), `.shared` variables and whatever the host allocates are
added by the launch.

How much a state space holds (`.const`: 64 KB, 5.1.3; `.shared`: 48 KB or more per CTA,
5.1.7) is not a rule here. A placed variable fits the windows the layout comes with, and
the capacity is a limit of the device and of how the module was compiled: the driver
compiles a module for `sm_120` with the capacity of `sm_120a`
(`scripts/probes/shared-64k.ptx`).
-/

@[expose] public section

namespace PTX

universe u

/-- Where a variable is: its offset in its state space and its size in bytes. -/
structure Placement where
  offset : Nat
  size   : Nat
deriving DecidableEq, Repr

namespace Placement

def disjoint (p q : Placement) : Bool := p.offset + p.size ≤ q.offset || q.offset + q.size ≤ p.offset

end Placement

/-- Where the memory of a module is. -/
structure Layout where
  /-- The windows of the generic address space. -/
  windows  : Windows
  /-- The module-scope variables, in the order of `LModule.vars`: a placement for each that
  has storage. -/
  vars     : List (Option Placement) := []
  /-- For each function, its variables in the order of `LFunction.vars`: a placement for
  the static ones that have storage, nothing for those that live in a call frame. -/
  funcVars : List (List (Option Placement)) := []
  /-- The address of each function, as an initializer or `mov` gives it. -/
  funcs    : List Nat := []
deriving DecidableEq, Repr

/-- A variable is static: it is in `.global`, `.const` or `.shared` space. -/
def LVar.isStatic (v : LVar) : Bool :=
  v.space == .global || v.space == .const || v.space == .shared

/-- The variable names memory the launch provides and not an allocation of its own: an
`.extern .shared` array whose size is left open. Several such names can stand for the same
memory. `ptxas` gives them all the address after the last `.shared` variable of the module,
where the shared memory a launch asks for begins (`scripts/probes/shared-extern.ptx`). -/
def LVar.isLaunchShared (v : LVar) : Bool :=
  v.space == .shared && v.decl.linkage == .extern && v.size?.isNone

/-- A static variable with its place. -/
structure Static where
  var   : LVar
  /-- The function it is declared in; `none` at module scope. -/
  func  : Option Nat
  place : Placement
deriving DecidableEq, Repr

namespace Layout

variable {Form : Type u}

/-- The static variables of a module that have storage, with their places. -/
def statics (l : Layout) (m : LModule Form) : List Static :=
  (m.vars.zip l.vars).filterMap (fun (v, p) => p.map fun p =>
    { var := v, func := none, place := p }) ++
  (m.funcs.zipIdx.zip l.funcVars).flatMap fun ((f, i), ps) =>
    (f.vars.zip ps).filterMap fun (v, p) => p.map fun p => { var := v, func := some i, place := p }

/-- The offset of a variable in its state space, if it has storage. `fn` is the function a
function-scope reference belongs to. -/
def addr? (l : Layout) (fn : Option Nat) (ref : VarRef) : Option Nat :=
  match ref.scope with
  | .module   => (l.vars[ref.idx]?.bind id).map (·.offset)
  | .function =>
    fn.bind fun i => ((l.funcVars[i]?.bind (·[ref.idx]?)).bind id).map (·.offset)

/-- One static variable is placed legally: with the size its declaration gives, at a
multiple of its alignment (5.4.5), and inside its state space: a `.const` variable inside
the window, a `.shared` one inside a slice of the window, a `.global` one below `2^bits`
and outside every window. A slice is a multiple of the alignment of every `.shared`
variable, so that the variable is aligned in every CTA of a cluster. And the window a
variable lies in begins at a multiple of its alignment, so that its generic address is "an
integer multiple of byte-count" (5.4.5) as its offset is: the windows begin at multiples
of 16 (`Windows.grain`), which says it for alignments up to that. (Found in a review: a
`.const` variable with `.align 32` in a window at `0x1010`.) -/
def placedOk (l : Layout) (bits : Nat) (s : Static) : Bool :=
  let p := s.place
  (match s.var.size? with
    | some n => p.size == n
    | none   => true) &&
  p.offset % (s.var.decl.alignment.getD 1) == 0 &&
  (match s.var.space with
    | .const  =>
      decide (p.offset + p.size ≤ l.windows.const.size) &&
        l.windows.const.base % (s.var.decl.alignment.getD 1) == 0
    | .shared =>
      decide (p.offset + p.size ≤ l.windows.slice) &&
        l.windows.slice % (s.var.decl.alignment.getD 1) == 0 &&
        l.windows.shared.base % (s.var.decl.alignment.getD 1) == 0
    | _       =>
      decide (p.offset + p.size ≤ 2 ^ bits) &&
        l.windows.all.all fun w => (⟨w.base, w.size⟩ : Placement).disjoint p)

/-- No two of the listed variables that share a state space overlap, except that names
for the shared memory of the launch may. -/
def apart : List Static → Bool
  | [] => true
  | s :: rest =>
    (rest.all fun t =>
      s.var.space != t.var.space || s.place.disjoint t.place ||
        (s.var.isLaunchShared && t.var.isLaunchShared)) && apart rest

/-- The layout fits the module: the windows are well formed; only static variables have a
placement, and a static one may have none; each that has one is placed legally and no two
overlap; and the functions have different addresses below `2^bits`, so that they stay
different when they are stored. -/
def admissible (l : Layout) (m : LModule Form) : Bool :=
  let bits := m.config.addressSize.bits
  l.windows.wellFormed bits &&
  l.vars.length == m.vars.length &&
  l.funcVars.length == m.funcs.length &&
  ((m.funcs.zip l.funcVars).all fun (f, ps) =>
    ps.length == f.vars.length && (f.vars.zip ps).all fun (v, p) => p.isNone || v.isStatic) &&
  l.funcs.length == m.funcs.length &&
  l.funcs.eraseDups.length == l.funcs.length &&
  (l.funcs.all fun a => decide (a < 2 ^ bits)) &&
  (l.statics m).all (l.placedOk bits) &&
  apart (l.statics m)

/-- Every static variable of the module has storage. -/
def complete (l : Layout) (m : LModule Form) : Bool :=
  l.vars.all (·.isSome) &&
  (m.funcs.zip l.funcVars).all fun (f, ps) =>
    (f.vars.zip ps).all fun (v, p) => p.isSome == v.isStatic

/-- The static variables an instruction names in its operands. -/
def namedStatics (s : LStmt Form) : List VarRef :=
  (s.instr.operands.flatMap (·.atoms)).filterMap fun
    | .var v _ => if v.space == .global || v.space == .const || v.space == .shared then some v
                  else none
    | _        => none

/-- The functions an instruction names in its operands: the target of a call, a function
whose address it takes, the possible targets of an indirect call. -/
def namedFuncs (s : LStmt Form) : List Nat :=
  (s.instr.operands.flatMap (·.atoms)).flatMap fun
    | .func f         => [f]
    | .callTargets fs => fs
    | _               => []

/-- Every static variable an instruction of the listed functions names has storage. This
is what a theorem about a program assumes of the layout, for the functions the program
runs; on the device it holds because the assembler keeps the variables the code uses.
Variables an initializer names need no mention: `Layout.image` exists only if they have
addresses. -/
def placesNamed (l : Layout) (m : LModule Form) (fns : List Nat) : Bool :=
  fns.all fun i =>
    ((m.funcs[i]?.bind (·.body)).getD []).all fun s =>
      (namedStatics s).all fun v => (l.addr? (some i) v).isSome

/-- Every `.global` and `.const` variable the layout places is one the module defines, not
one it only declares (`.extern`). Then loading the module provides all of them. -/
def ownsPlaced (l : Layout) (m : LModule Form) : Bool :=
  (l.statics m).all fun s => s.var.space == .shared || s.var.decl.linkage != .extern

/-- The value an element of an initializer stands for; `fn` is the function the variable is
declared in. -/
def elemValue (l : Layout) (fn : Option Nat) : LInit → Option (BitVec 64)
  | .bits v => some v
  | .var ref off generic byte =>
    ((l.addr? fn ref).bind fun a =>
      if generic then l.windows.generic? ref.space a else some a).map fun a =>
      pick byte (BitVec.ofNat 64 a + off)
  | .func f byte => l.funcs[f]?.map fun a => pick byte (BitVec.ofNat 64 a)
where
  /-- One byte of a value, for the `mask()` operator, or all of it. -/
  pick (byte : Option Nat) (v : BitVec 64) : BitVec 64 :=
    match byte with
    | some i => (v >>> (8 * i)) &&& 0xFF
    | none   => v

/-- The initial bytes of a static variable: the elements of its initializer one after the
other, least significant byte first, and zero after them. -/
def initBytes (l : Layout) (s : Static) : Option (Array (BitVec 8)) :=
  let k := s.var.elemBytes
  (s.var.init.mapM (l.elemValue s.func)).bind fun values =>
    let bytes := values.flatMap fun v => Mem.toBytes k (v.setWidth (8 * k))
    if bytes.length ≤ s.place.size then
      some (bytes ++ List.replicate (s.place.size - bytes.length) 0).toArray
    else none

/-- The initial contents of the memory a module defines. -/
structure Image where
  global : Mem := {}
  const  : Mem := {}
deriving DecidableEq, Repr

/-- The regions of the variables a module defines in one state space. -/
def regions (l : Layout) (m : LModule Form) (space : StateSpace) (writable : Bool) :
    Option (List Region) :=
  ((l.statics m).filter fun s => s.var.space == space && s.var.decl.linkage != .extern).mapM
    fun s => (l.initBytes s).map fun bytes => { base := s.place.offset, bytes, writable }

/-- The initial global and constant memory of a module under a layout: its own variables
that have storage, initialized. `none` if the layout is not admissible, or an initializer
names something that has no address. -/
def image (l : Layout) (m : LModule Form) : Option Image :=
  if l.admissible m then
    (l.regions m .global true).bind fun g =>
    (l.regions m .const false).bind fun c =>
    (Mem.allocAll {} g).bind fun global =>
    (Mem.allocAll {} c).map fun const => { global, const }
  else none

end Layout

namespace LModule

variable {Form : Type u}

/-- The functions a function can reach through the names in the code: itself, the
functions its instructions name, those these name, and so on. A function that is reached
only through an address read from memory is not found; a theorem about such a program
lists it itself. -/
def reach (m : LModule Form) (fn : Nat) : List Nat :=
  go m.funcs.length [fn]
where
  go : Nat → List Nat → List Nat
    | 0, acc => acc
    | fuel + 1, acc =>
      let named := acc.flatMap fun i =>
        ((m.funcs[i]?.bind (·.body)).getD []).flatMap Layout.namedFuncs
      let next := (acc ++ named).eraseDups
      if next.length == acc.length then acc else go fuel next

end LModule

end PTX
