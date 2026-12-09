module

public import PTXLean.Instructions.Address

/-!
# `cvta` (9.7.10.23)

```
cvta.space.size     p, a;          // source address in register a
cvta.space.size     p, var;        // get generic address of var
cvta.space.size     p, var+imm;    // generic address of var+offset
cvta.to.space.size  p, a;
.space = { .const, .global, .local, .shared{::cta, ::cluster}, .param{::entry} };
.size  = { .u32, .u64 };
```

"Convert a const, Kernel Function Parameters (`.param`), global, local, or shared address
to a generic address, or vice-versa." "When converting a generic address into a const,
Kernel Function Parameters (`.param`), global, local, or shared address, the resulting
address is undefined in cases where the generic address does not fall within the address
window of the specified state space."

| Form | | Checked |
|---|---|---|
| `cvta.space.u64 p, a`, `a` a 64-bit register or a component of one, of an integer or bit type, for each space and spelling but `.param` and `.param::entry` | defined: the generic address of the address `a` of the space (`toGeneric`) | the device: the probe, for every such space and spelling; random programs, for every such space and spelling, and under a guard |
| `cvta.space.u64 p, var` and `p, var+imm`, `var` of that space, `imm` any integer, added modulo `2^64`, for each space and spelling but `.param` and `.param::entry` | defined: the same, of the address of `var` plus `imm` | the device: the probe, for every such space and spelling, with an offset inside the variable, a negative one and one just past it, but for `.const` (`c+16`, `c+8`, `c+64`: `c` is at the start of the constant bank, and `c+-8` is only observed); random programs, with offsets inside the variable |
| `cvta.param.u64 p, var` and `p, var+imm`, `cvta.param::entry` the same, `var` a kernel parameter and `0 ≤ imm` less than the bytes of its first element (`Ctx.elems`) | defined: the generic address of the parameter plus `imm` | the device: the probe, `pbuf`, `pbuf+4` and `pbuf+7`, by both names; random programs, `pbuf` and `pbuf+k` by both names, each followed by a load through the result |
| `cvta.param.u64 p, a` and `cvta.to.param.u64 p, a`, the same with `::entry`, `a` a register, where the address of parameter memory (`a`, or what `cvta.to.param` gives) is in the first element of a kernel parameter of the kernel (`inParam`) | defined: `toGeneric` and `fromGeneric` | the device: the probe, the round trip through a register by both names; random programs, the same, with a load through the result |
| `cvta.to.space.u64 p, a`, for each space and spelling but `.param` and `.param::entry` | defined: the address in the space of the generic address `a` (`fromGeneric`) | the device: the probe, for every such space and spelling; random programs, for every such space and spelling |
| the same register forms with an address in the window of the kernel parameters but in the first element of none; `cvta.param.u64 p, var+imm` with `imm` negative or beyond the first element of `var` | **refused** (`unsupported`): the address may be one that is no kernel parameter's, which the section makes undefined, or one in a later element of an array parameter, and a program cannot tell which (below) | the probe records what the device gives for `pbuf+8`, `pbuf+-1` and the address of `pbuf` plus 256, by both names |
| a generic address outside the window of the space for `cvta.to`; for `.shared` and `.shared::cta` an address not of the CTA's own shared memory, for `.shared::cluster` one not of its cluster's; for `.param` an address outside the window of the kernel parameters, or a variable that is not a kernel parameter | **undefined behaviour**, as the section says | the probe records what the device gives, as an observation |
| `cvta.const.u64` and `cvta.local.u64` of an address outside the window of the space | **refused** (`unsupported`): the section does not say what its generic address is, and the device does not cut it to the width of the space as it does for `.shared` | the probe records what the device gives |
| `cvta.const` and `cvta.to.const` in a module with a kernel parameter `.ptr.const`; a variable of an opaque type as the source | **invalid**, a rule of the module (below) | `ptxas` |
| `cvta.space.u32`, `cvta.to.space.u32` in a module with `.address_size 64` | **invalid**, following `ptxas` (below) | `ptxas` |
| every form in a module with `.address_size 32` | **refused** (`unsupported`): 32-bit addressing, as for `ld` and `st` | the spec only |
| a guarded write to a component of a vector register | **refused** (`unsupported`; `docs/deviations.md`, D1) | the probe records what the device gives |

**The meaning is the core's** (`Memory/Address.lean`; `docs/design.md`, 7.2): the
generic address of an address of a state space is `Windows.generic?`, the conversion back
is `Windows.toSpace?`, defined where `Windows.inSpace` (`isspacep`) is true, and the shared
memory of a cluster is `Windows.inCluster`. Global memory has no window: "an address that
does not fall within [the windows] maps to global memory" (6.4.1.1), so a global address
is its generic address, and the window of the kernel parameters, which is part of the
global window, counts as global for `cvta.to.global` (the core's decision,
`scripts/probes/param-window.ptx`). So `cvta.to.global` of the pointer the host passed
returns the pointer, and a load through it reads what the host put there.

**An address of a state space with a window** is an address in the window: `cvta.space`
of `a` is defined where `cvta.to.space` converts the generic address back to `a`
(`toGeneric`). Beyond the window, the section says the behaviour is undefined for
`.shared` ("the address must belong to the space specified by `::cta` or `::cluster`
sub-qualifier, otherwise the behavior is undefined") and for `.param` ("operand `a` must be
a kernel parameter address, otherwise behavior is undefined"), and nothing for `.const` and
`.local`; there the form is refused. The device does not settle it either: `cvta.shared`
of an address plus `2^32` in a register gives the generic address of the address, while
`cvta.const`, `cvta.local` and `cvta.param` add the 64 bits (`scripts/probes/cvta.py`). A memory
instruction that names a state space cuts the address to the width of the space (6.4.1,
`Windows.route`); `cvta` does not, here.

**Kernel parameters.** "For `.param{::entry}` state space, operand `a` must be a kernel
parameter address, otherwise behavior is undefined." The window of the kernel parameters
in the core can be larger than the bytes the parameters take (`Launch.paramsOk` asks only
that each lies in it), and no effect gives a program where the parameters are: `Ctx` has
the windows and, for each variable the instruction can name, the bytes of one element
(`elems`), and `Eff.addrOf` gives the offset of a kernel parameter in parameter memory. So
a program can show an address of parameter memory to be a kernel parameter address when
it lies in the first element of a kernel parameter (`inParam`, which asks `addrOf` for each
`.param` variable of `elems`): for `cvta.param` of a register the address in the register,
for `cvta.to.param` the address it converts the generic address to, and for `var+imm` the
parameter plus the offset. Those are converted. Outside the window of the kernel
parameters the address is none of a parameter, and the behaviour is undefined. In the
window but outside the first element of every kernel parameter it may be an address that
is no kernel parameter's, which the section makes undefined, or one in a later element of
an array parameter, and a program cannot tell which: such a conversion is refused
(`unsupported`). Defining the whole window would define what the section calls undefined. On the device the window is linear
(`pbuf+8` is 8 after `pbuf`, the address of `pbuf` plus 256 converts to 256 after its
generic address, both ways) and `pbuf+-1` is `2^32 - 1` after `pbuf`, the offset cut to 32
bits; the probe records it as an observation. A core that gave a program the placements of
the kernel's parameters with their whole size would bring back the later elements of array
parameters.

**The shared memory of a cluster.** `.shared` and `.shared::cta` are the shared memory of
the CTA that executes the instruction: of the shared window only its own slice, as
`isspacep.shared` has it (`Windows.inSpace` with the rank of the CTA, which the program
reads from `%cluster_ctarank`). `.shared::cluster` is the shared memory of its cluster
(`Windows.inCluster`, with `%cluster_nctarank`): `cvta.shared::cluster` of the
`.shared::cluster` address of another CTA's variable is that variable's generic address,
and `cvta.to.shared::cluster` gives the address back, which `ld.shared::cluster` reads
(the probe, with two CTAs in a cluster). With `::cta` the same addresses are undefined; the
device converts them as with `::cluster`, which the probe records.

**The address of a variable.** The variable must be of the state space the instruction
names (`ptxas`: "State space mismatch"). Its address is the one the kernel gives it
(`Eff.addrOf`), and the offset is added modulo `2^64`; the generic address is that of the
sum, under the rule above. So `var+imm` may leave the variable as long as it stays in the
window (and for `.shared` in the CTA's slice), as the section's "with an optional offset"
does not forbid. An offset is any integer the syntax tree holds (64 bits): the limit of
6.4.1 is that of an address operand in brackets, the section has none, and `ptxas` takes
larger offsets. On the device `cvta.global` of `g+2^32` adds all 64 bits; for `.const`,
`.local`, `.shared` and `.param` it cuts the offset to 32 bits (the probe, as an
observation), and there the address is beyond the window, where the model gives no
result. For `.param` the variable must be a kernel parameter: a `.param`
variable of a device function, or one a kernel declares in its body, lives in the frame
(`Machine.addr?`), and `cvta.param` of it is undefined. `ptxas` takes the first and
rejects the second ("Illegal to take address of parameter"), which the decoder does not
see.

**`.u32`.** "The source and destination addresses must be the same size", and
`.address_size` "specifies the address size assumed throughout the module" (11.1.3): in a
module with `.address_size 64` a generic address has 64 bits, and the spec's way to a
32-bit one is `cvt` ("use `cvt.u32.u64` or `cvt.u64.u32` to truncate or zero-extend
addresses"). `ptxas` reads `cvta.space.u32` there as 32-bit addressing and rejects the
module ("Program uses 32-bit address ... which is conflicting with .address_size 64", then
"32-Bit ABI ... is not supported on sm_90 or higher architectures", and on `sm_80` "32-Bit
compilation is no longer supported"). The decoder follows `ptxas`: invalid. In a module
with `.address_size 32` every form is refused, as `ld` and `st` refuse 32-bit addressing.
A 32-bit address of shared memory, as optimized code has it (`mov.u32 %r, s` and
`st.shared.b32 [%r]`), is not `cvta`'s: `mov` of the address of a variable and an address
register narrower than 64 bits are refused by `mov`, `ld` and `st` today.

**Operands.** `p` is a register or a component of a vector register, of `.u64` or a type
that goes with it (5.2.1: `.s64`, `.b64`); not the bit bucket (`ptxas`: "Result discard
mode is not allowed"). `a` is the same, not a special register. Where `ptxas` accepts more
than the syntax has, the decoder follows the spec and says invalid: a constant as `a`
(`cvta.global.u64 p, 4096`), a register with an offset (`%r+4`), an array element
(`s[2]`), and the size before the space (`cvta.u64.global`).

**Versions and targets.** "Introduced in PTX ISA version 2.0" and "requires `sm_20` or
higher" (`feature`); `.const` from PTX 3.1 (`constFeature`); `.param` from PTX 7.7 and
`sm_70` (`paramFeature`); `::cta` and `::cluster` from PTX 7.8, `::cta` on `sm_30` and
`::cluster` on `sm_90`, and `::entry` from PTX 8.3: the features the memory instructions
have for these spellings (`spaceFeature`).

**The module.** "The current implementation does not allow generic pointers to const space
variables in programs that contain pointers to constant buffers passed as kernel
parameters": a module in which some kernel has a parameter `.ptr.const` (5.1.6.3) has no
`cvta.const`, of a register or of a variable, in any kernel or function, before or after
that kernel; `ptxas` rejects it ("Program using constant pointers passed as entry function
parameter cannot use cvta.const"). The note speaks of generic pointers, that is
`cvta.const`; `ptxas` rejects `cvta.to.const` too, with the same message, and the model
follows `ptxas` where it is narrower: `cvta.to.const` is invalid there as well. A
`.ptr.global` or a `.ptr` without a space does not forbid either. A variable of an opaque type (`.texref`, `.samplerref`, `.surfref`) is not a
source of `cvta`: 5.3 limits their use to the texture and surface instructions, the query
instructions and `mov` to take a pointer; `ptxas` takes it (`STRICTER`). The decoder does
not see the declarations, so these are rules of the module (`moduleError`), which
`Instructions.checkModule` applies: the instruction is invalid. The order is that of the
layer: a module is decoded first and the check of the whole module comes after, so a
module that does not decode is never asked these rules. In a module with
`.address_size 32` and a `.ptr.const` kernel parameter, `cvta.const.u32 %r, c` is refused
as 32-bit addressing (`unsupported`, not defined), not called invalid by the rule.

Checked: the decoder against `ptxas` (`scripts/sweep.py`, and the cases of
`scripts/probes/instructions.sh`, each with an example in `Tests/Instructions/Cvta.lean`);
the program against an RTX 5090 by `scripts/probes/cvta.py`, whose kernels named `model:`
the model runs in `Tests/Instructions/Cvta.lean` too, and by random programs (`lake exe
instrfuzz`), which convert the addresses of the arrays they access, the pointer the host
passed and the kernel parameter, and load and store through the results. An address is
in a register the random programs do not compare, since the model and the device have
their memory elsewhere: what they compare is the bytes. They have no component of a
vector register as an operand of `cvta` (their vector register is `.v4 .b32`): that the
probe runs. The round trip and the accesses through a converted address are also the
laws at the end of this file, which are about the two conversions `toGeneric` and
`fromGeneric`, not about the instructions where one of them refuses.
`fromGeneric_toGeneric`: the conversion back after `toGeneric` gives the address back
wherever `toGeneric` gives one, for `.global` only of an address in global memory
(`Windows.inSpace .global`): `cvta.global` of the base of the constant window gives it
unchanged, and `cvta.to.global` of that is undefined. `toGeneric_fromGeneric`: `toGeneric`
after `fromGeneric` gives the generic address back wherever `fromGeneric` gives a result.
For the instructions the same holds where both convert: for `.param` from a register only
for an address of parameter memory in the first element of a kernel parameter (`inParam`);
there `cvta.to.param` after `cvta.param`, and `cvta.param` after `cvta.to.param`, give the
address back; elsewhere in the window of the kernel parameters both are refused.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Cvta

/-- The state space of the conversion. `.shared` and `.shared::cta` are the shared memory
of the CTA, `.shared::cluster` that of its cluster; `.param` and `.param::entry` are the
kernel parameters. -/
inductive Space where
  | const
  | global
  | «local»
  | shared
  | cluster
  | param
deriving DecidableEq, Repr

/-- The state space whose window the conversion uses. -/
def Space.state : Space → StateSpace
  | .const   => .const
  | .global  => .global
  | .local   => .local
  | .shared  => .shared
  | .cluster => .shared
  | .param   => .param

/-- The spaces as the instruction names them. -/
def names : List (String × Space) :=
  [("const", .const), ("global", .global), ("local", .local), ("shared", .shared),
   ("shared::cta", .shared), ("shared::cluster", .cluster), ("param", .param),
   ("param::entry", .param)]

/-- The source of the conversion: an address in a register, or the address of a variable
plus an offset. -/
inductive Src where
  | reg (a : LAtom)
  | var (v : VarRef) (off : BitVec 64)
deriving DecidableEq, Repr

/-- `cvta.space.u64 dst, src` or, with `back`, `cvta.to.space.u64 dst, src`. -/
structure Form where
  /-- `cvta.to`: from a generic address to an address of the space. -/
  back  : Bool
  /-- The space as the instruction writes it. -/
  name  : String
  space : Space
  dst   : LAtom
  src   : Src
deriving DecidableEq, Repr

/-- The destination can be written as `.u64`, and a register source read as `.u64`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .u64 f.dst &&
    match f.src with
    | .reg a   => Sem.canRead .u64 a
    | .var _ _ => true

/-! ## The conversions -/

/-- **The address of a generic address `g` in a state space** (`cvta.to`), for a CTA of
rank `rank` in a cluster of `n` CTAs: for `.shared::cluster` the offset in the shared window
if `g` is in the shared memory of the cluster; otherwise `Windows.toSpace?`, which is
defined where `g` is in the window of the space, and for `.shared` in the CTA's own slice
of it. Nothing where the section says the result is undefined. -/
def fromGeneric (w : Windows) (s : Space) (rank n g : Nat) : Option Nat :=
  match s with
  | .cluster => if w.inCluster n g then some (w.resolve g).2 else none
  | s        => w.toSpace? s.state g rank

/-- **The generic address of an address `x` of a state space** (`cvta`): for global memory
the address itself (6.4.1.1); for a space with a window its generic address
(`Windows.generic?`), if `x` is an address of the space, that is, if converting the
generic address back gives `x`. -/
def toGeneric (w : Windows) (s : Space) (rank n x : Nat) : Option Nat :=
  match s with
  | .global => some x
  | s       =>
    (w.generic? s.state x).bind fun g => if fromGeneric w s rank n g == some x then some g else none

/-! ## The decoder -/

/-- The feature of the instruction: "introduced in PTX ISA version 2.0", "requires `sm_20`
or higher". -/
def feature : Feature := ⟨"cvta"⟩

/-- "`cvta.const` and `cvta.to.const` introduced in PTX ISA version 3.1." -/
def constFeature : Feature := ⟨"cvta.const"⟩

/-- "`cvta.param` and `cvta.to.param` introduced in PTX ISA version 7.7", "requires `sm_70`
or higher". -/
def paramFeature : Feature := ⟨"cvta.param"⟩

/-- The offset of `var+imm`: any integer the syntax tree holds, as its 64 bits. The section
says only "a variable ... with an optional offset"; the limit of 6.4.1 is that of an address
operand in brackets, and `ptxas` takes larger offsets. -/
def offset (c : Const) : Except DecodeError (BitVec 64) :=
  match c.int? with
  | some (x, _) => .ok x
  | none => invalid "cvta: an offset that is not an integer"

/-- Which form an instruction is. Everything that makes it invalid is tested before what
makes it not defined. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  let back := i.mods.head? == some "to"
  match (if back then i.mods.drop 1 else i.mods), i.operands with
  | [name, size], [.atom d, .atom a] =>
    match names.lookup name with
    | none => invalid "cvta: a state space and then .u32 or .u64 are expected"
    | some s =>
      if size != "u32" && size != "u64" then
        invalid "cvta: .u32 or .u64 is expected after the state space"
      else
        let t : DataType := if size == "u32" then .u32 else .u64
        if !(isRegister d && Sem.canWrite t d) then
          invalid "cvta: the destination is a register that fits the size"
        else
          let src : Except DecodeError Src :=
            match a with
            | .reg _ _ =>
              if Sem.canRead t a then .ok (.reg a)
              else invalid "cvta: the source register does not fit the size"
            | .var v off =>
              if back then invalid "cvta.to: the source is a register"
              else if v.space != s.state then invalid "cvta: a variable of another state space"
              else (offset off).map (.var v)
            | _ => invalid "cvta: the source is a register or a variable"
          src.bind fun src =>
            if size == "u32" && cfg.addressSize == .a64 then
              invalid "cvta.u32: a 32-bit address in a module with .address_size 64"
            else if cfg.addressSize != .a64 then unsupported "cvta: 32-bit addressing"
            else if i.guarded && !Sem.guardSafe d then
              unsupported "cvta: a guarded write to a component of a vector register"
            else .ok ⟨back, name, s, d, src⟩
  | [_, _], [_, _] => invalid "cvta: the operands are a register, and a register or a variable"
  | _, _ => invalid "cvta: a state space, .u32 or .u64, and two operands are expected"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

/-- What a form needs to be available. -/
def features (f : Form) : List Feature :=
  [feature] ++ (if f.space == .const then [constFeature] else []) ++
    (if f.space == .param then [paramFeature] else []) ++ spaceFeature f.name ++
    DataType.u64.feature?.toList

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## The rules of the module

Two rules need more than the instruction: the decoder sees the configuration and the
instruction, not the declarations of the module. `Instructions.checkModule` applies them to
the linked module, and rejects the instruction as invalid (`LinkError.decode`). -/

/-- The declaration of a variable, in the module or in the function. -/
def declOf {F : Type} (m : LModule F) (fn : LFunction F) (v : VarRef) : Option VarDecl :=
  match v.scope with
  | .module   => (m.vars[v.idx]?).map (·.decl)
  | .function => (fn.vars[v.idx]?).map (·.decl)

/-- Whether a declaration has an opaque type (`.texref`, `.samplerref`, `.surfref`). -/
def opaqueDecl (d : VarDecl) : Bool :=
  match d.type with
  | .data _ => false
  | _       => true

/-- Whether a kernel of the module has a parameter that is a pointer into the constant
space (`.ptr.const`, 5.1.6.3). -/
def constPointers {F : Type} (m : LModule F) : Bool :=
  m.funcs.any fun fn =>
    fn.kind == .entry && fn.vars.any fun v => v.decl.ptr.any (·.space == some .const)

/-- What is wrong with one `cvta` of function `fn`, given whether the module has a constant
pointer as a kernel parameter.

* "The current implementation does not allow creation of generic pointers to constant
  variables (`cvta.const`) in programs that have pointers to constant buffers passed as
  kernel parameters" (5.1.6.1; the section says it too). `ptxas`
  rejects every `cvta.const` and `cvta.to.const` of such a module, of a register or of a
  variable, in any kernel or function ("Program using constant pointers passed as entry
  function parameter cannot use cvta.const").
* A variable of an opaque type: "the use of these opaque types is limited to" their
  definition and initialization, the texture and surface instructions, the query
  instructions, and "creating pointers to opaque variables using `mov`" (5.3); `cvta` is
  not among them. `ptxas` takes `cvta.global` of a `.texref` or a `.surfref`, and
  `cvta.param` of a `.samplerref` kernel parameter (`STRICTER`). -/
def formError {F : Type} (m : LModule F) (fn : LFunction F) (constPtrs : Bool) (f : Form) :
    Option String :=
  if constPtrs && f.space == .const then
    some "cvta.const: a module with a constant pointer as a kernel parameter (.ptr.const)"
  else
    match f.src with
    | .var v _ =>
      if (declOf m fn v).any opaqueDecl then some "cvta: a variable of an opaque type"
      else none
    | .reg _ => none

/-- The first `cvta` of the module that breaks one of the rules: the function, the number
of the instruction, and why. `get` finds the form of `cvta` in a form of the instruction
set. -/
def moduleError {F : Type} (get : F → Option Form) (m : LModule F) :
    Option (String × Nat × String) :=
  let constPtrs := constPointers m
  m.funcs.findSome? fun fn =>
    (fn.body.getD []).zipIdx.findSome? fun (st, pc) =>
      ((get st.form).bind (formError m fn constPtrs)).map fun why => (fn.name, pc, why)

/-! ## The program -/

/-- Why a `.param` conversion is not defined where the address is not in the first element
of a kernel parameter: the section makes an address that is no kernel parameter's
undefined, and a program cannot tell such an address from one in a later element of an
array parameter (`Ctx.elems` gives the bytes of one element). -/
def paramReason : String :=
  "cvta.param: an address outside the first element of every kernel parameter, which a program cannot tell from one in a later element of an array parameter"

/-- **Whether an address of parameter memory is in the first element of a kernel
parameter** of the kernel: of the variables the instruction can name (`Ctx.elems`), each
`.param` variable of the function whose address is in parameter memory (`Eff.addrOf`; a
`.param` variable of a device function, or one a kernel declares in its body, is in its
frame), with the bytes of its first element. -/
def inParam : List (VarRef × Nat) → Nat → Prog Eff Bool
  | [], _ => Prog.pure false
  | (v, n) :: rest, x =>
    if v.scope == .function && v.space == .param then
      (Sem.addrOf v).bind fun r =>
        if r.1 == .param && r.2 ≤ x && x < r.2 + n then Prog.pure true else inParam rest x
    else inParam rest x

/-- The address the source stands for: the value of the register, or the address of the
variable plus the offset. The variable of `.param` must be a kernel parameter, which is in
parameter memory; otherwise the behaviour is undefined. For `.param` with a variable only
an offset inside the parameter's first element is taken (`Ctx.elems`); see `inParam`. -/
def source (f : Form) : Prog Eff Nat :=
  match f.src with
  | .reg a     => (Sem.read .u64 a).bind fun x => Prog.pure x.toNat
  | .var v off =>
    (Sem.addrOf v).bind fun r =>
      if r.1 != f.space.state then
        if f.space == .param then
          Sem.undefined (.violated "cvta.param of a variable that is not a kernel parameter")
        else Sem.unsupported "cvta: a variable that is not in the state space it is declared in"
      else if f.space == .param then
        Sem.ctx.bind fun c =>
          if off.toNat < ((c.elems.lookup v).getD 0) then Prog.pure (r.2 + off.toNat)
          else Sem.unsupported paramReason
      else Prog.pure ((r.2 + off.toNat) % 2 ^ 64)

/-- The rank of the CTA in its cluster, for `.shared`, and the number of CTAs of the
cluster, for `.shared::cluster`. -/
def place : Space → Prog Eff (Nat × Nat)
  | .shared  => (Sem.sreg .clusterCtarank).bind fun r => Prog.pure (r.toNat, 0)
  | .cluster => (Sem.sreg .clusterNctarank).bind fun n => Prog.pure (0, n.toNat)
  | _        => Prog.pure (0, 0)

/-- Where the conversion has no result: undefined where the section says so, and not
defined for an address beyond the window of `.const` or `.local`. -/
def refuse (f : Form) : Prog Eff Control :=
  if f.back then
    Sem.undefined (.violated "cvta.to: a generic address outside the window of the state space")
  else if f.space == .shared || f.space == .cluster then
    Sem.undefined (.violated "cvta.shared: an address that does not belong to the space")
  else if f.space == .param then
    Sem.undefined (.violated "cvta.param: an address that is not a kernel parameter address")
  else Sem.unsupported "cvta: an address outside the window of the state space"

/-- Whether the address of parameter memory `x` may be converted: for `.param` from a
register, only in the first element of a kernel parameter (`inParam`). -/
def admits (f : Form) (c : Ctx) (x : Nat) : Prog Eff Bool :=
  match f.space, f.src with
  | .param, .reg _ => inParam c.elems x
  | _, _           => Prog.pure true

/-- Convert the address and write it. For `.param` from a register the address of
parameter memory is tested: the source of `cvta.param`, the result of `cvta.to.param`. -/
def exec (f : Form) : Prog Eff Control :=
  (source f).bind fun x => Sem.ctx.bind fun c => (place f.space).bind fun rn =>
    match (if f.back then fromGeneric c.windows f.space rn.1 rn.2 x
           else toGeneric c.windows f.space rn.1 rn.2 x) with
    | some y =>
      (admits f c (if f.back then y else x)).bind fun ok =>
        if ok then (Sem.write .u64 f.dst (BitVec.ofNat 64 y)).bind fun _ => Prog.pure Control.next
        else Sem.unsupported paramReason
    | none   => refuse f

/-! ## Laws

Over well-formed windows (`Windows.wellFormed`), for a CTA of rank `rank` in a cluster of
`n` CTAs. -/

/-- An address that resolves to shared memory is the base of the shared window plus its
offset there, and the offset is inside the window. -/
theorem resolve_shared {w : Windows} {g : Nat} (h : (w.resolve g).1 = .shared) :
    w.shared.base + (w.resolve g).2 = g ∧ (w.resolve g).2 < w.shared.size := by
  unfold Windows.resolve at h ⊢
  cases h1 : w.const.contains g
  · cases h2 : w.local.contains g
    · cases h3 : w.shared.contains g
      · cases h4 : w.param.contains g <;> simp [h1, h2, h3, h4] at h
      · simp only [Window.contains, Bool.and_eq_true, decide_eq_true_eq] at h3
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor <;> omega
    · simp [h1, h2] at h
  · simp [h1] at h

/-- Where `cvta.to` converts to a space other than the shared memory of a cluster, the
generic address is in the window of the space, for the CTA (`isspacep`). -/
theorem inSpace_of_fromGeneric {w : Windows} {s : Space} {rank n g x : Nat}
    (hs : s ≠ .cluster) (h : fromGeneric w s rank n g = some x) :
    w.inSpace s.state g rank = true := by
  have h' : w.toSpace? s.state g rank = some x := by
    cases s <;> first | exact absurd rfl hs | exact h
  rw [← Windows.isSome_toSpace? w s.state g rank, h']; rfl

/-- **`cvta.to.space` after `cvta.space` gives the address back**; for global memory,
where `cvta` is the identity, if the address is not in the window of another space. -/
theorem fromGeneric_toGeneric {w : Windows} {s : Space} {rank n x g : Nat}
    (h : toGeneric w s rank n x = some g) (hg : s ≠ .global ∨ w.inSpace .global x rank = true) :
    fromGeneric w s rank n g = some x := by
  cases s with
  | global =>
    simp only [toGeneric, Option.some.injEq] at h
    subst h
    rcases hg with hg | hg
    · exact absurd rfl hg
    · simp only [fromGeneric, Space.state, Windows.toSpace?, hg, ↓reduceIte, beq_self_eq_true]
  | _ =>
    simp only [toGeneric, Option.bind_eq_some_iff] at h
    obtain ⟨g', _, h⟩ := h
    split at h
    · next he => cases h; simpa using he
    · cases h

/-- **`cvta.space` after `cvta.to.space` gives the generic address back.** -/
theorem toGeneric_fromGeneric {w : Windows} {s : Space} {rank n g x : Nat}
    (h : fromGeneric w s rank n g = some x) : toGeneric w s rank n x = some g := by
  have back : ∀ s', s' ≠ Space.global → (w.generic? s'.state x = some g) →
      fromGeneric w s' rank n g = some x → toGeneric w s' rank n x = some g := by
    intro s' hs hgen hf
    cases s' with
    | global => exact absurd rfl hs
    | _ => simp [toGeneric, hgen, hf]
  cases s with
  | global =>
    simp only [fromGeneric, Space.state, Windows.toSpace?] at h
    by_cases hi : w.inSpace .global g rank = true
    · simp only [hi, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at h
      subst h; rfl
    · simp [hi] at h
  | cluster =>
    simp only [fromGeneric] at h
    split at h
    · next hc =>
      cases h
      have hs : (w.resolve g).1 = .shared := by
        simp only [Windows.inCluster, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
      refine back .cluster (by decide) ?_ (by simp [fromGeneric, hc])
      simp [Space.state, Windows.generic?, Windows.window?, (resolve_shared hs).1]
    · cases h
  | const => exact back .const (by decide) (w.generic?_toSpace? _ _ _ _ h) h
  | «local» => exact back .local (by decide) (w.generic?_toSpace? _ _ _ _ h) h
  | shared => exact back .shared (by decide) (w.generic?_toSpace? _ _ _ _ h) h
  | param => exact back .param (by decide) (w.generic?_toSpace? _ _ _ _ h) h

/-- An address that `cvta.to.space` gives is in the same memory, at the same offset, as
the generic address it was given: an access that names the space finds the bytes the
access without a state space finds (`Windows.route`, `Windows.resolve`). -/
theorem route_fromGeneric {w : Windows} {bits : Nat} (hw : w.wellFormed bits = true)
    {s : Space} {rank n g x : Nat} (h : fromGeneric w s rank n g = some x) :
    w.route s.state x = w.resolve g := by
  cases s with
  | cluster =>
    simp only [fromGeneric] at h
    split at h
    · next hc =>
      cases h
      have hs : (w.resolve g).1 = .shared := by
        simp only [Windows.inCluster, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
      have hlt := (resolve_shared hs).2
      have hsz := (Windows.size_le_of_wellFormed w bits hw).2.2.1
      simp only [Space.state, Windows.route, reduceCtorEq, beq_iff_eq, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact Prod.ext hs.symm rfl
    · cases h
  | _ => exact w.route_toSpace? bits hw _ g x rank h

/-- The access that names the space of the conversion, at the address `cvta.to` gives,
and the access without a state space at the generic address are to the memory of the same
thread: where an access to the shared memory of another CTA is the business of that CTA
(`Interp.home`), only `.shared::cluster` reaches it, and then both do. -/
theorem home_fromGeneric {w : Windows} {bits : Nat} {s : Space} {rank n g x : Nat}
    (hw : w.wellFormed bits = true) (h : fromGeneric w s rank n g = some x)
    {acc acc' : Access} {id : ThreadId} {st : Exec}
    (hwin : st.machine.launch.layout.windows = w) (hrank : rank = st.machine.launch.ctarank id.cta)
    (hacc : acc.space = some s.state) (hcl : acc.cluster = (s == .cluster))
    (hacc' : acc'.space = none) :
    Interp.home acc x id st = Interp.home acc' g id st := by
  have hl : Interp.locate acc x st = Interp.locate acc' g st := by
    simp only [Interp.locate, hacc, hacc', hwin]
    exact route_fromGeneric hw h
  unfold Interp.home
  rw [hl]
  by_cases hc : s = .cluster
  · subst hc; simp [hacc, hcl, hacc']
  · have hi := inSpace_of_fromGeneric hc h
    have hcl' : acc.cluster = false := by rw [hcl]; simpa using hc
    have hn : ¬ ((w.resolve g).1 = .shared ∧
        w.owner (w.resolve g).2 ≠ st.machine.launch.ctarank id.cta) := by
      rintro ⟨hs, ho⟩
      simp only [Windows.inSpace, hs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq, not_true_eq_false, false_or, reduceCtorEq, and_false, or_false] at hi
      exact ho (hrank ▸ hi.2)
    simp only [Interp.locate, hacc, hacc', hcl', hwin, Option.isNone_some, Option.isNone_none]
    split
    · next hcond => simp at hcond
    · split
      · next hcond =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
        exact absurd ⟨hcond.1.2, hcond.2⟩ hn
      · rfl

/-- **A load through the address `cvta.to.space` gives reads what a load through the
generic address reads**: the same bytes of the same memory, or the same failure. The two
accesses differ in the state space they name, and with `.shared::cluster` in that, and
neither is to a variable of its own. -/
theorem load_fromGeneric {w : Windows} {bits : Nat} {s : Space} {rank n g x : Nat}
    (hw : w.wellFormed bits = true) (h : fromGeneric w s rank n g = some x)
    {acc acc' : Access} {d : Decls} {id : ThreadId} {st : Exec} (k : Nat)
    (hwin : st.machine.launch.layout.windows = w) (hrank : rank = st.machine.launch.ctarank id.cta)
    (hacc : acc.space = some s.state) (hcl : acc.cluster = (s == .cluster))
    (hacc' : acc'.space = none) (hv : acc.var = none) (hv' : acc'.var = none) :
    Interp.handle d id (.load acc x k) st = Interp.handle d id (.load acc' g k) st := by
  have hl : Interp.locate acc x st = Interp.locate acc' g st := by
    simp only [Interp.locate, hacc, hacc', hwin]
    exact route_fromGeneric hw h
  have hh := home_fromGeneric hw h hwin hrank hacc hcl hacc'
  have hwi : ∀ sp mem off owner, Interp.within acc id st sp mem off k owner =
      Interp.within acc' id st sp mem off k owner := by
    intro sp mem off owner
    simp only [Interp.within, hv, hv']
  simp only [Interp.handle, hl, hh, hwi]

/-- The same for a store: it changes the same bytes of the same memory, or fails alike. -/
theorem store_fromGeneric {w : Windows} {bits : Nat} {s : Space} {rank n g x : Nat}
    (hw : w.wellFormed bits = true) (h : fromGeneric w s rank n g = some x)
    {acc acc' : Access} {d : Decls} {id : ThreadId} {st : Exec} (k : Nat) (v : BitVec (8 * k))
    (hwin : st.machine.launch.layout.windows = w) (hrank : rank = st.machine.launch.ctarank id.cta)
    (hacc : acc.space = some s.state) (hcl : acc.cluster = (s == .cluster))
    (hacc' : acc'.space = none) (hv : acc.var = none) (hv' : acc'.var = none) :
    Interp.handle d id (.store acc x k v) st = Interp.handle d id (.store acc' g k v) st := by
  have hl : Interp.locate acc x st = Interp.locate acc' g st := by
    simp only [Interp.locate, hacc, hacc', hwin]
    exact route_fromGeneric hw h
  have hh := home_fromGeneric hw h hwin hrank hacc hcl hacc'
  have hwi : ∀ sp mem off owner, Interp.within acc id st sp mem off k owner =
      Interp.within acc' id st sp mem off k owner := by
    intro sp mem off owner
    simp only [Interp.within, hv, hv']
  simp only [Interp.handle, hl, hh, hwi]

end Cvta

end Instructions

end PTX
