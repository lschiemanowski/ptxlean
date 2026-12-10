module

public import PTXLean.Instructions.Common

/-!
# `mov` (9.7.10.3)

**Status: the scalar forms of 9.7.10.3 defined, but the address of an array element; the
vector forms of 6.4.3 and 9.7.10.4 not defined.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `mov.type d, a` for the types of the spec, with `a` a register, a component of a vector register, or a constant of the type; or a special register, or a component of one, with an integer or bit type its type goes with (not `.f32` or `.f64`, and `.pred` only for a predicate register) | the vector forms: `mov.vN.type` (6.4.3), and packing and unpacking (9.7.10.4), with `.b128` |
| `mov.type d, avar` and `mov.type d, avar+imm`, the address of a variable of `.const`, `.global`, `.local`, `.shared` or `.param` plus an integer offset, with `.u64`, `.s64`, `.b64`, and for a space other than global memory also `.u32`, `.s32`, `.b32` | `mov.type d, A[i]`, the address of an array element; the address of a variable with a 16-bit type, and of a `.global` one with a 32-bit type; the address of a variable under 32-bit addressing; at run time, the address of an opaque variable |
| `mov.u64`, `.s64` with the name of a device function or a kernel, which gives its address; the address of a kernel from PTX 3.1 and `sm_35` | `mov.u32`, `.s32`, `.s16` with the name of a function (every type that is neither `.u32`, `.u64` nor signed is invalid) |

**The address of a variable.** "For variables declared in `.const`, `.global`, `.local`,
and `.shared` state spaces, `mov` places the non-generic address of the variable (i.e.,
the address of the variable in its state space) into the destination register"; `d =
&avar+imm`. The address is the one the kernel gives (`Eff.addrOf`): the state space whose
memory holds the variable, and the place in it. So a load or store that names that space
reads and writes the variable through the register (`mov.u64 %r, s; ld.shared.u32 %x,
[%r]`), and the address of a `.global` variable is its generic address too (6.4.1.1).
The offset is added, and the sum is taken modulo the width of an address of the space:
64 bits for global memory, and for the other spaces the width the windows give
(`Windows.spaceBits`, 32 bits on the test device): "truncated if the register width
exceeds the state space address width" (6.4.1). In a wider register it is zero-extended
("Addresses are zero-extended to the specified width as needed"). The sum is an address
of the space whatever it is, also one outside the variable or outside what the space
holds; nothing is claimed of an access through it, which the memory decides. The section
sets no limit on the offset: any integer constant is taken, as `ptxas` takes it (the
signed 32-bit limit of 6.4.1 is that of an address operand in brackets), and the device
adds all 64 bits for global memory and takes the sum modulo `2^32` for the others
(`scripts/probes/mov.py`).

**`.param`.** The address of a kernel parameter is its place in parameter memory, and
`ld.param` reads it there (5.1.6.1). "If the address of a device function parameter is
moved to a register, the parameter will be copied onto the stack and the address will be
in the local state space": the model has a parameter of a device function, and a return
parameter, in local memory, in the frame of the call, and `Eff.addrOf` gives that place;
a store through the address is what `ld.param` reads afterwards, and for a return
parameter what the caller receives, as on the device. A `.param` variable declared in a
body to pass an argument or receive a result: `ptxas` says "Illegal to take address of
parameter", and the rules around calls make such a module invalid
(`Instructions/Calls.lean`); the decoder does not see which kind a `.param` variable is.

**The types.** An address takes an integer or bit type; `ptxas` rejects the others. Of
those, the ones an address of the space fits: 64 bits always, and 32 bits for `.const`,
`.local`, `.shared` and `.param`. The text does not give the width of an address of a
state space (6.4.1 speaks of "the state space address width for the target
architecture"); the model takes it from the windows of the launch (`Windows.spaceBits`),
and the instruction checks the type against it when it runs. On the test device it is
32 bits for these four spaces (`scripts/probes/space-width.ptx`; `scripts/probes/mov.py`:
the 64-bit address is below `2^32`, and `.u32`, `.s32`, `.b32` give the same number), and
`ptxas` takes the 32-bit types for them without a warning. For a `.global` variable the
address has the full address size, 64 bits, and the decoder says not defined of a 32-bit
type (below). A 16-bit type fits no address, and with `.global` a 32-bit type does not:
the spec says what is done to an address wider than the register only for the opposite
case, so these are not defined. `ptxas` takes them, cutting the address (with a warning
"16-bit address ... conflicting with .address_size 64" for a `.global` variable); without
an offset it rejects a 32-bit type with a `.global` variable ("32-Bit ABI ... not supported
on sm_90"), which the decoder cannot tell from an offset of 0 and so also says not
defined. With an element of a `.global` array (`mov.u32 r, g[5]`) the decoder sees the
form, and says invalid as `ptxas` does, on every target it has. Under `.address_size 32` none of these is defined; the test device has no 32-bit
addressing.

**Array elements** (6.4.2, `mov.u32 ptr, A[5]`) are not defined. 6.4.2 says "Arrays of all
types can be declared, and the identifier becomes an address constant in the space where
the array is declared", and "Array elements can be accessed ... by indexing into the array
using square-bracket notation"; an array reserves elements of its declared type (5.4.3),
and a vector variable has an "overall size (vector length times base-type size)" (5.4.2).
So an element of `.shared .v4 .u32 sv[4]` has 16 bytes, and the device steps by 4: `sv[1]`
is 4 bytes after `sv` (`docs/deviations.md`, D24). For `.shared .u32 s2d[4][4]` the device
steps by the base element too (`s2d[1]` is 4 bytes after `s2d`, where a C reading gives a
row of 16); the text does not say how one index applies to two dimensions, so that is an
observation. For an array of scalars of one dimension the device gives the variable plus
the index times the size of the element, with a constant and with a register as index; in
global memory the product is taken modulo `2^32` (an index of -1 in a `.s32` register, or
`2^64 - 1` in a `.u64` one, gives 4 times `2^32 - 1`, cut to 32 bits), which
`scripts/probes/mov.py` records for a later unit.

What is missing to define the arrays of scalars of one dimension: a program sees of a
variable only the bytes of its declared type (`Ctx.elems`), which for `.v4 .u32` is 16
and for a two-dimensional `.u32` array 4, the same as for a scalar `.b128` or `.u32`; so
the program cannot refuse the arrays whose step is not fixed. The declarations are visible
to a check of the whole module (`Instructions.checkModule`, `Instructions/Features.lean`):
a later unit can refuse there `mov` of an element of an array of vectors or of more than
one dimension, and then define the rest with `Ctx.elems` (this unit leaves that file
alone; the unit of `cvta` adds such checks to it).

**Opaque variables** (`.texref`, `.samplerref`, `.surfref`): 5.3 names `mov` as the way to
take a pointer to one, and `ptxas` takes it with `.u64`. The model gives that pointer no
meaning: the decoder cannot see that a variable is opaque, and the instruction refuses
when it runs (`unsupported`; an opaque variable has no bytes, `VarDecl.elemBytes`).

**The vector forms** are not defined, and the decoder says which of them are PTX.

* `mov.vN.type d, a` moves a vector of `N` elements, 2 or 4, to another: each side is a
  vector register of `N` elements, a list of `N` registers in braces, or as source a
  special register that is a vector; the registers fit the type. The form is in the spec
  only as an example (6.4.3). `ptxas` also takes one value as the source and a type that
  does not fit the registers; the decoder does not.
* `mov.type d, a` with a bit type packs a vector into one value or unpacks one value into
  a vector: one side is a vector of two or four elements that together are as wide as the
  type, the other one register or constant of the type. In a destination list the bit
  bucket can stand for an element, though not for all. The registers of a list have types
  that go together two by two, as in a vector load. `ptxas` also takes a list of one
  element, a special register in a destination list and an address as the value; the
  decoder does not.

A label is not an operand of `mov` (6.4.4).

**The address of a function** is the one the launch gives the function (`Ctx.funcs`); it
is what an indirect call looks up (`Instructions/Call.lean`). "When moving address of a
kernel or a device function, only `.u32` or `.u64` instruction types are allowed. However,
if a signed type is used, it is not treated as a compilation error. The compiler issues a
warning in this case." So `.u64` and `.s64` are defined; `ptxas` warns of `.s64`
("Unexpected instruction types specified for 'mov instruction with function address
operand'"). `.u32`, and the signed types `.s32` and `.s16`, are PTX and not defined: under
`.address_size 64` the section lists the form, and the model does not define the address
of a function in a type narrower than the addresses of the module (a program cannot rely
on where the launch puts a function, and an indirect `call` takes a 64-bit register; on
the test device the addresses of functions fit 32 bits and `.u32` gives the same number
as `.u64`, `scripts/probes/mov.py`, an observation); under `.address_size 32` the model
defines no 32-bit addressing, as for `ld`, `st` and `cvta`. Every other type (`.b16`,
`.b32`, `.b64`, `.u16`, `.f32`, `.f64`, `.pred`) is not PTX, though `ptxas` takes them all
(`.b32` and `.b64` without a warning, the others with the warning above): STRICTER in
`scripts/probes/instructions.sh` and `units/9.7.10.3.marks`.

"Taking the address of kernel entry functions requires PTX ISA version 3.1 or later" and
"sm_35 or higher": a `mov` of the name of a kernel uses the feature `kernelFeature`. The
decoder sees only the index of a function and not whether it is a kernel, so the check of
the module adds the feature (`Instructions.checkModule`). The `ptxas` at hand has no
target below `sm_75` and no version below 6.3 with its targets, so the bound is from the
text only; `scripts/probes/gating.py` has the case where `ptxas` can say something.

**A special register** is read with a type its declared type goes with (5.2.1), and not
with `.f32` or `.f64`: `ptxas` takes `mov.b32 f, %envreg0` and rejects `mov.f32 f,
%envreg0`, for every special register (`Fit.acceptsSreg`; `mov-f32-special-register`).
So with the integer and bit types of its size, `.pred` for `%is_explicit_cluster`, and
the narrower type a register had in early versions of PTX (`Fit.legacy`; chapter 10).

Follows `ptxas` where it is narrower than the text of the spec: the bit bucket is not a
destination; a `.param` variable declared in a body has no address.

Where `ptxas` takes more than the spec, the decoder follows the spec and says invalid
(the cases marked STRICTER in `scripts/probes/instructions.sh`, and the marks of the sweep
in `units/9.7.10.3.marks`): among them the complement of a predicate as the source, a
single-precision constant (`0f`) with `.f64`, `.b128` with the address of a variable or a
function, and a name in a list of a vector form.

Not defined because the device does not do what the spec says
(`docs/deviations.md`, D1): a `mov` under a guard whose destination is a component of a
vector register.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Mov.lean`, and the sweep of the gate); the program
against an RTX 5090 on random programs (`lake exe instrfuzz`), which take the addresses of
the four arrays with `mov`, with and without an offset, with 64-bit types and for the
spaces other than global memory with 32-bit ones, under guards, and load and store
through them (`genMovAddr`); and `scripts/probes/mov.py` for what random programs do not
reach: the kernel parameter, offsets beyond 32 bits and negative ones, the three forms
compiled kernels use, and the parameters of a device function. Its kernels named `model:`
are run by the model in `Tests/Instructions/Mov.lean`, where the model also gives for each
space with a window that `cvta.space` of the address is `cvta.space` of the variable. From the spec only: the forms
under `.address_size 32` (not defined), the address of a variable in a CTA of a cluster
other than rank 0, and the version and target the address of a kernel needs.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Mov

/-- `mov.t dst, src` -/
structure Form where
  t   : DataType
  dst : LAtom
  src : LAtom
deriving DecidableEq, Repr

/-- The types of `mov.type d, a`. -/
def types : List DataType :=
  [.pred, .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64]

/-- The types of the forms that pack and unpack a vector (9.7.10.4). -/
def packTypes : List DataType := [.b16, .b32, .b64, .b128]

/-- The vector sizes of `mov.vN.type`. `ptxas` does not know `.v3` here. -/
def vectorSizes : List (String × Nat) := [("v2", 2), ("v4", 4)]

/-- The types with which the address of a function is defined: "when moving address of a
kernel or a device function, only `.u32` or `.u64` instruction types are allowed. However,
if a signed type is used, it is not treated as a compilation error" (9.7.10.3); of those,
the ones of 64 bits, the width of an address under `.address_size 64`. `.s64` is allowed
with a warning by the text, and `ptxas` prints one ("Unexpected instruction types
specified for 'mov instruction with function address operand'"). `.u32`, `.s32` and
`.s16` are PTX and not defined; every other type is not PTX, though `ptxas` takes them all
(`.b32` and `.b64` without a warning). -/
def addrTypes : List DataType := [.u64, .s64]

/-- The types with which the address of a variable is defined: the integer and bit types
of 32 and 64 bits. An address of a state space other than global memory is 32 bits wide on
the test device (`Windows.spaceBits`), a global one 64 bits; a 16-bit type fits neither,
and what is left of an address in it the spec does not say. -/
def varTypes : List DataType := [.b32, .b64, .u32, .u64, .s32, .s64]

/-- The operands of the form can be read and written with its type. A function as source
is read as its address, and so is a variable with an integer offset. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst &&
    match f.src with
    | .func _    => addrTypes.contains f.t
    | .var _ off => varTypes.contains f.t && off.int?.isSome
    | a          => Sem.canRead f.t a .legacy

/-- The type of a register or of a component of a vector register. -/
def regType : LAtom → Option DataType
  | .reg r _ => some r.type.base
  | _        => none

/-- The registers of a list have types that go together two by two (5.2.1), as in a vector
load: `.u32` with `.s32` or `.b32`, and not `.u32` with `.f32`. -/
def similar (as : List LAtom) : Bool :=
  (as.filterMap regType).all fun a => (as.filterMap regType).all a.compatible

/-- A vector operand: a whole vector register, a special register that is a vector, or a
list in braces. -/
def isVecOperand : LOperand → Bool
  | .atom a   => isVector a
  | .braces _ => true
  | _         => false

/-- How many elements a vector operand has. -/
def count : LOperand → Nat
  | .atom (.reg r none)  => r.type.len
  | .atom (.sreg r none) => r.type.len
  | .braces as           => as.length
  | _                    => 0

/-- A vector of `n` elements that can be read with type `t`: a vector register, a special
register that is a vector, or a list of registers and constants. -/
def vecSource (t : DataType) (n : Nat) (fit : Fit) : LOperand → Bool
  | .atom (.reg r none)  => r.type.len == n && Fit.exact.accepts t r.type.base
  | .atom (.sreg r none) => r.type.len == n && fit.acceptsSreg t r
  | .braces as           => as.length == n && as.all (Sem.canRead t · fit) && similar as
  | _                    => false

/-- A vector of `n` elements that can be written with type `t`: a vector register, or a
list of registers, in which the bit bucket can stand for an element, though not for all
("provided that at least one element is a scalar register", 9.7.10.4). -/
def vecDest (t : DataType) (n : Nat) : LOperand → Bool
  | .atom (.reg r none) => r.type.len == n && Fit.exact.accepts t r.type.base
  | .braces as          =>
    as.length == n && !as.all (· == .bucket) && similar as &&
      as.all fun a => a == .bucket || (isRegister a && Sem.canWrite t a)
  | _                   => false

/-- The vector operand has two or four elements that together are as wide as the type:
"both the overall size of the vector and the size of the scalar must match the size of the
instruction type" (9.7.10.4). The elements are taken as bits. -/
def packs (t : DataType) (source : Bool) (o : LOperand) : Bool :=
  let n := count o
  let e := DataType.scalar (.bits (t.width / n))
  (n == 2 || n == 4) && t.width / n ≥ 8 &&
    (if source then vecSource e n .exact o else vecDest e n o)

/-- An index of an array element: "a constant integer, a register variable, or a simple
register with constant offset expression" (6.4.2). -/
def isIndex : LAtom → Bool
  | .imm c      => c.int?.isSome
  | .reg r none => r.type.len == 1 && (r.type.base.elem.isInt || r.type.base.elem.isBits)
  | .regOff r c =>
    r.type.len == 1 && (r.type.base.elem.isInt || r.type.base.elem.isBits) && c.int?.isSome
  | _           => false

/-- The state spaces whose variables have an address that `mov` takes: "variable with
optional offset in an addressable memory space" (9.7.10.3), `.const`, `.global`, `.local`,
`.shared`, and `.param` (5.1.6). -/
def addressable : List StateSpace := [.const, .global, .local, .shared, .param]

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  let sizes := i.mods.filterMap (vectorSizes.lookup ·)
  match i.mods.filter (fun m => (vectorSizes.lookup m).isNone), i.operands with
  | [name], [d, s] =>
    match DataType.ofName? name with
    | none   => invalid "mov: not a type"
    | some t =>
      match sizes with
      | _ :: _ :: _ => invalid "mov: more than one vector size"
      | [n] =>
        -- `mov.vN.type`, a vector to a vector (6.4.3). `ptxas` also takes one value as
        -- the source, which the spec does not have.
        if !types.contains t || t == .pred then
          invalid "mov: a type that does not go with a vector"
        else if vecDest t n d && vecSource t n .legacy s then unsupported "mov: the vector forms"
        else invalid "mov: two vectors of that many elements of the type are expected"
      | [] =>
        if isVecOperand d || isVecOperand s then
          -- Packing and unpacking (9.7.10.4): a vector on one side, one value on the other.
          if !packTypes.contains t then
            invalid "mov: a vector operand with a type that does not pack"
          else
            match d, s with
            | .atom dst, s =>
              if isVecOperand (.atom dst) then
                match s with
                | .atom src =>
                  if !(isValue src && Sem.canRead t src) then
                    invalid "mov: the source does not fit the type"
                  else if !packs t false d then
                    invalid "mov: the vector is not as wide as the type"
                  else unsupported "mov: the vector forms"
                | _ => invalid "mov: a vector on both sides"
              else if !(isRegister dst && Sem.canWrite t dst) then
                invalid "mov: the destination does not fit the type"
              else if !packs t true s then invalid "mov: the vector is not as wide as the type"
              else unsupported "mov: the vector forms"
            | d, .atom src =>
              if !(isValue src && Sem.canRead t src) then
                invalid "mov: the source does not fit the type"
              else if !packs t false d then invalid "mov: the vector is not as wide as the type"
              else unsupported "mov: the vector forms"
            | _, _ => invalid "mov: a vector on both sides"
        else
          match d, s with
          | .atom dst, .atom src =>
            if !(isRegister dst && Sem.canWrite t dst) then
              invalid "mov: the destination does not fit the type"
            else if t == .b128 then
              if Sem.canRead t src then unsupported "mov.b128"
              else invalid "mov: the source does not fit the type"
            else if !types.contains t then invalid "mov: a type the instruction does not have"
            else
              match src with
              | .func _ =>
                -- "When moving address of a kernel or a device function, only `.u32` or
                -- `.u64` instruction types are allowed. However, if a signed type is used,
                -- it is not treated as a compilation error."
                if !(t == .u32 || t == .u64 || t.elem.isSignedInt) then
                  invalid "mov: the address of a function takes .u32 or .u64, or a signed type"
                else if !addrTypes.contains t then
                  if cfg.addressSize == .a64 then
                    unsupported "mov: the address of a function in a type narrower than the addresses of the module: the section lists the form, and the model does not define it"
                  else unsupported "mov: the address of a function under 32-bit addressing"
                else if i.guarded && !Sem.guardSafe dst then
                  unsupported "mov: a guarded write to a component of a vector register"
                else .ok ⟨t, dst, src⟩
              | .var v off =>
                -- `ptxas` takes an integer or bit type for an address, and no other.
                if !(t.elem.isInt || t.elem.isBits) then
                  invalid "mov: an address with a type that is not an integer or bit type"
                else if off.int?.isNone then invalid "mov: an offset that is not an integer"
                else if !addressable.contains v.space then
                  invalid "mov: a variable of a state space that is not addressable"
                else if cfg.addressSize != .a64 then
                  unsupported "mov: the address of a variable under 32-bit addressing"
                else if t.width < 32 then
                  unsupported "mov: the address of a variable with a 16-bit type, which an address does not fit"
                else if v.space == .global && t.width < 64 then
                  unsupported "mov: the address of a .global variable with a 32-bit type, which the address does not fit"
                else if i.guarded && !Sem.guardSafe dst then
                  unsupported "mov: a guarded write to a component of a vector register"
                else .ok ⟨t, dst, src⟩
              -- "Labels and function names can be used only in `bra`/`brx.idx` and `call`
              -- instructions respectively" (6.4.4).
              | .label _ => invalid "mov: a label is not an operand of mov"
              -- `ptxas` takes `mov.pred p, !q`; the syntax of the spec has `!` only on the
              -- third source of `set` and `setp`.
              | .notReg _ => invalid "mov: the complement of a predicate is not an operand of mov"
              | _ =>
                if !Sem.canRead t src .legacy then invalid "mov: the source does not fit the type"
                else if i.guarded && !Sem.guardSafe dst then
                  unsupported "mov: a guarded write to a component of a vector register"
                else .ok ⟨t, dst, src⟩
          | .atom dst, .index (.var v off) idx =>
            -- The address of an array element (6.4.2; "`mov.u32 ptr, A[5]`").
            if !(isRegister dst && Sem.canWrite t dst) then
              invalid "mov: the destination does not fit the type"
            else if !(types.contains t && (t.elem.isInt || t.elem.isBits)) then
              invalid "mov: an address with a type that is not an integer or bit type"
            else if !(off == .s64 0 && isIndex idx) then
              invalid "mov: the index of an array element is an integer or a register"
            else if !addressable.contains v.space then
              invalid "mov: a variable of a state space that is not addressable"
            -- `ptxas` rejects a 32-bit type with an element of a `.global` array under
            -- `.address_size 64`, on every target it has: "Program uses 32-bit address
            -- ... which is conflicting with .address_size 64", then "32-Bit ABI ... is not
            -- supported on sm_90 or higher architectures" (below `sm_90`: "32-Bit
            -- compilation is no longer supported"). Without an index (`g`, which the
            -- decoder cannot tell from `g+0`) the form stays not defined.
            else if v.space == .global && t.width == 32 && cfg.addressSize == .a64 then
              invalid "mov: a 32-bit address of an element of a .global array under .address_size 64 (ptxas: \"Program uses 32-bit address ... conflicting with .address_size 64\")"
            else
              unsupported "mov: the address of an array element: the core does not say whether the variable is a vector or has more than one dimension"
          | _, _ => invalid "mov: each operand is a register or a value"
  | _, _ => invalid "mov: one type and two operands, each a register or a value, are expected"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

/-- The feature of the address of a kernel: "Taking the address of kernel entry functions
requires PTX ISA version 3.1 or later" and "requires `sm_35` or higher". A form does not
know whether a function is a kernel; the check of the module asks for it
(`Instructions.checkModule`). -/
def kernelFeature : Feature := ⟨"mov of the address of a kernel"⟩

/-- What the form needs to be available: its type. -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The width of an address of a state space: global memory has the full address size,
which the decoder asks to be 64 bits; the other spaces have the width of the windows
(`Windows.spaceBits`, 32 bits on the test device). -/
def spaceWidth (w : Windows) (sp : StateSpace) : Nat := if sp == .global then 64 else w.spaceBits

/-- **The address of a variable plus an offset**, as `mov` of type `t` gives it: the
address of the variable in the state space whose memory holds it (`Eff.addrOf`; for a
parameter of a device function that is local memory, "the parameter will be copied onto
the stack and the address will be in the local state space"), plus the offset, modulo the
width of an address of that space, and zero-extended to the type (6.4.1). The sum is an
address of the space whatever it is; nothing is claimed about an access through it, which
the memory decides. Not defined: the address of an opaque variable (`.texref`,
`.samplerref`, `.surfref`), which the model gives no meaning, and an address wider than
the type. -/
def varAddress (t : DataType) (v : VarRef) (off : BitVec 64) : Prog Eff (BitVec t.width) :=
  Sem.ctx.bind fun ctx =>
    -- An opaque variable has no element of a data type, so no bytes (`VarDecl.elemBytes`).
    if ctx.elems.lookup v == some 0 then
      Sem.unsupported "mov: the address of an opaque variable (.texref, .samplerref, .surfref)"
    else
      (Sem.addrOf v).bind fun r =>
        if t.width < spaceWidth ctx.windows r.1 then
          Sem.unsupported "mov: an address of a state space that is wider than the type"
        else Prog.pure (BitVec.ofNat _ ((r.2 + off.toNat) % 2 ^ spaceWidth ctx.windows r.1))

/-- The offset of a variable operand, as 64 bits. -/
def offsetBits (c : Const) : BitVec 64 := (c.int?.map (·.1)).getD 0

/-- The value of the source: what the operand reads as, for a function its address, and
for a variable its address plus the offset. -/
def source (f : Form) : Prog Eff (BitVec f.t.width) :=
  match f.src with
  | .func fn => do
    let ctx ← Sem.ctx
    match ctx.funcs[fn]? with
    | some a => pure (BitVec.ofNat _ a)
    | none   => Sem.unsupported "the address of a function the launch does not place"
  | .var v off => varAddress f.t v (offsetBits off)
  | a => Sem.read f.t a .legacy

/-- Move the value, and with it the exact value the source holds besides its bits, if it
holds one: the product of a multiplication without a rounding modifier, which a later
addition may be fused with (`Instructions/Floats.lean`). `ptxas` follows a product through
a `mov`, also through one of a bit type. -/
def exec (f : Form) : Prog Eff Control :=
  (source f).bind fun v => (Sem.exactAt f.src).bind fun e =>
    (Sem.write f.t f.dst v).bind fun _ => (Sem.keep f.dst e).bind fun _ =>
      Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-- The source of a form whose operand reads as `x` is `x`. -/
theorem behaves_source {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (hr : Interp.Reads d id f.t f.src s x .legacy) :
    Interp.Behaves d id (source f) s (.ok (x, s)) := by
  have hrun : Interp.run d id (Sem.read f.t f.src .legacy) s = .ok (x, s) := hr
  have hs : source f = Sem.read f.t f.src .legacy := by
    unfold source
    split
    · next fn h =>
      rw [h] at hrun
      unfold Sem.read Sem.unsupported at hrun
      rw [Interp.run_fail] at hrun
      cases hrun
    · next v off h =>
      rw [h] at hrun
      unfold Sem.read Sem.unsupported at hrun
      rw [Interp.run_fail] at hrun
      cases hrun
    · rfl
  rw [hs]
  exact hr.behaves

/-- The source of a form that names a function is the address the launch gives it. -/
theorem behaves_source_func {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {fn a : Nat}
    (hsrc : f.src = .func fn) (ha : s.machine.launch.layout.funcs[fn]? = some a) :
    Interp.Behaves d id (source f) s (.ok (BitVec.ofNat _ a, s)) := by
  unfold source
  rw [hsrc]
  show Interp.Behaves d id (Sem.ctx.bind fun ctx =>
    match ctx.funcs[fn]? with
    | some a => Prog.pure (BitVec.ofNat f.t.width a)
    | none   => Sem.unsupported "the address of a function the launch does not place") s _
  rw [Interp.behaves_ctx_bind]
  simp only [ha]
  exact Interp.behaves_pure _ _

/-- **What `mov` does.** If the source reads as `x` and holds `e` besides its bits, and
the destination can be written, the program has one behaviour: the destination is set to
`x` and holds `e`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec_exact {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.t.width} {e : Option Exact}
    (hr : Interp.Reads d id f.t f.src s x .legacy) (he : Interp.Holds d id f.src s e)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.keepIn id f.dst e (Interp.setDest id f.t f.dst x s))) := by
  unfold exec
  rw [Interp.behaves_bind_of_ok (behaves_source f hr), he.behaves_bind, hw.behaves_bind,
    (hw.keeps _).behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `mov` does, for a source that holds no exact value.** If the source reads as
`x` and the destination can be written, the program has one behaviour: the destination is
set to `x`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (hr : Interp.Reads d id f.t f.src s x .legacy) (he : Interp.Holds d id f.src s none)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst x s)) := by
  have := behaves_exec_exact f hr he hw
  rwa [Interp.keepIn_none] at this

/-- **What `mov` of a function name does**: the destination is set to the address of the
function. -/
theorem behaves_exec_func {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {fn a : Nat}
    (hsrc : f.src = .func fn) (ha : s.machine.launch.layout.funcs[fn]? = some a)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ a) s)) := by
  have he : Interp.Holds d id f.src s none := by rw [hsrc]; rfl
  unfold exec
  rw [Interp.behaves_bind_of_ok (behaves_source_func f hsrc ha), he.behaves_bind,
    hw.behaves_bind, (hw.keeps _).behaves_bind, Interp.keepIn_none]
  exact Interp.behaves_pure _ _

/-- The address of a variable that has a place, for a type its state space's addresses fit,
and not of an opaque variable: the place plus the offset, modulo the width of the space. -/
theorem behaves_varAddress {d : Decls} {id : ThreadId} {s : Exec} (t : DataType) (v : VarRef)
    (off : BitVec 64) {th : Thread} {sp : StateSpace} {a : Nat}
    (hv : d.hasVar v = true) (ht : Interp.thread id s = .ok th)
    (ha : s.machine.addr? id v = some (sp, a)) (he : (d.elems.lookup v == some 0) = false)
    (hw : spaceWidth s.machine.launch.layout.windows sp ≤ t.width) :
    Interp.Behaves d id (varAddress t v off) s
      (.ok (BitVec.ofNat _ ((a + off.toNat) % 2 ^ spaceWidth s.machine.launch.layout.windows sp),
        s)) := by
  unfold varAddress
  rw [Interp.behaves_ctx_bind]
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  rw [Interp.behaves_bind_of_ok
    ⟨Interp.admitted_addrOf v s, by rw [Interp.run_addrOf v hv ht, ha]; rfl⟩]
  simp only [show ¬ (t.width < spaceWidth s.machine.launch.layout.windows sp) from
    Nat.not_lt.mpr hw, ↓reduceIte]
  exact Interp.behaves_pure _ _

/-- **What `mov` of a variable does**: the destination is set to the address of the
variable plus the offset, modulo the width of an address of its state space. -/
theorem behaves_exec_var {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {v : VarRef}
    {off : Const} {th : Thread} {sp : StateSpace} {a : Nat}
    (hsrc : f.src = .var v off) (hv : d.hasVar v = true) (ht : Interp.thread id s = .ok th)
    (ha : s.machine.addr? id v = some (sp, a)) (he : (d.elems.lookup v == some 0) = false)
    (hwidth : spaceWidth s.machine.launch.layout.windows sp ≤ f.t.width)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst
        (BitVec.ofNat _ ((a + (offsetBits off).toNat) %
          2 ^ spaceWidth s.machine.launch.layout.windows sp)) s)) := by
  have he' : Interp.Holds d id f.src s none := by rw [hsrc]; rfl
  have hs : source f = varAddress f.t v (offsetBits off) := by unfold source; rw [hsrc]
  unfold exec
  rw [hs, Interp.behaves_bind_of_ok (behaves_varAddress f.t v _ hv ht ha he hwidth),
    he'.behaves_bind, hw.behaves_bind, (hw.keeps _).behaves_bind, Interp.keepIn_none]
  exact Interp.behaves_pure _ _

end Mov

end Instructions

end PTX
