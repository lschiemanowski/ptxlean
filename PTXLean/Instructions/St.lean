module

public import PTXLean.Instructions.Address

/-!
# `st` (9.7.10.11)

**Status: defined in part.** The pilot defined the plain stores; unit 9.7.10.11 added an
address register of 32 bits (`Instructions/Address.lean`) and the manifest.

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `st{.weak}{.ss}.type [a], b` for the fifteen types of the spec, in `.global`, `.local`, `.shared`, `.shared::cta` and `.shared::cluster` space or with a generic address; `st.param` to a `.param` variable of the function, which passes an argument to a call or sets a return value (7.1; where it may stand is a rule on the module, `Instructions/Calls.lean`); `a` a variable, or a register of 64 or 32 bits, a 32-bit one extended with zeros, with an optional offset; `b` a register, a component of a vector register, or a constant; the same with `.v2` or `.v4` for a vector of at most 128 bits, but not with `.shared::cluster`, `b` a vector register or a list in braces of registers and components | the synchronizations `.volatile`, `.relaxed`, `.release` and `.mmio`, with their scopes; the cache operators, the eviction priorities, `.L2::cache_hint` and a cache policy (a 64-bit register, a component of a vector register of 64-bit integers or bits, or an integer); the stores of 256 bits (`.v8` with a 32-bit type, `.v4` with a 64-bit type); a vector with `.shared::cluster`; `.param::func`; `st.param` through a register, and `st.param` from a register wider than the type (D6); a vector of an integer or floating-point type from a wider register of a bit type (D8); an address register of 16 or 8 bits (D31); a constant address, an array element (`Instructions/Address.lean`); 32-bit addressing |

**An address register of less than 64 bits** (6.4.1). A register of 32 bits is defined, as
for `ld`: its value is extended with zeros, the offset is added, and the space the
instruction names cuts the sum to the width of an address of the space (`Addr.eval`,
`Windows.route`); `st` asks for it with `Parsed.getNarrow`. Follows `ptxas` where it is
narrower than the text: a register of 32 bits with `.global` or with a generic address is
invalid under 64-bit addressing ("Program uses 32-bit address ... which is conflicting
with .address_size 64"). `st.param` through a narrow register is not defined, as through a
64-bit one.

Not defined because the device does not do what the text says (`docs/deviations.md`,
D31): a register of 16 or 8 bits, in every state space. With `ptxas -O0` the address is
the whole hardware register, which keeps the bits that a `cvt` to the narrow type cut off
(`cvt.u16.u32` of `0x10408` holds `0x408`, and a store through it goes to `0x10408`), and of
an 8-bit register the offset is cut to its low 8 bits (`[%c+1024]` is `[%c]`). Whether the
hardware register holds more than the narrow value depends on how it was written, which
the store does not see; so no such register is defined (`Parsed.getNarrow` refuses it, for
`ld` as for `st`). `ptxas` takes them everywhere, also with `.global` and a generic
address.

Checked on an RTX 5090 (`scripts/probes/st-addr.py`; the kernels named `model:` run in the
model too, in `Tests/Instructions/StAddr.lean`): `.shared`, `.shared::cta`,
`.shared::cluster` (a launch without a cluster) and `.local`, each with a `.u32`, a `.s32`
and a `.b32` register, through `[r+16]`, `[r+-4]`, `[r]` and with a sum that carries out of
32 bits, the 8 bytes before and after each store read back (a sentinel or another checked
store); in `.shared` and `.local`, an offset with bits above 8 and above 16 set, and 32-bit
registers that a wider operation wrote (`cvt.u32.u64` of a value with high bits, an
`add.u32` that wraps, a `shl.b32` that shifts a set bit out): neither fault of D31 applies
to a register of 32 bits, which is a whole machine register; `st.shared.v4.u32` of a list
and of a vector register, `st.shared.v2.u64` and `st.local.v2.u32` through a 32-bit
register; the lines `nvcc` writes for a `.shared`
array, `mov.b32 %r19, s`, arithmetic, `st.shared.b32 [%r20], %r21`, `ld.shared.b32 %r22,
[%r20]`, read back through the 64-bit address of `s`; and a guard that holds and one that
does not. Of 16 and 8 bits, on the device only: where the register holds nothing above its
value, stores land at the value extended with zeros (a `.u16` and a `.s16` register in
`.shared`, the latter with its top bit set; `st.shared.v2.u32`; a `.u16` register in `.local`
with a sum that carries out of 16 bits); and the three cases of D31. The random programs
store through `%maw`, filled by `mov` of a 32-bit type or by `cvt.u32.u64`, to `.shared` and
`.local`, scalar and vector, at times under a guard (`genStAddr32`). Not run on the device:
`.shared::cluster` through a 32-bit register into the shared memory of another CTA.

**A constant as the source.** The Notes say "Operand b must be in the .reg state space";
the examples of 11.3.2 store constants as the scalar source ("`st.param.u32 [N], 2;`",
"`st.param.b32 [numbers + 0], 5;`"), `ptxas` takes them and the device stores them. The
spec is not one thing here, and the model takes a constant as the scalar source, as the
examples have it (`docs/deviations.md`, "Where the spec contradicts itself"). That is the
boundary: the elements of a source list are registers ("a brace-enclosed list of similarly
typed scalars", 6.4.3; no example has a constant in a list), and a constant there is
`invalid` (`ptxas` takes it). A special register is in `.sreg`, not `.reg`, and no example
speaks for it: it is `invalid` as the source, as a scalar (where `ptxas` rejects it too)
and in a list (where `ptxas` takes it).

The source register may be wider than the type: its low bits are stored (9.4.1,
Table 28).

Where the bytes go is the kernel's to say (`Eff.store`). A store that faults is undefined
behaviour: bytes that are not allocated or are read-only, as constant memory and the
kernel parameters are, or an address that is not a multiple of the size (6.4.1).

**`.shared::cluster` and the name of a variable** (`docs/deviations.md`, D29). An address
formed from the name of a variable is in the CTA's own shared memory; where the sum leaves
it (`[s+16777216]` towards the next CTA of the cluster) the store is not defined at run
time (`ownSlice`): on the device the launch fails, where a register with the same address
writes the other CTA's variable (`scripts/probes/st-cluster-named.py`).

**Vector stores** (`VecForm`, `execVec`), as the vector loads (`Instructions/Ld.lean`).
`st.v4.u32 [a], b` stores four values of type `.u32` in the sixteen bytes at `a`, the
first at the lowest address: the components of a vector register, or the items of a list
`{b0, b1, b2, b3}`, each a register or a component (6.4.3). Of each source the
low bits are stored, as in a scalar store. It is one access to all the bytes
(`Sem.storeVec`): the address is a multiple of the size of the whole vector (5.4.2), and
the bytes lie in one region of memory. The same register can be a source twice.

Stricter than `ptxas` for a vector, as for `ld`: a list in which each register goes with
the next one, where here every two go together; `.v8` with a type of 8 or 16 bits, which
`ptxas` takes with `.global`, `.shared`, `.local` and a generic address (the ones tried),
where the section has the types of 32 bits and global memory; and a type for a register that a scalar store refuses with it
(`st.v2.f32` from `.u32` registers). Stricter for the qualifiers: `ptxas` takes an L2
eviction priority together with a cache operator on a store of 256 bits
(`st.global.L2::evict_last.wb.v8.u32`), where the syntax has the cache operator on one line
and the eviction priorities on another; the qualifiers in an order the section does not show,
which `ptxas` takes in any order. The section shows that of its syntax lines (the
synchronization and its scope, the state space, the cache operator, the eviction
priorities, the cache hint, the vector size, the type) and, in its examples, the state
space first before a synchronization other than `.weak` (`st.global.relaxed.sys.u32`,
`st.shared.release.cta.u32`, `st.local.volatile.u32`), `.mmio` after `.release`
(`st.global.release.mmio.sys.u32`); the decoder takes these (`Quals.inOrder`) and refuses
the rest (`st.u32.global`, `st.relaxed.global.gpu.u32`, `st.global.weak.u32`), and the L2
eviction priority before the L1 one, which the syntax of `st` and its examples do not show
(the example with that order is of `ld`); and, without a state space, a qualifier for
global memory (`.mmio`, an eviction priority, a store of 256 bits) or `.release` (global or
shared memory) with the name of a variable of another space (`st.release.gpu.u32 [l]` of a
`.local` `l`) (`Quals.genericTo`; `ptxas` takes `st.v8.u32 [s]` of a
`.shared` `s`, and fails with an internal error on `.L2::cache_hint` there). Stricter for the source: `ptxas` takes the name of
a function, of the kernel, and of a variable with an offset ("Operand b must be in the .reg
state space"), and a single-precision constant (`0f`) for `.f64`, which keeps its 32-bit
value (4.5.2) and does not fit the type; a special register or a constant in a list
(above); and, with an L2 eviction priority, a register wider than the type among the
sources, where
the section asks for "vector of 8 registers with type specified with .type" (or of 4)
(`units/9.7.10.11.marks`, `scripts/probes/instructions.sh`).

Not defined, where `ptxas` rejects for a reason the decoder does not see: `st.param` and
`.param::func` through a register in a kernel (`ptxas` fails, and takes both in a device
function), a store to a kernel parameter (which the rule on where `st.param` stands refuses,
`Instructions/Calls.lean`).

Not defined because the device does not do what the spec says
(`docs/deviations.md`, D8): a vector store of an integer or floating-point type from a
register of a bit type that is wider than the type. The spec cuts the source to the size
of the type. The device converts it instead, from what the assembler takes the register
to hold: `st.v2.u8` from a `.b32` register that a floating-point instruction wrote stores
the number limited to a byte, `st.v2.f32` from a `.b64` register that an integer
instruction wrote stores the integer as a single. What a register of a bit type holds is
not a property of the store, so no such store is defined. A register of an integer type
is cut as the spec says, and so is every source of a store of a bit type.

Not defined because the toolchain does not do what the spec says (`docs/deviations.md`,
D6): `st.param` with a source register wider than the type. The spec says the low bits
are stored. With CUDA 13.2, if the assembler knows the register to hold a floating-point
constant, the device stores the number converted to the type: 3.0 in a `.b64` register
arrives as the integer 3 through `st.param.u32`
(`scripts/probes/param-store.ptx`). A store to other memory, and a store of the same
width, are not affected.

Follows `ptxas` where it is narrower than the text of the spec: a component of a vector
register is not the address register (6.4.3 lets a component stand for a scalar; `ptxas`:
"Parsing error near '.x': syntax error", `st-shared-component-address`); an instruction
without a state space does not take a `.const` variable, as the
one with `.const` does not exist ("stores to const memory are illegal").

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/St.lean`, and the sweep of 9.7.10.11 with its marks,
`units/9.7.10.11.marks`); the program against an RTX 5090 on random programs (`lake exe
instrfuzz`: `genSt`, `genStVec`, `genMovAddr`, `genStAddr32`); for vector stores, the low
bits of each element, constants, components and 128-bit registers in a list, a register
twice, a false guard, and the fault on an address that is not a multiple of the whole size
(`scripts/probes/vector-store.ptx`, `vector-store-misaligned.ptx`); for a narrow address
register, `scripts/probes/st-addr.py` (above).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace St

/-- `st.space.t [addr], src`; without `space` the address is generic. -/
structure Form where
  space : Option StateSpace
  t     : DataType
  addr  : Addr
  src   : LAtom
  /-- What the way the instruction is written needs to be available, beyond its type. -/
  needs : List Feature
deriving DecidableEq, Repr

/-- The source can be read with the type, and the address computed. -/
def Form.typed (f : Form) : Bool := Sem.canRead f.t f.src .wide && f.addr.typed

/-- The source is a register, or a component of one, that has more bits than the type. -/
def wider (t : DataType) : LAtom → Bool
  | .reg r _ => decide (t.width < r.type.base.width)
  | _        => false

/-- `st.space.vN.t [addr], srcs`: a vector of as many values of type `t` as there are
sources. -/
structure VecForm where
  space : Option StateSpace
  /-- The type of one element. -/
  t     : DataType
  addr  : Addr
  /-- What the elements are, the one for the lowest address first: the components of a
  vector register, or the items of a list in braces. -/
  srcs  : List LAtom
  needs : List Feature
deriving DecidableEq, Repr

/-- Every source can be read with the type, and the address computed. -/
def VecForm.typed (f : VecForm) : Bool :=
  f.srcs.all (Sem.canRead f.t · .wide) && f.addr.typed

/-- The type of a scalar register or of a component of a vector register. -/
def regType : LAtom → Option DataType
  | .reg r _ => some r.type.base
  | _        => none

/-- Whether an item of a list is of a floating-point kind or of an integer kind: a
register by its type, a constant by how it is written. A register of a bit type goes with
both, and has none. -/
def floatKind : LAtom → Option Bool
  | .reg r _ =>
    if r.type.base.elem.isFloat then some true
    else if r.type.base.elem.isInt then some false else none
  | .imm c   => some c.int?.isNone
  | _        => none

/-- A register of a bit type, or a component of one. -/
def bitsReg : LAtom → Bool
  | .reg r _ => r.type.base.elem.isBits
  | _        => false

/-- A component of a vector register. -/
def isComponent : LAtom → Bool
  | .reg _ (some _) => true
  | _               => false

/-- A constant. -/
def isConst : LAtom → Bool
  | .imm _ => true
  | _      => false

/-- A special register, or a component of one. -/
def isSreg : LAtom → Bool
  | .sreg _ _ => true
  | _         => false

/-- The cache policy of `st` with `.L2::cache_hint`, "the 64-bit operand `cache_policy`":
what `isPolicy` takes, and a component of a vector register of 64-bit integers or bits,
which a register operand can be (6.4.3) and `ptxas` takes (`st.global.L2::cache_hint.b32
[g], %r, %vd.x` with `.v2 .b64 %vd`; it rejects a component of 32 bits). -/
def policyOperand : LOperand → Bool
  | .atom (.reg r (some i)) =>
    r.type.selects i.val && r.type.base.isScalar &&
      (r.type.base.elem.isInt || r.type.base.elem.isBits) && r.type.base.width == 64
  | o => isPolicy o

/-- What the `n` elements of a vector of type `t` are: the components of a vector register
of `n` elements, or the `n` items of a list in braces, registers whose types go together
and constants. With `sink` the bit bucket can stand for an element that is not written,
though not for all. -/
def vecSrcs (t : DataType) (n : Nat) (sink : Bool) : LOperand → Except DecodeError (List LAtom)
  | .atom (.reg r none) =>
    if r.type.len == 1 then invalid "st: a vector is expected as source"
    else if r.type.len != n then
      invalid "st: the vector register has another number of elements"
    else if !Fit.wide.accepts t r.type.base then invalid "st: the source does not fit the type"
    else .ok ((List.finRange 4).filterMap fun i =>
      if i.val < n then some (.reg r (some i)) else none)
  | .braces as =>
    if as.length != n then invalid "st: the list has another number of elements"
    else if !sink && as.contains .bucket then invalid "st: the bit bucket is not a source"
    else if as.all (· == .bucket) then invalid "st: a list of bit buckets only"
    -- "Operand b must be in the .reg state space" (Notes): a special register is in
    -- `.sreg`. `ptxas` takes one in a list, and not as the source of a scalar store; the
    -- decoder refuses both on the Note.
    else if as.any isSreg then invalid "st: a special register is not a source"
    -- "A brace-enclosed list of similarly typed scalars" (6.4.3) as the vector operand,
    -- and "Operand b must be in the .reg state space": the elements of a source list are
    -- registers. The examples of the spec store a constant as a scalar source only
    -- (11.3.2), which is kept; `ptxas` takes constants in a list too.
    else if as.any isConst then invalid "st: a constant is not an element of a source list"
    else if !as.all (fun a => isValue a || a == .bucket) then
      invalid "st: a source that is not a register or a constant"
    else if !(as.filter fun a => isValue a).all (Sem.canRead t · .wide) then
      invalid "st: a source does not fit the type"
    -- As for `ld`: the registers of a list have types that are compatible two by two.
    else if !(as.filterMap regType).all (fun a => (as.filterMap regType).all a.compatible) then
      invalid "st: registers of types that do not go together in a list"
    -- An integer does not stand with a floating-point number, register or constant; a
    -- register of a bit type stands with both. `ptxas` says so for neighbours.
    else if (as.filterMap floatKind).contains true && (as.filterMap floatKind).contains false then
      invalid "st: integers and floating-point numbers in one list"
    else .ok as
  | _ => invalid "st: a vector is expected as source"

/-- Which vector form an instruction is, if it is one that is defined: `n` elements, the
address `addr`, the data operand `b`. -/
def parseVec (cfg : Config) (q : Quals) (n : Nat) (p : Addr.Parsed) (b : LOperand) :
    Except DecodeError VecForm :=
  let bits := n * q.type.width
  if n == 8 && q.type.width != 32 then invalid "st: .v8 goes with a type of 32 bits"
  else if bits == 256 && n != 2 then
    -- `.v8` with a 32-bit type and `.v4` with a 64-bit type (9.7.10.11; PTX 8.8, `sm_100`).
    if !(q.space == none || q.space == some .global) then
      invalid "st: a store of 256 bits is to global memory"
    else (vecSrcs q.type n true b).bind fun srcs =>
      -- "Qualifier .level2::eviction_priority is supported if ... Operand b is vector of
      -- 8 registers with type specified with .type" (or of 4 with a 64-bit type): no wider
      -- register, and no constant; the sink symbol stands for an element not written.
      if q.evict2 && !srcs.all (fun x => x == .bucket || (isRegister x && Sem.canRead q.type x)) then
        invalid "st: with an L2 eviction priority the sources are registers of the type of the instruction"
      else unsupported "st: a store of 256 bits"
  else if bits > 128 then invalid "st: a vector of more than 128 bits"
  else
    (vecSrcs q.type n false b).bind fun srcs =>
      if let some why := q.other then unsupported ("st: " ++ why)
      else if q.cluster then unsupported "st: a vector with .shared::cluster"
      else if q.space == some .param && !p.named then
        unsupported "st.param through a register"
      else if q.space == some .param && srcs.any (wider q.type) then
        unsupported "st.param: a source register wider than the type"
      else if !q.type.elem.isBits && srcs.any (fun a => wider q.type a && bitsReg a) then
        unsupported "st: a vector of an integer or floating-point type from a wider \
          register of a bit type"
      else if cfg.addressSize != .a64 then unsupported "st: 32-bit addressing"
      else p.getNarrow.map fun addr => ⟨q.space, q.type, addr, srcs, q.needs⟩

/-- Which form an instruction is, if it is one that is defined: a scalar store or a vector
store. Everything that makes an instruction invalid is tested before anything that makes
it not defined; the address is asked for last. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError (Form ⊕ VecForm) :=
  (Quals.of true i.mods).bind fun q =>
    -- The syntax of `st` has the L1 eviction priority before the L2 one, and no example of
    -- 9.7.10.11 the other order (`Quals.inOrder` takes it for `ld`, whose example shows it).
    if (i.mods.findIdx? (l2Hints.contains ·)).any fun j =>
        (i.mods.findIdx? (l1Hints.contains ·)).any (j < ·) then
      invalid "st: the L2 eviction priority before the L1 one"
    else
    match i.operands, q.policy with
    | [a, b], false | [a, b, _], true =>
      (Addr.of a).bind fun p =>
        if q.space == some .const then invalid "st: stores to constant memory are illegal"
        else if q.entry then invalid "st: a kernel parameter is not written"
        else if !p.goesWith q.space then
          invalid "st: the state space does not go with the address"
        -- `ptxas`: "Program uses 32-bit address ... conflicting with .address_size 64".
        else if cfg.addressSize == .a64 && !p.wide q.space then
          invalid "st: a 32-bit address register with global memory or a generic address"
        -- Without a state space, the qualifiers that are for some spaces only ("generic
        -- addressing where the address points to the .global state space") rule out a
        -- variable of another space (`Quals.genericTo`), as for `ld`.
        else if q.space.isNone && (match p.target with
            | .var v => !q.genericTo.contains v.space
            | _      => false) then
          invalid "st: the qualifiers do not go with the state space of the variable"
        else if q.space == some .param && !(match p.target with
            | .var v => v.scope == .function
            | _      => true) then
          invalid "st.param: a .param variable of the function is expected"
        else if q.policy && !(i.operands.drop 2).all policyOperand then
          invalid "st: the cache policy is a 64-bit register or an integer"
        else if let some n := q.vec then (parseVec cfg q n p b).map .inr
        else
          match b with
          | .atom src =>
            if isSreg src then invalid "st: a special register is not a source"
            else if !isValue src then invalid "st: the source is not a register or a constant"
            else if !Sem.canRead q.type src .wide then
              invalid "st: the source does not fit the type"
            else if let some why := q.other then unsupported ("st: " ++ why)
            else if q.space == some .param && !p.named then
              unsupported "st.param through a register"
            else if q.space == some .param && wider q.type src then
              unsupported "st.param: a source register wider than the type"
            else if cfg.addressSize != .a64 then unsupported "st: 32-bit addressing"
            else p.getNarrow.map fun addr => .inl ⟨q.space, q.type, addr, src, q.needs⟩
          | _ => invalid "st: the source is not a register or a constant"
    | _, _ => invalid "st: an address and a source are expected, and a cache policy with \
                .L2::cache_hint"

def decode (cfg : Config) (i : LInstr) : Except DecodeError (Form ⊕ VecForm) :=
  (parse cfg i).bind fun
    | .inl f => (checked Form.typed f).map .inl
    | .inr f => (checked VecForm.typed f).map .inr

/-- What the form needs to be available: its type, and what its spelling needs. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ f.needs

/-- What a vector form needs to be available. -/
def featuresVec (f : VecForm) : List Feature := f.t.feature?.toList ++ f.needs

def exec (f : Form) : Prog Eff Control := do
  let v ← Sem.read f.t f.src .wide
  let (acc, a) ← f.addr.eval f.space
  Sem.store acc f.t a v
  pure .next

/-- An address formed from the name of a variable stays in the shared memory of the CTA
itself, as for `ld` (`Ld.ownSlice`): by the text the sum is an address of the cluster, which
can be in another CTA; on an RTX 5090 the launch then fails, where a register with the same
address writes the other CTA's variable (`docs/deviations.md`, D29;
`scripts/probes/st-cluster-named.py`). So such a store is not defined (`unsupported`)
exactly where it leaves the CTA. An address in a register passes. -/
def ownSlice : Addr → Nat → Prog Eff Unit
  | .var v _, a =>
    (Sem.addrOf v).bind fun r => Sem.ctx.bind fun c =>
      if c.windows.keeps .shared r.2 (a % 2 ^ c.windows.spaceBits) then Prog.pure ()
      else Sem.unsupported
        "st.shared::cluster: an address formed from the name of a variable that leaves the shared memory of the CTA (D29)"
  | _, _ => Prog.pure ()

/-- `st.shared::cluster`: the same, and for an address in a register the access says that
it is in the shared memory of the cluster (`Access.cluster`, `Ld.execCluster`); an address
formed from the name of a variable that would leave the CTA is not defined (`ownSlice`). -/
def execCluster (f : Form) : Prog Eff Control := do
  let v ← Sem.read f.t f.src .wide
  let (acc, a) ← f.addr.eval f.space
  ownSlice f.addr a
  Sem.store { acc with cluster := f.addr.inReg } f.t a v
  pure .next

/-- Read the sources and store them as one vector. -/
def execVec (f : VecForm) : Prog Eff Control := do
  let vs ← Sem.readAll f.t .wide f.srcs
  let (acc, a) ← f.addr.eval f.space
  Sem.storeVec acc f.t f.srcs.length a vs
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form}
    (h : decode cfg i = .ok (.inl f)) : f.typed = true := by
  unfold decode at h
  cases hp : parse cfg i with
  | error e => rw [hp] at h; cases h
  | ok g =>
    rw [hp] at h
    cases g with
    | inl g =>
      simp only [Except.bind] at h
      cases hc : checked Form.typed g with
      | error e => rw [hc] at h; cases h
      | ok g' => rw [hc] at h; cases h; exact typed_of_checked hc
    | inr g =>
      simp only [Except.bind] at h
      cases hc : checked VecForm.typed g with
      | error e => rw [hc] at h; cases h
      | ok g' => rw [hc] at h; cases h

theorem typed_of_decode_vec {cfg : Config} {i : LInstr} {f : VecForm}
    (h : decode cfg i = .ok (.inr f)) : f.typed = true := by
  unfold decode at h
  cases hp : parse cfg i with
  | error e => rw [hp] at h; cases h
  | ok g =>
    rw [hp] at h
    cases g with
    | inl g =>
      simp only [Except.bind] at h
      cases hc : checked Form.typed g with
      | error e => rw [hc] at h; cases h
      | ok g' => rw [hc] at h; cases h
    | inr g =>
      simp only [Except.bind] at h
      cases hc : checked VecForm.typed g with
      | error e => rw [hc] at h; cases h
      | ok g' => rw [hc] at h; cases h; exact typed_of_checked hc

/-! ## What executing it does -/

section Laws

variable {β : Type} {d : Decls} {id id' : ThreadId}

/-- **What `st` does.** If the source reads as `v`, the address evaluates to an access and
an address, and a value can be stored there, the program has one behaviour: `v` is stored,
nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {acc : Access} {a : Nat} {v : BitVec f.t.width}
    (hr : Interp.Reads d id f.t f.src s v .wide)
    (he : Addr.EvalsTo d id f.space false f.addr s acc a)
    (hs : Interp.Stores d id acc f.t a s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.storeAt id acc f.t a v s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.src .wide).bind fun v =>
    (f.addr.eval f.space).bind fun r => (Sem.store r.1 f.t r.2 v).bind fun _ =>
      Prog.pure Control.next) s _
  rw [hr.behaves_bind, he.behaves_bind, hs.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `st.shared::cluster` does**: as `st`, with the store one to the shared memory of
the cluster, where the address stays in the CTA if it is formed from a name. -/
theorem behaves_execCluster {s : Exec} (f : Form) {acc : Access} {a : Nat} {v : BitVec f.t.width}
    (hr : Interp.Reads d id f.t f.src s v .wide)
    (he : Addr.EvalsTo d id f.space false f.addr s acc a)
    (ho : Interp.Behaves d id (ownSlice f.addr a) s (.ok ((), s)))
    (hs : Interp.Stores d id { acc with cluster := f.addr.inReg } f.t a s) :
    Interp.Behaves d id (execCluster f) s
      (.ok (.next, Interp.storeAt id { acc with cluster := f.addr.inReg } f.t a v s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.src .wide).bind fun v =>
    (f.addr.eval f.space).bind fun r =>
      (ownSlice f.addr r.2).bind fun _ =>
      (Sem.store { r.1 with cluster := f.addr.inReg } f.t r.2 v).bind fun _ =>
        Prog.pure Control.next) s _
  rw [hr.behaves_bind, he.behaves_bind, Interp.behaves_bind_of_ok ho, hs.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What a vector `st` does.** If the sources read as the values `vs`, the address
evaluates to an access and an address, and a vector can be stored there, the program has
one behaviour: the vector is stored, nothing else changes, and control goes on. -/
theorem behaves_execVec {s : Exec} (f : VecForm) {acc : Access} {a : Nat}
    {vs : List (BitVec f.t.width)} (hr : Interp.ReadsAll d id f.t s .wide f.srcs vs)
    (he : Addr.EvalsTo d id f.space false f.addr s acc a)
    (hs : Interp.StoresVec d id acc f.t f.srcs.length a s) :
    Interp.Behaves d id (execVec f) s
      (.ok (.next, Interp.storeVecAt id acc f.t f.srcs.length a vs s)) := by
  show Interp.Behaves d id ((Sem.readAll f.t .wide f.srcs).bind fun vs =>
    (f.addr.eval f.space).bind fun r => (Sem.storeVec r.1 f.t f.srcs.length r.2 vs).bind fun _ =>
      Prog.pure Control.next) s _
  rw [Interp.behaves_readAll_bind hr, he.behaves_bind, hs.behaves_bind]
  exact Interp.behaves_pure _ _

end Laws

end St

end Instructions

end PTX
