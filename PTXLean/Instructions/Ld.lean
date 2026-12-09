module

public import PTXLean.Instructions.Address

/-!
# `ld` (9.7.10.8)

**Status: defined in part.** The pilot defined the plain loads; unit 9.7.10.8 added an
address register of less than 64 bits (`Instructions/Address.lean`).

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `ld{.weak}{.ss}.type d, [a]` for the fifteen types of the spec, in every state space or with a generic address; `a` a variable, or a register of 64 or 32 bits, extended with zeros, with an optional offset; `ld.param` of a variable; `ld.shared::cluster` of a scalar; the same with `.v2` or `.v4` for a vector of at most 128 bits, `d` a vector register or a list of registers in braces | the synchronizations `.volatile`, `.relaxed`, `.acquire` and `.mmio`, with their scopes; the cache operators, the eviction priorities, the prefetch sizes, `.L2::cache_hint` and a cache policy; the loads of 256 bits (`.v8` with a 32-bit type, `.v4` with a 64-bit type); a component of a vector register as destination (A10); a signed type of less than 64 bits into a 128-bit register (D3); a 128-bit register in a list (D7); a vector with `.shared::cluster`; `.param::func`; `ld.param` through a register; an address register of 16 or 8 bits (D31); a constant address, an array element (`Instructions/Address.lean`); `.proxy::readonly`; 32-bit addressing |

Invalid, though PTX: `.unified` on the address, which the decoder does not know
(`Instructions/Address.lean`). That is the scope of the core, whose operand has no place
for the suffix (a module with a `.unified` variable is outside this version of the core,
by its decision log), and not a claim about PTX. `.proxy::readonly` (PTX 9.4) is not defined; with another
state space than `.global`, or with any other qualifier, it is invalid ("may only be used
with global state space or with generic addressing").

**An address register of 32 bits** (6.4.1). Its value is extended with zeros, the
offset is added, and the space the instruction names cuts the sum to the width of an
address of the space (`Addr.eval`, `Windows.route`); `ld` asks for it with
`Parsed.getNarrow`. Follows `ptxas` where it is narrower than the text: a register of 32
bits with `.global` or with a generic address is invalid under 64-bit addressing, on every
target: `ptxas` warns "Program uses 32-bit address ... which is conflicting with
.address_size 64" and then fails with "32-Bit ABI (--machine 32 or 32-Bit addressing) is
not supported on sm_90 or higher architectures" for `sm_120`, and with "32-Bit compilation
is no longer supported" for `sm_80` and `sm_75` (`scripts/probes/ld-addr.py`). `ld.param`
through a narrow register is not defined, as through a 64-bit one.

**A register of 16 or 8 bits is not defined** (`unsupported`, `Parsed.getNarrow`), in
every state space: the device does not do what 6.4.1 says (`docs/deviations.md`, D31).
`ptxas` keeps only that many bits of the offset (`[%c+1032]` with a `.u8` register adds
8), and the address is the whole machine register, not the narrow value (after
`cvt.u8.u32 %c` of `0x408`, `[%c]` reads at `0x408`). Whether the machine register holds
more than the value depends on how it was written, which the decoder does not see. The
probe keeps the cases that agree with the text (a register whose value fits and an offset
that fits), as checks of the device, though the form is refused; a load from global memory
and through a generic address with a 16-bit and with an 8-bit register holding 64 makes the
launch fail (observed).

Checked on an RTX 5090 (`scripts/probes/ld-addr.py`; the kernels named `model:` run in the
model too, in `Tests/Instructions/LdAddr.lean`): `.shared`, `.shared::cta`,
`.shared::cluster` (a launch without a cluster), `.local` and `.const`, each with a `.u32`,
a `.s32` and a `.b32` register, through `[r]`, `[r+8]`, `[r+-4]` and with a sum that
carries out of 32 bits; an offset with bits above 8 and above 16, and a register that
`cvt.u32.u64` cut from a value with high bits or a wrapping `add.u32` wrote (neither fault
of D31 applies); `ld.shared.v4.u32`, `ld.local.v2.u32` and `ld.const.v2.u64`; the lines
`nvcc` writes for a `.shared` array, `mov.b32 %r19, s`,
arithmetic, `ld.shared.b32 %r22, [%r20]`, with the store before it through the 64-bit
address (as written, `st.shared.b32 [%r20], %r21`, on the device only: `st` takes no
narrow register yet); and a guard that holds and one that does not. The random programs
load through `%maw`, filled by `mov` of a 32-bit type or by `cvt.u32.u64` (`genAddr32`).
Not run on the device: `.shared::cluster` through a 32-bit register from the shared memory
of another CTA.

The destination register may be wider than the type: the value is extended, with the
sign for a signed integer type and with zeros otherwise (9.4.1, Table 27).

Where the bytes are is the kernel's to say (`Eff.load`). A load that faults is undefined
behaviour: bytes that are not allocated, or an address that is not a multiple of the size
(6.4.1).

**Vector loads** (`VecForm`, `execVec`). `ld.v4.u32 d, [a]` loads four values of type
`.u32` from the sixteen bytes at `a`, the first from the lowest address, into the
components of a vector register or into the registers of a list `{d0, d1, d2, d3}`
(6.4.3). Each value goes to its destination as in a scalar load, extended on its own if
the register is wider.

* The spec models such a load as one scalar load for each element, "executed in an
  unspecified order on the elements in the vector" (8.2.4). Here it is one access to all
  the bytes (`Sem.loadVec`), so the model has no order to choose: the elements are at
  different addresses, and no other thread acts inside an instruction. The access says
  how large an element is (`Access.elem`), for whatever later relates the memory
  operations of an execution.
* **One access, one region.** This is not the same as a scalar load for each element in
  every case. The bytes of an access lie in one region of memory, and each variable is a
  region of its own (`Memory/Basic.lean`). So a vector load whose elements lie in two
  variables that are next to each other faults as a whole, and is undefined behaviour,
  although a scalar load of each element ends (`Tests/Instructions/Laws.lean`). The model
  is stricter than the spec's reading there. Where the variables of a module are
  relative to each other the spec does not say, so only a program that relies on a
  layout meets the difference; a vector inside one variable or one allocation does not.
  That a vector load which ends gives what the scalar loads give is not proved yet. This
  is the core's decision (one access, one region; `Sem.loadVec`), which a unit does not
  change; it errs to the side that proves less. The review of unit 9.7.10.8 raised it
  again (round 1, not accepted for that reason).
* The address must be a multiple of the size of the whole vector (5.4.2); the kernel's
  load checks that, and the device faults otherwise.
* The same register twice among the destinations is undefined behaviour: "all elements
  in vector expression must be unique, otherwise behavior is undefined" (6.4.3).
* A register of the address may be among the destinations: the address is read first.

Stricter than `ptxas` for a vector: it takes a list in which each register goes with the
next one, where here every two go together; the bit bucket in every list, where the spec
has it for the loads of 256 bits only; `.v8` with a type of 8 or 16 bits from `.param`,
where the spec has the types of 32 bits and global memory (with `.global` or a generic
address `ptxas` fails with a segmentation fault); and a type for a register that a scalar
load refuses with it (`ld.v2.f32 {r0, r1}` with `.u32` registers). Stricter for the
qualifiers: `ptxas` takes an L2 eviction priority together with a cache operator on a load
of 256 bits (`ld.global.L2::evict_last.ca.v8.u32`), where the syntax has the cache
operator on one line and the eviction priorities on another (`units/9.7.10.8.marks`); and
registers wider than the type with an L2 eviction priority, where the section asks for
"vector of 8 registers with type specified with .type" (asked before what is not defined
of the list). Stricter for the address: `ptxas` takes a cache hint, a prefetch size,
`.mmio`, an eviction priority, a load of 256 bits, and `.relaxed` or `.acquire`, on a
generic address that is the name of a variable whose space the qualifier rules out (`[s]`
of a `.shared` `s` with `.L2::cache_hint`, "only supported ... for generic addressing
where the address points to the .global state space"; `Quals.genericTo`). The rule is on
the name: with an offset, `[s+4]`, which `ptxas` takes too, the sum can be an address of
another space, which the decoder does not know, and the form is left to what is not
defined of it. And a constant address outside the unsigned 32-bit range (`[-4]`,
`[4294967296]` with `.local`).

**The order of the modifiers** is one the section shows (`Quals.place`, `Quals.inOrder`).
The syntax lines have the synchronization (`.weak`, `.volatile`, `.mmio` with its `.sem`,
`.relaxed` or `.acquire`) with its scope, the state space, the cache operator, `.nc`
(9.7.10.9), the L1 and the L2 eviction priority, the cache hint, the prefetch size, the
vector size, the type, and `.proxy::readonly` after it. The examples of the section show
three more: the state space before the synchronization (`ld.global.relaxed.gpu.u32`,
`ld.shared::cta.acquire.gpu.u32`, `ld.local.volatile.u32`, `ld.global.mmio.relaxed.sys.u32`),
`.acquire` before `.mmio` (`ld.global.acquire.mmio.sys.u32`), and the L2 eviction priority
before the L1 one (`ld.global.L2::evict_last.L1::evict_last.v4.u64`). These are PTX too (and
not defined, as their synchronizations and hints are not); a spelling that neither the
lines nor the examples show is invalid. `ptxas` takes any order (`ld.u32.global`,
`ld.ca.global.u32`, `ld.global.nc.ca.u32`, `ld.relaxed.global.gpu.u32`,
`ld.global.weak.u32`): the decoder follows the section (`STRICTER` in
`units/9.7.10.8.marks`). The same rule is asked of `st`, whose examples show the same
orders (`st.global.relaxed.sys.u32`, `st.global.release.mmio.sys.u32`).

Follows `ptxas` where it is narrower than the text of the spec: the bit bucket is not a
destination; an instruction without a state space does not take a `.const` variable.

Not defined because the toolchain does not do what the spec says (`docs/deviations.md`):

* A10: a component of a vector register as destination. `ptxas` crashes on a 32-bit load
  from shared memory into a component, so no such load is defined, from any state space,
  guarded or not;
* D3: a load of type `.s8`, `.s16` or `.s32` into a `.b128` register. Table 28 says the
  value is sign-extended; the device extends it to 64 bits and leaves the upper half
  zero;
* D7: a vector load into a list with a `.b128` register. The device writes the first
  element into both halves of the first register, and the second register does not get
  the second element.
* D31: an address register of 16 or 8 bits (above);
* D29: `ld.shared::cluster` from an address formed from the name of a variable that leaves
  the shared memory of the CTA. By the text it is the shared memory of another CTA of the
  cluster; on the device the launch fails (error 715, "an illegal instruction was
  encountered"), where a register with the same address reads it. Refused at run time
  exactly there (`ownSlice`, `scripts/probes/ld-cluster-named.py`).

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Ld.lean`, and the sweep of 9.7.10.8 with its marks,
`units/9.7.10.8.marks`); the program against an RTX 5090 on random programs (`lake exe
instrfuzz`: `genLd`, `genLdVec`, `genMovAddr`, `genAddr32`); for vector loads, the layout,
the extension of each element, a register of the address among the destinations and a
false guard (`scripts/probes/vectors.ptx`, `vector-load.ptx`), and the fault on an address
that is not a multiple of the whole size (`scripts/probes/vector-misaligned.ptx`, the load
`ld.global.v4.u32` from `[g+4]`, checked by `scripts/probes/run.sh` as `faults
vector-misaligned "error 716"`); for a narrow address register,
`scripts/probes/ld-addr.py` (above).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Ld

/-- `ld.space.t dst, [addr]`; without `space` the address is generic. -/
structure Form where
  space : Option StateSpace
  /-- Written as `.param::entry`: the address must be that of a kernel parameter. -/
  entry : Bool
  t     : DataType
  dst   : LAtom
  addr  : Addr
  /-- What the way the instruction is written needs to be available, beyond its type. -/
  needs : List Feature
deriving DecidableEq, Repr

/-- The destination can be written with the type, and the address computed. -/
def Form.typed (f : Form) : Bool := Sem.canWrite f.t f.dst .wide && f.addr.typed

/-- A signed integer type of less than 64 bits. -/
def narrowSigned (t : DataType) : Bool := t.elem.isSignedInt && t.width < 64

/-- A register of 128 bits. -/
def is128 : LAtom → Bool
  | .reg r none => r.type.width == 128
  | _           => false

/-- `ld.space.vN.t dsts, [addr]`: a vector of as many values of type `t` as there are
destinations. -/
structure VecForm where
  space : Option StateSpace
  entry : Bool
  /-- The type of one element. -/
  t     : DataType
  /-- Where the elements go, the one at the lowest address first: the components of a
  vector register, or the registers of a list in braces. -/
  dsts  : List LAtom
  addr  : Addr
  needs : List Feature
deriving DecidableEq, Repr

/-- Every destination can be written with the type, and the address computed. -/
def VecForm.typed (f : VecForm) : Bool :=
  f.dsts.all (Sem.canWrite f.t · .wide) && f.addr.typed

/-- The type of a scalar register or of a component of a vector register. -/
def regType : LAtom → Option DataType
  | .reg r _ => some r.type.base
  | _        => none

/-- Where the `n` elements of a vector of type `t` go: the components of a vector register
of `n` elements, or the `n` registers of a list in braces, whose types go together. With
`sink` the bit bucket can stand for an element that is not read, though not for all. -/
def vecDests (t : DataType) (n : Nat) (sink : Bool := false) :
    LOperand → Except DecodeError (List LAtom)
  | .atom (.reg r none) =>
    if r.type.len == 1 then invalid "ld: a vector is expected as destination"
    else if r.type.len != n then
      invalid "ld: the vector register has another number of elements"
    else if !Fit.wide.accepts t r.type.base then
      invalid "ld: the destination does not fit the type"
    else .ok ((List.finRange 4).filterMap fun i =>
      if i.val < n then some (.reg r (some i)) else none)
  | .braces as =>
    if as.length != n then invalid "ld: the list has another number of elements"
    -- The spec has the bit bucket in a list for the loads of 256 bits only.
    else if !sink && as.contains .bucket then
      invalid "ld: the bit bucket in a vector of at most 128 bits"
    else if as.all (· == .bucket) then invalid "ld: a list of bit buckets only"
    else if !as.all (fun a => isRegister a || a == .bucket) then
      invalid "ld: a destination that is not a register"
    else if !as.all (Sem.canWrite t · .wide) then
      invalid "ld: a destination does not fit the type"
    -- "A brace-enclosed list of similarly typed scalars" (6.4.3): here, types that are
    -- compatible two by two (5.2.1), so `.u32` with `.s32` or `.b32`, `.b32` with `.f32`,
    -- and not `.u32` with `.f32`. `ptxas` compares each register with the next one only,
    -- and takes `{u, b, f, f}` with a `.u32`, a `.b32` and two `.f32` registers.
    else if !(as.filterMap regType).all (fun a => (as.filterMap regType).all a.compatible) then
      invalid "ld: registers of types that do not go together in a list"
    else if !as.all Sem.guardSafe then
      unsupported "ld: a component of a vector register as destination"
    else if as.any is128 then unsupported "ld: a 128-bit register in a list"
    else .ok as
  | _ => invalid "ld: a vector is expected as destination"

/-- The registers of a vector destination have the type itself, not a wider one: the bit
bucket, or registers the ordinary rule takes. Another operand is left to `vecDests`. -/
def exactDests (t : DataType) : LOperand → Bool
  | .atom (.reg r none) => r.type.len == 1 || Fit.exact.accepts t r.type.base
  | .braces as          => as.all fun a => a == .bucket || !isRegister a || Sem.canWrite t a
  | _                   => true

/-- Which vector form an instruction is, if it is one that is defined: `n` elements, the
data operand `d`, the address `addr`. -/
def parseVec (cfg : Config) (q : Quals) (n : Nat) (d : LOperand) (p : Addr.Parsed) :
    Except DecodeError VecForm :=
  let bits := n * q.type.width
  if n == 8 && q.type.width != 32 then invalid "ld: .v8 goes with a type of 32 bits"
  else if bits == 256 && n != 2 then
    -- `.v8` with a 32-bit type and `.v4` with a 64-bit type (9.7.10.8; PTX 8.8, `sm_100`).
    -- The destination is a list of that many registers, where the bit bucket can stand
    -- for an element that is not read.
    if !(q.space == none || q.space == some .global) then
      invalid "ld: a load of 256 bits is from global memory"
    -- "Qualifier .level2::eviction_priority is supported if: .vec is .v8 and .type is
    -- .b32 ... AND Operand d is vector of 8 registers with type specified with .type": not
    -- wider, where `ptxas` takes wider registers. Asked before what is not defined of the
    -- list (a 128-bit register in it).
    else if q.evict2 && !exactDests q.type d then
      invalid "ld: with an L2 eviction priority the registers have the type of the instruction"
    else (vecDests q.type n true d).bind fun _ => unsupported "ld: a load of 256 bits"
  else if bits > 128 then invalid "ld: a vector of more than 128 bits"
  else
    (vecDests q.type n false d).bind fun dsts =>
      if let some why := q.other then unsupported ("ld: " ++ why)
      else if q.cluster then unsupported "ld: a vector with .shared::cluster"
      else if cfg.addressSize != .a64 then unsupported "ld: 32-bit addressing"
      else if q.space == some .param && !p.named then
        unsupported "ld.param through a register"
      else p.getNarrow.map fun addr => ⟨q.space, q.entry, q.type, dsts, addr, q.needs⟩

/-- Which form an instruction is, if it is one that is defined: a scalar load or a vector
load. Everything that makes an instruction invalid is tested before anything that makes
it not defined; the address is asked for last. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError (Form ⊕ VecForm) :=
  (Quals.of false i.mods).bind fun q =>
    -- "When the optional argument `cache_policy` is specified, the qualifier
    -- `.level::cache_hint` is required"; `ptxas` requires the argument with the qualifier.
    match i.operands, q.policy with
    | [d, a], false | [d, a, _], true =>
      (Addr.of a).bind fun p =>
        if !p.goesWith q.space then
          invalid "ld: the state space does not go with the address"
        -- A generic address formed from the name of a variable is of the variable's space,
        -- which the qualifiers can rule out: a cache hint with a `.shared` variable
        -- (`ptxas` takes it). The rule is on the name: with an offset the sum can be an
        -- address of another space, which the decoder does not know, and the form is left
        -- to what is not defined of it (`ptxas` takes `[s+4]` as well).
        else if q.space.isNone && (match p.target, p.addr? with
            | .var v, some (.var _ x) => x == 0 && !q.genericTo.contains v.space
            | _, _                    => false) then
          invalid "ld: the qualifiers do not go with the state space of the variable"
        -- `ptxas`: "Program uses 32-bit address ... conflicting with .address_size 64".
        else if cfg.addressSize == .a64 && !p.wide q.space then
          invalid "ld: a 32-bit address register with global memory or a generic address"
        else if q.policy && !(i.operands.drop 2).all isPolicy then
          invalid "ld: the cache policy is a 64-bit register or an integer"
        else if let some n := q.vec then (parseVec cfg q n d p).map .inr
        else
          match d with
          | .atom dst =>
            if !isRegister dst then invalid "ld: the destination is not a register"
            else if !Sem.canWrite q.type dst .wide then
              invalid "ld: the destination does not fit the type"
            else if let some why := q.other then unsupported ("ld: " ++ why)
            else if cfg.addressSize != .a64 then unsupported "ld: 32-bit addressing"
            else if q.space == some .param && !p.named then
              unsupported "ld.param through a register"
            else if !Sem.guardSafe dst then
              unsupported "ld: a component of a vector register as destination"
            else if narrowSigned q.type && is128 dst then
              unsupported "ld: a signed type of less than 64 bits into a 128-bit register"
            else p.getNarrow.map fun addr => .inl ⟨q.space, q.entry, q.type, dst, addr, q.needs⟩
          | _ => invalid "ld: the destination is not a register"
    | _, _ => invalid "ld: a destination and an address are expected, and a cache policy with \
                .L2::cache_hint"

def decode (cfg : Config) (i : LInstr) : Except DecodeError (Form ⊕ VecForm) :=
  (parse cfg i).bind fun
    | .inl f => (checked Form.typed f).map .inl
    | .inr f => (checked VecForm.typed f).map .inr

/-- What the form needs to be available: its type, and what its spelling needs. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ f.needs

/-- What a vector form needs to be available. The vector sizes `.v2` and `.v4` are as old
as the instruction. -/
def featuresVec (f : VecForm) : List Feature := f.t.feature?.toList ++ f.needs

def exec (f : Form) : Prog Eff Control := do
  let (acc, a) ← f.addr.eval f.space f.entry
  let v ← Sem.load acc f.t a
  Sem.write f.t f.dst v .wide
  pure .next

/-- An address formed from the name of a variable stays in the shared memory of the CTA
itself: the address of the variable and the sum, cut to the width of an address of the
space (`Windows.route`), are in the same slice of the shared window (`Windows.keeps`). By
the text the sum is an address of the cluster, which can be in another CTA; on an RTX 5090
the launch then fails, where a register with the same address reads the other CTA's
variable (`docs/deviations.md`, D29; `scripts/probes/ld-cluster-named.py`). So such a load
is not defined (`unsupported`) exactly where it leaves the CTA. An address in a register
passes. -/
def ownSlice : Addr → Nat → Prog Eff Unit
  | .var v _, a =>
    (Sem.addrOf v).bind fun r => Sem.ctx.bind fun c =>
      if c.windows.keeps .shared r.2 (a % 2 ^ c.windows.spaceBits) then Prog.pure ()
      else Sem.unsupported
        "ld.shared::cluster: an address formed from the name of a variable that leaves the shared memory of the CTA (D29)"
  | _, _ => Prog.pure ()

/-- `ld.shared::cluster`: the same, and for an address in a register the access says that
it is in the shared memory of the cluster (`Access.cluster`), so that it can be to the
shared memory of another CTA of the cluster: "an address in shared memory can be read and
written by any thread in a CTA cluster" (5.1.7). An address formed from the name of a
variable is in the shared memory of the CTA itself (`Addr.inReg`), and where it would
leave it the load is not defined (`ownSlice`, D29). The instruction set executes a scalar
form with this when the instruction says `.shared::cluster` (`clusters`); the form is the
same. -/
def execCluster (f : Form) : Prog Eff Control := do
  let (acc, a) ← f.addr.eval f.space f.entry
  ownSlice f.addr a
  let v ← Sem.load { acc with cluster := f.addr.inReg } f.t a
  Sem.write f.t f.dst v .wide
  pure .next

/-- Load a vector and write each element to its destination. The same destination twice
is undefined behaviour (6.4.3). -/
def execVec (f : VecForm) : Prog Eff Control :=
  if unique f.dsts then do
    let (acc, a) ← f.addr.eval f.space f.entry
    let vs ← Sem.loadVec acc f.t f.dsts.length a
    Sem.writeAll f.t .wide f.dsts vs
    pure .next
  else Sem.undefined (.violated "a vector destination with the same register twice")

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

/-- **What `ld` does.** If the address evaluates to an access and an address, the value
`v` is loaded from there, and the destination can be written, the program has one
behaviour: the destination is set to `v`, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {acc : Access} {a : Nat} {v : BitVec f.t.width}
    (he : Addr.EvalsTo d id f.space f.entry f.addr s acc a)
    (hl : Interp.Loads d id acc f.t a s v) (hw : Interp.Writes d id f.t f.dst s .wide) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst v s)) := by
  show Interp.Behaves d id ((f.addr.eval f.space f.entry).bind fun r =>
    (Sem.load r.1 f.t r.2).bind fun v => (Sem.write f.t f.dst v .wide).bind fun _ =>
      Prog.pure Control.next) s _
  rw [he.behaves_bind, hl.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `ld.shared::cluster` does**: as `ld`, with the load one of the shared memory of
the cluster. -/
theorem behaves_execCluster {s : Exec} (f : Form) {acc : Access} {a : Nat} {v : BitVec f.t.width}
    (he : Addr.EvalsTo d id f.space f.entry f.addr s acc a)
    (ho : Interp.Behaves d id (ownSlice f.addr a) s (.ok ((), s)))
    (hl : Interp.Loads d id { acc with cluster := f.addr.inReg } f.t a s v)
    (hw : Interp.Writes d id f.t f.dst s .wide) :
    Interp.Behaves d id (execCluster f) s (.ok (.next, Interp.setDest id f.t f.dst v s)) := by
  show Interp.Behaves d id ((f.addr.eval f.space f.entry).bind fun r =>
    (ownSlice f.addr r.2).bind fun _ =>
    (Sem.load { r.1 with cluster := f.addr.inReg } f.t r.2).bind fun v =>
      (Sem.write f.t f.dst v .wide).bind fun _ => Prog.pure Control.next) s _
  rw [he.behaves_bind, Interp.behaves_bind_of_ok ho, hl.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What a vector `ld` does.** If no destination is there twice, the address evaluates
to an access and an address, the values `vs` are loaded from there as one vector, and
every destination can be written, the program has one behaviour: each destination is set
to its value, nothing else changes, and control goes on. -/
theorem behaves_execVec {s : Exec} (f : VecForm) {acc : Access} {a : Nat}
    {vs : List (BitVec f.t.width)} (hu : unique f.dsts = true)
    (he : Addr.EvalsTo d id f.space f.entry f.addr s acc a)
    (hl : Interp.LoadsVec d id acc f.t f.dsts.length a s vs)
    (hw : ∀ dst ∈ f.dsts, Interp.Writes d id f.t dst s .wide) :
    Interp.Behaves d id (execVec f) s (.ok (.next, Interp.setDests id f.t f.dsts vs s)) := by
  unfold execVec
  simp only [hu, ↓reduceIte]
  show Interp.Behaves d id ((f.addr.eval f.space f.entry).bind fun r =>
    (Sem.loadVec r.1 f.t f.dsts.length r.2).bind fun vs =>
      (Sem.writeAll f.t .wide f.dsts vs).bind fun _ => Prog.pure Control.next) s _
  rw [he.behaves_bind, hl.behaves_bind, Interp.behaves_writeAll_bind _ _ hw]
  exact Interp.behaves_pure _ _

/-- **A vector `ld` with the same destination twice is undefined behaviour.** -/
theorem behaves_execVec_twice {s : Exec} (f : VecForm) (hu : unique f.dsts = false) :
    Interp.Behaves d id (execVec f) s
      (.error (.undefined (.violated "a vector destination with the same register twice"))) := by
  unfold execVec
  simp only [hu, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Interp.admitted_fail _ _, Interp.run_fail _ _⟩

end Laws

end Ld

end Instructions

end PTX
