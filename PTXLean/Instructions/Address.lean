module

public import PTXLean.Instructions.Common

/-!
# What the memory instructions share

The address operand of a memory instruction (6.4.1), and the qualifiers of `ld` and `st`.

**Addresses.** Defined are `[var]`, `[var+off]`, `[reg]` and `[reg+off]`. A variable
stands for its place in the state space it is declared in, which the kernel knows. A
register holds a byte address: a generic one if the instruction names no state space,
otherwise an offset in the space it names. Offsets are added modulo `2^64`.

**An address register of 32 bits, for an instruction to opt into.** "Addresses are
zero-extended to the specified width as needed, and truncated if the register width exceeds
the state space address width for the target architecture" (6.4.1). A register of 32, 16
or 8 bits is parsed: `Parsed.bits` is its width, and `Parsed.narrow?` the address
(`Addr.narrow`), which `Addr.eval` reads extended with zeros to 64 bits; the offset is
added modulo `2^64`, and where the instruction names a space other than global memory the
memory cuts the sum to the width of an address of the space (`Windows.route`). `Parsed.get`
refuses all of them, as before (`unsupported`, "an address register that is not 64 bits
wide"); an instruction that defines the register of 32 bits asks with `Parsed.getNarrow`
instead, which takes 32 bits and refuses 16 and 8 for every instruction: the device does
not do what 6.4.1 says with them (`docs/deviations.md`, D31: `ptxas` keeps only that many
bits of the offset, and the address is the whole machine register, also where an earlier
`cvt` left bits above the narrow value). So an instruction that opts in has nothing to add
for 16 and 8 bits. `ld` opts in (unit 9.7.10.8); the other instructions that use this file
do not yet.

What a later unit checks before it opts in, for its own instruction, since `ptxas` differs
between them: which widths `ptxas` takes with each state space and with a generic address
(`Parsed.wide` is the rule of `ld`: no register of 32 bits with global memory or a generic
address under 64-bit addressing, "Program uses 32-bit address ... which is conflicting with
.address_size 64"; `ptxas` takes 16 and 8 bits there for `ld`, `st`, `atom` and
`mbarrier`, takes 32 bits for the global source of `cp.async` and `cp.async.bulk` and the
generic address of `cp.async.mbarrier.arrive`, rejects 16 and 8 bits for the latter, and
rejects every narrower register for `discard`: the observations of
`scripts/probes/ld-addr.py`); and what the device does with it, as
`scripts/probes/ld-addr.py` shows for `ld`. On an RTX 5090, with registers of `.u32`,
`.s32` and `.b32` that a `mov` of 32 bits filled, a load naming `.shared`, `.shared::cta`,
`.shared::cluster`, `.local` or `.const` reads the variable; a sum that carries out of 32
bits wraps there, which the width of the space (32 bits on this device) gives either way;
an offset with bits above 8 and 16 is added whole, and a register that `cvt.u32.u64` or a
wrapping `add.u32` wrote is the value.

Not defined: a constant address, which goes with `.local` only, as `ptxas` has it; an
array element `var[i]` (6.4.2), with an integer or a register as index, also of a variable
that is not an array, which `ptxas` rejects (`pbuf[0]` of a scalar `pbuf`): a variable
reference carries no type, so the decoder does not see whether the variable is an
array; a register of 32 bits, for an instruction that does not ask for it; a register of
16 or 8 bits (D31); and 32-bit addressing. A register of more than 64 bits is not an
address ("128-bit addresses are not supported"). An operand that is not defined does not
hide an instruction that is not PTX: `Addr.of` says what the operand names
(`Parsed.target`), the instruction tests with that everything that makes it invalid, and
asks for the address last (`Parsed.get`).

The state space of the instruction must match that of a variable it names (6.4.1; a
static error in `ptxas`). An instruction without a state space takes a `.global`,
`.shared` or `.local` variable, not a `.const` or `.param` one.

An offset is a signed 32-bit number (6.4.1). `ptxas` also takes a larger one; the
decoder follows the spec. So does a constant address, "unsigned, 32-bit": `ptxas` takes
`[-4]` and `[4294967296]` with `.local`, which are invalid here.

**Qualifiers.** They stand in an order the sections of `ld`, `ld.global.nc` and `st` show,
in their syntax lines or their examples (`Quals.place`, `Quals.inOrder`), which `ptxas`
does not ask. Defined are the plain accesses: `.weak` or nothing, one state space or
none, a vector size or none, and a type. Valid but not defined: the other synchronizations
(`.volatile`, `.relaxed`, `.acquire`, `.release`, `.mmio`) with their scopes, cache
operators and hints, and `.param::func`. `.shared::cluster` is recorded (`Quals.cluster`):
a scalar `ld` and `st` with it are defined, and it is for the instruction to say what
else is. Which vector forms are defined is for the instruction to say. `Quals.of` first says
whether the modifiers are PTX at all (a `.release` on a load is not), and only then
whether the form is defined.

The cache hints are checked as far as the spec and `ptxas` say when they are PTX: one
eviction priority for each cache level and one prefetch size; hints for global memory
only, by its name or through generic addressing; eviction priorities or a cache operator,
not both; an L2 eviction priority with an access of 256 bits only; `.volatile` with a
prefetch size and no other hint; `.mmio` with no hint and no vector; `.nc` with `.ca`,
`.cg` or `.cs` and without `.weak`. `.L2::cache_hint` goes with a third operand, the
cache policy, and the other way round (`Quals.policy`, `isPolicy`). `.proxy::readonly`
(PTX 9.4) is recorded as not defined, with a type and `.global` or no state space only.
`.unified` on the address operand (PTX 8.0) is not known here, which the syntax has no
place for, and makes an instruction invalid though it is PTX.

A form keeps what its spelling needs to be available (`Quals.needs`): `.shared::cta` is
PTX 7.8 and `.param::entry` is PTX 8.3, although the accesses they spell are older; a
written `.weak` is PTX 6.0 and `sm_70`, although an access without a synchronization is
weak as well; and an access that names no state space is generic addressing, PTX 2.0 and
`sm_20`.

`.param::entry` is kept through execution: the address must be that of a kernel
parameter, otherwise the behaviour is undefined (`Addr.eval`).
-/

@[expose] public section

namespace PTX

namespace Instructions

/-- An address operand, as far as it is defined. -/
inductive Addr where
  /-- The place of a variable, plus an offset. -/
  | var (v : VarRef) (off : BitVec 64)
  /-- The address in a register of 64 bits, plus an offset. -/
  | reg (r : RegRef) (off : BitVec 64)
  /-- The address in a register of less than 64 bits, extended with zeros, plus an offset;
  for an instruction that asks for it (`Parsed.getNarrow`). -/
  | narrow (r : RegRef) (off : BitVec 64)
deriving DecidableEq, Repr

namespace Addr

/-- A register can hold an address: one component, of integer or bit type. -/
def isPointer (r : RegRef) : Bool :=
  r.type.len == 1 && r.type.base.isScalar && (r.type.base.elem.isInt || r.type.base.elem.isBits)

/-- What an address operand names. -/
inductive Target where
  /-- A variable, by its name or as an array with an index. -/
  | var (v : VarRef)
  /-- The address in a register. -/
  | reg
  /-- A constant address. -/
  | imm
deriving DecidableEq, Repr

/-- An address operand that is PTX: what it names, and the address if the form is
defined, or why it is not. An instruction first tests everything that makes it invalid,
with `target`, and asks for the address last (`get`): an operand that is not defined does
not hide an instruction that is not PTX. -/
structure Parsed where
  target : Target
  addr?  : Option Addr
  why    : String := ""
  /-- The width of the address register; 64 for an operand that is not a register. -/
  bits   : Nat := 64
  /-- The address in a register of less than 64 bits, which `get` refuses and `getNarrow`
  gives. -/
  narrow? : Option Addr := none
deriving DecidableEq, Repr

/-- The address, or that the form is not defined. A register of less than 64 bits is not
defined here. -/
def Parsed.get (p : Parsed) : Except DecodeError Addr :=
  match p.addr? with
  | some a => .ok a
  | none   => unsupported p.why

/-- The address, a register of 32 bits too, extended with zeros: for an instruction that
defines such a register (`ld`), after it has refused what `ptxas` refuses of it (`wide`).
A register of 16 or 8 bits is not defined: the device does not do what 6.4.1 says
(`docs/deviations.md`, D31). -/
def Parsed.getNarrow (p : Parsed) : Except DecodeError Addr :=
  match p.addr?, p.narrow? with
  | some a, _      => .ok a
  | none,   some a =>
    if p.bits == 32 then .ok a
    else unsupported "an address register of 16 or 8 bits: ptxas keeps only that many bits of the offset, and the device takes the whole machine register (D31)"
  | none,   none   => unsupported p.why

/-- The operand names a variable. -/
def Parsed.named (p : Parsed) : Bool := p.target matches .var _

/-- The state space an instruction names goes with the operand (6.4.1): with a variable
only its own space, and without a space only a `.global`, `.shared` or `.local`
variable; a register goes with every space; a constant address goes with `.local` only
(`ptxas`: "Immediate addresses allowed only for .local state space"). -/
def Parsed.goesWith (space : Option StateSpace) (p : Parsed) : Bool :=
  match p.target with
  | .var v =>
    match space with
    | some s => v.space == s
    | none   => v.space == .global || v.space == .shared || v.space == .local
  | .reg => true
  | .imm => space == some .local

/-- `ptxas` takes the address with the state space under 64-bit addressing, as it does for
`ld`: not a register of 32 bits with global memory or a generic address. The spec extends it
with zeros; `ptxas` says "Program uses 32-bit address ... which is conflicting with
.address_size 64" and fails ("32-Bit ABI ... is not supported on sm_90 or higher
architectures"). It takes a register of 16 or 8 bits there, which `getNarrow` refuses
(D31). -/
def Parsed.wide (space : Option StateSpace) (p : Parsed) : Bool :=
  !(p.bits == 32 && (space == none || space == some .global))

/-- The address an operand stands for. Three forms are PTX and not defined: a register of
less than 64 bits, unless the instruction asks for it (`getNarrow`), a constant address,
and an array element (6.4.2). -/
def of (o : LOperand) : Except DecodeError Parsed :=
  let offset (c : Const) : Except DecodeError (BitVec 64) :=
    match c.int? with
    | some (x, signed) =>
      -- A signed 32-bit number (6.4.1).
      if (signed && (x.toInt < 2 ^ 31 && -(2 ^ 31) ≤ x.toInt)) || (!signed && x.toNat < 2 ^ 31)
      then .ok x
      else invalid "an offset outside the signed 32-bit range"
    | none => invalid "an offset that is not an integer"
  let pointer (r : RegRef) (off : BitVec 64) : Except DecodeError Parsed :=
    if !isPointer r then invalid "an address register of integer or bit type is expected"
    -- "128-bit addresses are not supported" (6.4.1).
    else if r.type.base.width > 64 then invalid "an address register of more than 64 bits"
    else if r.type.base.width != 64 then
      .ok ⟨.reg, none, "an address register that is not 64 bits wide", r.type.base.width,
        some (.narrow r off)⟩
    else .ok ⟨.reg, some (.reg r off), "", 64, none⟩
  match o with
  | .brackets [.atom (.var v off)]    => (offset off).map fun x => ⟨.var v, some (.var v x), "", 64, none⟩
  | .brackets [.atom (.reg r none)]   => pointer r 0
  | .brackets [.atom (.regOff r off)] => (offset off).bind (pointer r)
  | .brackets [.atom (.imm c)]        =>
    match c.int? with
    | some (x, signed) =>
      -- "an immediate absolute byte address (unsigned, 32-bit)" (6.4.1).
      if (signed && (0 ≤ x.toInt && x.toInt < 2 ^ 32)) || (!signed && x.toNat < 2 ^ 32) then
        .ok ⟨.imm, none, "a constant address", 64, none⟩
      else invalid "a constant address outside the unsigned 32-bit range"
    | none => invalid "a constant address that is not an integer"
  -- "The expression within square brackets is either a constant integer, a register
  -- variable, or a simple register with constant offset expression" (6.4.2).
  | .index (.var v off) idx =>
    let index : Bool :=
      match idx with
      | .imm c      => c.int?.isSome
      | .reg r none => isPointer r && r.type.base.width ≤ 64
      | .regOff r c => isPointer r && r.type.base.width ≤ 64 && c.int?.isSome
      | _           => false
    -- Not defined, also for a variable that is not an array, which `ptxas` rejects: a
    -- variable reference carries no type, so the decoder does not see whether it is one.
    if off == .s64 0 && index then .ok ⟨.var v, none, "an array element as address", 64, none⟩
    else invalid "an array element: the index is an integer or a register"
  | .index _ _                        => invalid "an array element: a variable is expected"
  | _                                 => invalid "an address in brackets is expected"

/-- The address is in a register. An address formed from the name of a variable is in the
shared memory of the CTA of the thread, also for an instruction with `.shared::cluster`:
on an RTX 5090 `ld.shared::cluster` from `[s+16777216]`, where `s` of the other CTA is,
fails the launch, and from a register with that address it reads the other's `s`
(`scripts/probes/cluster.py`). -/
def inReg : Addr → Bool
  | .var _ _ => false
  | .reg _ _ => true
  | .narrow _ _ => true

/-- The type an address register is read with: the bit type of its width, so that its
value is extended with zeros (6.4.1). -/
def regType (r : RegRef) : DataType := .scalar (.bits r.type.base.width)

/-- The address can be computed: a register is read as 64 bits, a narrower one with the bit
type of its width. -/
def typed : Addr → Bool
  | .var _ _ => true
  | .reg r _ => Sem.canRead .b64 (.reg r)
  | .narrow r _ => Sem.canRead (regType r) (.reg r)

/-- How to access, and the address: for a variable the memory that holds it, which the
kernel knows; for a register the space the instruction names, or none.

An access to a `.param` variable by its name is said to be to that variable
(`Access.var`): parameter memory is not memory a program can walk through, and an offset
that leaves the variable is undefined behaviour, whatever the frame holds next to it.
`ptxas` accepts such an offset.

With `entry` the instruction says `.param::entry`: the variable must be a parameter of the
kernel, which is the one kind of variable in parameter memory; for any other the
behaviour is undefined (9.7.10.8).

**A variable where the instruction names no state space.** The address is then a generic
address (6.4.1), formed from the address of the variable and the offset. As long as that
is an address of the memory the variable is in (`Windows.keeps`), it is the same as the
access to the variable's state space at that offset, and this is what is defined. It is
not where the sum leaves the window of the state space, or the slice of the CTA in the
shared window of a cluster, or, from a variable of global memory, enters a window: the
generic address is then an address of another memory, or of nothing, while the address in
a named space would be cut to the address width of the space or looked for in the memory
of the variable. That form is not defined (`unsupported`). -/
def eval (space : Option StateSpace) (entry : Bool := false) : Addr → Prog Eff (Access × Nat)
  | .var v off =>
    (Sem.addrOf v).bind fun r =>
      if entry && r.1 != .param then
        Sem.undefined (.violated "ld.param::entry of an address that is not a kernel parameter")
      else
        Sem.ctx.bind fun c =>
          if space.isNone && !c.windows.keeps r.1 r.2 ((r.2 + off.toNat) % 2 ^ 64) then
            Sem.unsupported
              "an address without a state space, formed from a variable, that leaves the memory of the variable"
          else
            -- An access to a `.param` variable by its name must stay inside the variable.
            Prog.pure (({ space := some r.1, var := if v.space == .param then some v else none } : Access),
              (r.2 + off.toNat) % 2 ^ 64)
  | .reg r off => do
    let a ← Sem.read .b64 (.reg r)
    pure ({ space }, (a.toNat + off.toNat) % 2 ^ 64)
  | .narrow r off => do
    -- Extended with zeros.
    let a ← Sem.read (regType r) (.reg r)
    pure ({ space }, (a.toNat + off.toNat) % 2 ^ 64)

end Addr

/-! ## Qualifiers of `ld` and `st` -/

/-- The types that are loaded and stored (9.7.10.8, 9.7.10.11). -/
def memTypes : List DataType :=
  [.b8, .b16, .b32, .b64, .b128, .u8, .u16, .u32, .u64, .s8, .s16, .s32, .s64, .f32, .f64]

/-- The state spaces as an instruction names them. -/
def spaceNames : List (String × StateSpace) :=
  [("const", .const), ("global", .global), ("local", .local), ("param", .param),
   ("param::entry", .param), ("param::func", .param), ("shared", .shared),
   ("shared::cta", .shared), ("shared::cluster", .shared)]

/-- The feature of writing `.weak`: "support for scope qualifier, `.relaxed`, `.acquire`,
`.weak` qualifiers introduced in PTX ISA version 6.0" and "require `sm_70` or higher"
(9.7.10.8; the same for `st`). An access without a synchronization is weak too, and as
old as the instruction. -/
def weakFeature : Feature := ⟨".weak"⟩

/-- The feature of an access that names no state space: "generic addressing ... introduced
in PTX ISA version 2.0" and "requires `sm_20` or higher". -/
def genericFeature : Feature := ⟨"generic addressing"⟩

/-- What a way of naming a state space needs to be available: the sub-qualifiers came
later than the spaces (`::cta` and `::cluster` with PTX 7.8, `::entry` and `::func` with
8.3). -/
def spaceFeature (name : String) : List Feature :=
  if name == "shared::cta" then [⟨"::cta"⟩]
  else if name == "shared::cluster" then [⟨"::cluster"⟩]
  else if name == "param::entry" then [⟨"::entry"⟩]
  else if name == "param::func" then [⟨"::func"⟩]
  else []

/-- Synchronizations: `.release` goes with a store, `.acquire` with a load. -/
def orders : List String := ["volatile", "relaxed", "acquire", "release"]
def scopes : List String := ["cta", "cluster", "gpu", "sys"]

/-- Cache operators of a load and of a store, vector sizes, and the hints written with a
cache level; a prefetch size goes with a load only (9.7.10.8, 9.7.10.11). -/
def loadCache : List String := ["ca", "cg", "cs", "lu", "cv"]
def storeCache : List String := ["wb", "cg", "cs", "wt"]
def vecSizes : List String := ["v2", "v4", "v8"]
def l1Hints : List String :=
  ["L1::evict_normal", "L1::evict_unchanged", "L1::evict_first", "L1::evict_last",
   "L1::no_allocate"]
def l2Hints : List String := ["L2::evict_normal", "L2::evict_first", "L2::evict_last"]
def hints : List String := l1Hints ++ l2Hints ++ ["L2::cache_hint"]
def prefetchSizes : List String := ["L2::64B", "L2::128B", "L2::256B"]

/-- What the modifiers of `ld` or `st` say. -/
structure Quals where
  /-- The state space named, if one is. -/
  space  : Option StateSpace
  /-- The space is named as `.param::entry`. -/
  entry  : Bool
  type   : DataType
  /-- What the way the instruction is written needs to be available, beyond its type. -/
  needs  : List Feature
  /-- For a vector form, the number of elements (2, 4 or 8): the data operand is a
  vector. -/
  vec    : Option Nat
  /-- Why the form, though valid, is not defined; nothing if it is a plain access. -/
  other  : Option String
  /-- `.L2::cache_hint` is written: the instruction has a cache policy as third operand. -/
  policy : Bool := false
  /-- The space is named as `.shared::cluster`: the address is in the shared memory of the
  cluster, which can be that of another CTA (5.1.7). -/
  cluster : Bool := false
  /-- An L2 eviction priority is written: the registers of the data have the type of the
  instruction, and are not wider (9.7.10.8). -/
  evict2 : Bool := false
  /-- The state spaces a generic address may be of, where the qualifiers say so:
  `.L2::cache_hint` and a prefetch size ("generic addressing where the address points to
  the .global state space"), `.mmio` and an access of 256 bits (the same), an eviction
  priority (global memory only, as `ptxas` has it for a named space), `.relaxed`, `.acquire` and `.release` (`.global`,
  `.shared`), `.volatile` (`.global`, `.shared`, `.local`), `.proxy::readonly` (`.global`,
  `.const`). An instruction that names no space and a variable checks it against this. -/
  genericTo : List StateSpace := [.global, .shared, .local, .const, .param]
deriving DecidableEq, Repr

/-- The instruction says `.shared::cluster`. -/
def clusters (i : LInstr) : Bool := i.mods.contains "shared::cluster"

/-- A cache policy, the third operand of an access with `.L2::cache_hint`: "the 64-bit
operand `cache_policy`", a register of integer or bit type, or an integer constant. -/
def isPolicy : LOperand → Bool
  | .atom (.reg r none) => Addr.isPointer r && r.type.base.width == 64
  | .atom (.imm c)      => c.int?.isSome
  | _                   => false

/-- The place of a modifier in the orders the sections of `ld` (9.7.10.8), `ld.global.nc`
(9.7.10.9) and `st` (9.7.10.11) show, in their syntax lines and in their examples. The
lines: `.weak`, `.volatile`, `.mmio` and `.relaxed`, `.acquire`, `.release` first (the
synchronization), then the scope; the state space; the cache operator; `.nc`; the eviction
priorities; `.L2::cache_hint`; the prefetch size; the vector size; the type; and
`.proxy::readonly` after it. The examples show three more orders: the state space before a
synchronization other than `.weak` (`ld.global.relaxed.gpu.u32`, `ld.local.volatile.u32`,
`ld.global.mmio.relaxed.sys.u32`, `st.shared.release.cta.u32`; `spaceFirst`), `.mmio` after
the `.sem` it goes with (`ld.global.acquire.mmio.sys.u32`, `st.global.release.mmio.sys.u32`)
as well as before it (the lines), and the L2 eviction priority before the L1 one
(`ld.global.L2::evict_last.L1::evict_last.v4.u64`) as well as after it. So the
synchronization and `.sem` share a place, and so do the two eviction priorities. Anything
else is taken for the type. -/
def Quals.place (store spaceFirst : Bool) (m : String) : Nat :=
  if m == "weak" || m == "volatile" || m == "mmio" || orders.contains m then 1
  else if scopes.contains m then 2
  else if (spaceNames.lookup m).isSome then (if spaceFirst then 0 else 3)
  else if (if store then storeCache else loadCache).contains m then 4
  else if m == "nc" then 5
  else if l1Hints.contains m || l2Hints.contains m then 6
  else if m == "L2::cache_hint" then 8
  else if prefetchSizes.contains m then 9
  else if vecSizes.contains m then 10
  else if m == "proxy::readonly" then 12
  else 11

/-- Each place not before the one before it. Two modifiers of one place are the two of a
pair the sections show in either order, or a qualifier twice, which is refused before. -/
def ascending : List Nat → Bool
  | a :: b :: rest => decide (a ≤ b) && ascending (b :: rest)
  | _              => true

/-- The modifiers stand in an order the sections show: that of the lines, or with the state
space first where the instruction has a synchronization other than `.weak`. -/
def Quals.inOrder (store : Bool) (mods : List String) : Bool :=
  ascending (mods.map (Quals.place store false)) ||
    (!mods.contains "weak" && ascending (mods.map (Quals.place store true)))

/-- Read the modifiers of `ld` (`store` false) or `st` (`store` true). A combination that
is not PTX is invalid; one that is PTX and not a plain access is recorded in `other`. -/
def Quals.of (store : Bool) (mods : List String) : Except DecodeError Quals :=
  let cache := if store then storeCache else loadCache
  let named := mods.filter fun m => (spaceNames.lookup m).isSome
  let weak := mods.filter (· == "weak")
  let order := mods.filter (orders.contains ·)
  let mmio := mods.contains "mmio"
  let scope := mods.filter (scopes.contains ·)
  let cops := mods.filter (cache.contains ·)
  let nc := mods.contains "nc"
  let hinted := mods.any fun m => hints.contains m || prefetchSizes.contains m
  let l1 := mods.filter (l1Hints.contains ·)
  let l2 := mods.filter (l2Hints.contains ·)
  let evict := !l1.isEmpty || !l2.isEmpty
  let policy := mods.contains "L2::cache_hint"
  let prefetch := mods.filter (prefetchSizes.contains ·)
  let vec := mods.filter (vecSizes.contains ·)
  let proxy := mods.contains "proxy::readonly"
  let known := (spaceNames.map (·.1)) ++ ["weak", "mmio", "nc", "proxy::readonly"] ++ orders ++
    scopes ++ cache ++ hints ++ prefetchSizes ++ vecSizes
  let space := named.head?.bind fun n => List.lookup n spaceNames
  if named.length > 1 || weak.length > 1 || order.length > 1 || scope.length > 1 ||
      cops.length > 1 || vec.length > 1 || l1.length > 1 || l2.length > 1 || prefetch.length > 1 ||
      (mods.filter (· == "L2::cache_hint")).length > 1 ||
      (mods.filter (· == "mmio")).length > 1 || (mods.filter (· == "nc")).length > 1 ||
      (mods.filter (· == "proxy::readonly")).length > 1 then
    invalid "a qualifier twice"
  -- The modifiers in an order the sections show (`Quals.inOrder`); `ptxas` takes others.
  else if !Quals.inOrder store mods then
    invalid "the qualifiers are not in an order the section shows"
  else if !weak.isEmpty && (!order.isEmpty || mmio) then invalid "one synchronization is expected"
  else if order.contains (if store then "acquire" else "release") then
    invalid "a synchronization that does not go with this instruction"
  else if store && (mods.any (prefetchSizes.contains ·) || nc || proxy) then
    invalid "a qualifier of a load on a store"
  else if order.contains "volatile" && (!scope.isEmpty || mmio) then
    invalid ".volatile takes no scope"
  else if order.isEmpty && (!scope.isEmpty || mmio) then
    invalid "a scope goes with .relaxed, .acquire or .release"
  else if !order.isEmpty && !order.contains "volatile" && scope.isEmpty then
    invalid "a scope is expected"
  else if mmio && (scope != ["sys"] || !(space == none || space == some .global)) then
    invalid ".mmio goes with the scope .sys and global memory"
  else if !order.isEmpty && (!cops.isEmpty || nc) then
    invalid "cache operators do not go with a synchronization"
  else if !order.isEmpty && !order.contains "volatile" &&
      !(space == none || space == some .global || space == some .shared) then
    invalid "the synchronization does not go with this state space"
  else if order.contains "volatile" && (space == some .const || space == some .param) then
    invalid ".volatile does not go with this state space"
  else if nc && named != ["global"] then invalid ".nc goes with .global"
  -- `ld.global.nc` has the cache operators `.ca`, `.cg` and `.cs`, and no `.weak`
  -- (9.7.10.9).
  else if nc && (!weak.isEmpty || cops.any (["lu", "cv"].contains ·)) then
    invalid "a qualifier that does not go with .nc"
  -- Eviction priorities, the cache hint and the prefetch size are for global memory, by
  -- its name or through generic addressing.
  else if hinted && !(space == none || space == some .global) then
    invalid "cache hints go with global memory"
  -- The syntax has a cache operator or eviction priorities, not both.
  else if evict && !cops.isEmpty then
    invalid "an eviction priority does not go with a cache operator"
  -- `.volatile` takes a prefetch size and no other hint; `.mmio` takes none, and no
  -- vector.
  else if order.contains "volatile" && (evict || policy) then
    invalid "a cache hint that does not go with .volatile"
  else if mmio && (hinted || !vec.isEmpty) then invalid ".mmio takes no cache hint and no vector"
  -- `ld{.ss}.type.proxy::readonly d, [a]`: "may only be used with global state space or
  -- with generic addressing".
  else if proxy && (!weak.isEmpty || !order.isEmpty || mmio || !cops.isEmpty || nc || hinted ||
      !vec.isEmpty || !(space == none || space == some .global)) then
    invalid ".proxy::readonly goes with .global or no state space, a type and nothing else"
  else
    match mods.filter (!known.contains ·) with
    | [name] =>
      match DataType.ofName? name with
      | none   => invalid "not a type"
      | some t =>
        if !memTypes.contains t then invalid "a type the instruction does not have"
        -- "Qualifier `.level2::eviction_priority` is supported if `.vec` is `.v8`" with a
        -- type of 32 bits, or `.v4` with a type of 64 bits.
        else if !l2.isEmpty && !((vec == ["v8"] && t.width == 32) || (vec == ["v4"] && t.width == 64)) then
          invalid "an L2 eviction priority goes with an access of 256 bits"
        else
          let other : Option String :=
            if proxy then some ".proxy::readonly"
            else if !order.isEmpty then some "an access with a synchronization other than .weak"
            else if !cops.isEmpty || nc || hinted then some "cache operators and hints"
            else if named.contains "param::func" then some ".param::func"
            else none
          .ok { space, entry := named.contains "param::entry", type := t,
                needs := named.flatMap spaceFeature ++
                  (if weak.isEmpty then [] else [weakFeature]) ++
                  (if named.isEmpty then [genericFeature] else []),
                vec := vec.head?.map fun v => if v == "v2" then 2 else if v == "v4" then 4 else 8,
                other, policy, cluster := named.contains "shared::cluster",
                evict2 := !l2.isEmpty,
                genericTo :=
                  let keep (c : Bool) (ok : List StateSpace) (l : List StateSpace) :=
                    if c then l.filter ok.contains else l
                  [StateSpace.global, .shared, .local, .const, .param]
                  |> keep (policy || !prefetch.isEmpty || mmio || evict) [.global]
                  -- The loads and stores of 256 bits: "State space is .global or with
                  -- generic addressing where address points to .global state space".
                  |> keep ((vec == ["v8"] && t.width == 32) || (vec == ["v4"] && t.width == 64))
                      [.global]
                  -- `.relaxed`, `.acquire` and `.release`: "May be used with .global,
                  -- .shared spaces or with generic addressing where the address points to
                  -- .global or .shared space" (9.7.10.8, 9.7.10.11).
                  |> keep (order.any (fun o => o == "relaxed" || o == "acquire" || o == "release"))
                      [.global, .shared]
                  |> keep (order.contains "volatile") [.global, .shared, .local]
                  |> keep proxy [.global, .const] }
    | _ => invalid "one type is expected"

/-! ## What evaluating an address does -/

namespace Addr

variable {β : Type} {d : Decls} {id id' : ThreadId}

/-- **The address operand evaluates to an access and an address**, for thread `id`: `eval`
ends with them and leaves the state as it is. -/
def EvalsTo (d : Decls) (id : ThreadId) (space : Option StateSpace) (entry : Bool) (a : Addr)
    (s : Exec) (acc : Access) (addr : Nat) : Prop :=
  Interp.run d id (a.eval space entry) s = .ok ((acc, addr), s)

theorem EvalsTo.behaves {space : Option StateSpace} {entry : Bool} {a : Addr} {s : Exec}
    {acc : Access} {addr : Nat} (h : EvalsTo d id space entry a s acc addr) :
    Interp.Behaves d id (a.eval space entry) s (.ok ((acc, addr), s)) := by
  refine ⟨?_, h⟩
  cases a with
  | var v off =>
    unfold eval
    rw [Interp.admitted_bind]
    refine ⟨Interp.admitted_addrOf _ _, fun r s' _ => ?_⟩
    split
    · exact Interp.admitted_fail _ _
    · rw [Interp.admitted_bind]
      refine ⟨Interp.admitted_ctx _, fun c s'' _ => ?_⟩
      split
      · exact Interp.admitted_fail _ _
      · exact Interp.admitted_pure _ _
  | reg r off =>
    show Interp.Admitted d id ((Sem.read .b64 (.reg r)).bind fun a =>
      Prog.pure (({ space } : Access), (a.toNat + off.toNat) % 2 ^ 64)) s
    rw [Interp.admitted_bind]
    exact ⟨Interp.admitted_read _ _ _ _, fun _ _ _ => Interp.admitted_pure _ _⟩
  | narrow r off =>
    show Interp.Admitted d id ((Sem.read (regType r) (.reg r)).bind fun a =>
      Prog.pure (({ space } : Access), (a.toNat + off.toNat) % 2 ^ 64)) s
    rw [Interp.admitted_bind]
    exact ⟨Interp.admitted_read _ _ _ _, fun _ _ _ => Interp.admitted_pure _ _⟩

/-- What follows the evaluation of an address behaves as it does with the access and the
address. -/
theorem EvalsTo.behaves_bind {space : Option StateSpace} {entry : Bool} {a : Addr} {s : Exec}
    {acc : Access} {addr : Nat} (h : EvalsTo d id space entry a s acc addr)
    (f : Access × Nat → Prog Eff β) (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((a.eval space entry).bind f) s out ↔
      Interp.Behaves d id (f (acc, addr)) s out :=
  Interp.behaves_bind_of_ok h.behaves f out

/-- A variable that has a place evaluates to that place plus the offset. With `entry` the
place must be in parameter memory. Where the instruction names no state space, the sum
must be an address of the memory the variable is in (`Windows.keeps`). -/
theorem evalsTo_var {space : Option StateSpace} {entry : Bool} {v : VarRef} {off : BitVec 64}
    {s : Exec} {th : Thread} {sp : StateSpace} {base : Nat} (hv : d.hasVar v = true)
    (ht : Interp.thread id s = .ok th) (ha : s.machine.addr? id v = some (sp, base))
    (he : (entry && sp != .param) = false)
    (hk : (space.isNone &&
      !s.machine.launch.layout.windows.keeps sp base ((base + off.toNat) % 2 ^ 64)) = false) :
    EvalsTo d id space entry (.var v off) s
      { space := some sp, var := if v.space == .param then some v else none }
      ((base + off.toNat) % 2 ^ 64) := by
  unfold EvalsTo eval
  rw [Interp.run_bind_of_ok _ _ (a := (sp, base)) (s' := s)
    (by rw [Interp.run_addrOf v hv ht, ha])]
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  rw [Interp.run_bind_of_ok _ _ (Interp.run_ctx s)]
  simp only [hk, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A register that reads as an address evaluates to it plus the offset, in the space the
instruction names. -/
theorem evalsTo_reg {space : Option StateSpace} {entry : Bool} {r : RegRef} {off : BitVec 64}
    {s : Exec} {a : BitVec DataType.b64.width} (hr : Interp.Reads d id .b64 (.reg r) s a) :
    EvalsTo d id space entry (.reg r off) s { space } ((a.toNat + off.toNat) % 2 ^ 64) := by
  show Interp.run d id ((Sem.read .b64 (.reg r)).bind fun a =>
      Prog.pure (({ space } : Access), (a.toNat + off.toNat) % 2 ^ 64)) s = _
  rw [Interp.run_bind_of_ok _ _ hr]
  rfl

/-- A register of less than 64 bits that reads as an address evaluates to it, extended with
zeros, plus the offset, in the space the instruction names. -/
theorem evalsTo_narrow {space : Option StateSpace} {entry : Bool} {r : RegRef}
    {off : BitVec 64} {s : Exec} {a : BitVec (regType r).width}
    (hr : Interp.Reads d id (regType r) (.reg r) s a) :
    EvalsTo d id space entry (.narrow r off) s { space } ((a.toNat + off.toNat) % 2 ^ 64) := by
  show Interp.run d id ((Sem.read (regType r) (.reg r)).bind fun a =>
      Prog.pure (({ space } : Access), (a.toNat + off.toNat) % 2 ^ 64)) s = _
  rw [Interp.run_bind_of_ok _ _ hr]
  rfl

/-- An address evaluates to the same where a step begins. -/
theorem EvalsTo.enter {space : Option StateSpace} {entry : Bool} {a : Addr} {s : Exec}
    {acc : Access} {addr : Nat} (h : EvalsTo d id space entry a s acc addr) :
    EvalsTo d id space entry a (Step.enter id' s) acc addr := by
  have he : Step.Enters d id id' (a.eval space entry) s := by
    cases a with
    | var v off =>
      unfold eval
      refine Step.enters_bind (Step.enters_addrOf _ _) fun r s' _ => ?_
      split
      · exact Step.enters_fail _ _
      · refine Step.enters_bind (Step.enters_ctx _) fun c s'' _ => ?_
        split
        · exact Step.enters_fail _ _
        · exact Step.enters_pure _ _
    | reg r off =>
      show Step.Enters d id id' ((Sem.read .b64 (.reg r)).bind fun a =>
        Prog.pure (({ space } : Access), (a.toNat + off.toNat) % 2 ^ 64)) s
      exact Step.enters_bind_pure _ (Step.enters_read _ _ _ _)
    | narrow r off =>
      show Step.Enters d id id' ((Sem.read (regType r) (.reg r)).bind fun a =>
        Prog.pure (({ space } : Access), (a.toNat + off.toNat) % 2 ^ 64)) s
      exact Step.enters_bind_pure _ (Step.enters_read _ _ _ _)
  unfold EvalsTo at h ⊢
  rw [he, h]; rfl

end Addr

end Instructions

end PTX
