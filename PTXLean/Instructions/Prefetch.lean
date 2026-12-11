module

public import PTXLean.Instructions.Address

/-!
# `prefetch`, `prefetchu` (9.7.10.16)

```
prefetch{.space}.level                            [a];   // prefetch to data cache
prefetch{.global}.level::prefetch_size.valid_addr [a];   // prefetch to L1 data cache
prefetch.global.level::eviction_priority          [a];   // prefetch to data cache
prefetchu.L1  [a];                                       // prefetch to uniform cache
prefetch{.tensormap_space}.tensormap [a];                // prefetch the tensormap

.space =                    { .global, .local };
.level =                    { .L1, .L2 };
.level::prefetch_size =     { .L1::32B };
.level::eviction_priority = { .L2::evict_last, .L2::evict_normal };
.tensormap_space =          { .const, .param };
```

| Form | | Checked |
|---|---|---|
| `prefetch{.global,.local}.L1`, `prefetch{.global,.local}.L2`, and without a state space (generic addressing) | defined: no effect | the device: random programs and `scripts/probes/prefetch.py` |
| `prefetch.global.L2::evict_last`, `prefetch.global.L2::evict_normal` | defined: no effect | the device, as above |
| `prefetchu.L1` | defined: no effect | the device, as above |
| `prefetch{.const,.param}.tensormap` | not defined (`unsupported`): it needs to ask whether a tensor map is at the address | the refusal: the device (`scripts/probes/prefetch.py`) |
| `prefetch{.global}.L1::32B.valid_addr` | not defined (`unsupported`): outside this version | the spec only (PTX 9.4) |

**What the model has of it.** "The prefetch instruction brings the cache line containing
the specified address in global or local memory state space into the specified cache
level"; `prefetchu` into the uniform cache; an eviction priority is one "to be applied on
the prefetched cache line". The caches are not part of the model's state: they are
"performance hints only" (`docs/coverage.md`, 9.7.10, the row of the cache operators and
`prefetch`). So a defined form writes nothing and goes on to the next instruction (`exec`,
`behaves_exec_var`, `behaves_exec_reg`). What it leaves is the state as it was, which is
what a program can see of a prefetch.

**The address.** Of the forms that are defined the section asks nothing of the address
that it would make undefined: it says that "a prefetch to a shared memory location performs
no operation", and of `prefetchu` that "no operation occurs if the address maps to a
const, local, or shared memory location". It gives the one rule that makes an address
undefined to `.valid_addr` alone, which "requires at-least 1B-wide memory location
referred to by address a to be valid for this access. Otherwise, the behavior is
undefined", and that form is not defined here. Nor does a defined form have an access size
for the alignment of 6.4.1: it accesses no bytes. So a defined form has the same meaning
for every address, also one where no memory is or one that is not aligned: the model
invents no undefined behaviour for it, and on the device such addresses leave everything
as it was (the probe). The register that holds the address is read all the same, as the
operand of every instruction is (`Sem.read`): a register that was never written has no
value, and the read of it is undefined behaviour in the core, here as anywhere. The address
is not computed from a variable, and no memory is read.

**The address operand** (`Addr.of`, 6.4.1): a variable, a register of 64 bits, either with
an offset, as for the other memory instructions. A variable goes with the state space
the instruction names (`Parsed.goesWith`): without one, a `.global`, `.shared` or `.local`
variable. Not defined (`unsupported`), as for the other memory instructions: a constant
address (with `.local`), an array element, a register of 32 or 16 bits where the space is
`.local`, and 32-bit addressing. A register of 32 bits with `.global` or a generic address
is invalid, as `ptxas` has it for `ld` under 64-bit addressing (`Parsed.wide`).

Where this follows `ptxas`, which is narrower than the text of the section:
`prefetchu` from the name of a variable takes a `.global` one only ("Non-generic address
is not supported as operand for prefetchu instruction" for a `.shared` or `.local` one),
which is invalid here.

Not defined, for what `ptxas` does with it: a generic `prefetch.L1` or `prefetch.L2` from
the name of a `.shared` or `.local` variable, on which `ptxas` fails with an internal
error (C7901 with `-O0`, C7907 without); through a register that holds such an address it
is defined.

**`.tensormap`** (PTX 8.0, `sm_90`) "brings the cache line containing the specified
address in the `.const` or `.param` memory state space for subsequent use by the
`cp.async.bulk.tensor` instruction": a prefetch of a tensor map, "the opaque tensor-map
object" of 1024 bits (9.7.10.29), which is where the address is. The section gives no
meaning to the form where no tensor map is, and the device does not treat it as a hint
there: on the RTX 5090 a launch fails with "misaligned address" for an address 8 past a
multiple of 64, of `.const` and `.param` memory and generic, and with "an illegal memory
access" where a `.const` prefetch of a tensor map at an address of no memory is followed by
another (`scripts/probes/prefetch.py`, which records these). That it fails for every
address that is not a multiple of 64 (1 to 48 and 96 past one) and not for one that is
(64, 128, 192, 256, 1024) was asked by hand on 2026-12-11, exit status 0, and is in no
saved log. So
the form has a meaning only where a tensor map is at the address, which is to ask whether
bytes are there without reading them: the core cannot (`docs/coverage.md`, 5a, and
`docs/design.md`, 11, for `.valid_addr`). The decoder recognizes the form, with `.const`,
`.param` or no state space, checks its operand as for the other forms, and refuses it by
name. `ptxas` takes a register of 32 bits as a generic address here, which is not invalid
for the decoder.

**`.valid_addr` and `.L1::32B`** (PTX 9.4, `sm_90`): outside this version
(`docs/coverage.md`, 5a; `docs/design.md`, 11): the form needs to ask whether a byte at
the address is "valid for this access" without reading it, which the core cannot. The
decoder recognizes the form, with `.global` or without a state space, and refuses it by
name. `.L1::32B` without `.valid_addr` is invalid: "If specified, the instruction must
satisfy the following conditions: Qualifier `.valid_addr` must be specified". The local
`ptxas` (CUDA 13.2) knows no PTX above 9.2: the form is from the spec only.

**Modifiers** stand in the order of the syntax lines: the state space first. `ptxas` takes
the level before the state space, an eviction priority without `.global` or before it, and
the state space after `.tensormap`, which are invalid here (`STRICTER`,
`units/9.7.10.16.marks`).

**Versions and targets** (`Instructions/Features.lean`): `prefetch` and `prefetchu` from
PTX 2.0 on `sm_20` (`feature`), with an eviction priority from 7.4 on `sm_80`
(`evictFeature`), `.tensormap` from 8.0 on `sm_90` (`tensormapFeature`), and `.valid_addr`
with `.L1::32B` from 9.4 on `sm_90` (`validAddrFeature`); the last two are named by no
defined form. A form without a state space also names generic addressing (PTX 2.0,
`sm_20`). The probe asks `ptxas` the defined forms where the section has them and where it
does not (from PTX 7.0, where the range of the project starts); before 7.0 the rows are
from the spec only.

**A guard** is the core's: under one that does not hold, the instruction does nothing in
the model, as on the device, where it does nothing that can be seen either.

**What the device can show.** On an RTX 5090 (`sm_120`) a program can show that the
registers and the memory are as without the instruction (`scripts/probes/prefetch.py`,
random programs); it cannot show the cache, and nothing is claimed of it.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Prefetch

/-- Which cache, and what for: the modifiers of a defined form after its state space. -/
inductive Hint where
  /-- `.L1` -/
  | l1
  /-- `.L2` -/
  | l2
  /-- `.L2::evict_last` -/
  | evictLast
  /-- `.L2::evict_normal` -/
  | evictNormal
  /-- `.tensormap`: recognized, and refused (`parse`). -/
  | tensormap
  /-- `prefetchu.L1`: the uniform cache. -/
  | uniform
deriving DecidableEq, Repr

/-- A defined form: the hint, the state space the instruction names, the address, and what
its spelling needs to be available beside the instruction. -/
structure Form where
  hint  : Hint
  space : Option StateSpace
  addr  : Addr
  needs : List Feature
deriving DecidableEq, Repr

/-- "`prefetch` and `prefetchu` require `sm_20` or higher"; "Introduced in PTX ISA version
2.0". -/
def feature : Feature := ⟨"prefetch"⟩

/-- "Support for `.level::eviction_priority` qualifier introduced in PTX ISA version 7.4",
"requires `sm_80` or higher". -/
def evictFeature : Feature := ⟨"prefetch eviction priority"⟩

/-- "Support for the `.tensormap` qualifier is introduced in PTX ISA version 8.0",
"requires `sm_90` or higher". -/
def tensormapFeature : Feature := ⟨"prefetch.tensormap"⟩

/-- "Support for `.valid_addr` and `.L1::32B` qualifiers introduced in PTX ISA version
9.4", "requires `sm_90` or higher". No defined form names it: the form is outside this
version. -/
def validAddrFeature : Feature := ⟨"prefetch.valid_addr"⟩

/-- What the modifiers say: a defined form's hint, the state space, and the features of
the hint; or that the form is the one with `.valid_addr` (`none` for the hint). -/
def mods (opcode : String) (ms : List String) :
    Option (Option Hint × Option StateSpace × List Feature) :=
  if opcode == "prefetchu" then
    match ms with
    | ["L1"] => some (some .uniform, none, [])
    | _      => none
  else
    match ms with
    | ["L1"]                         => some (some .l1, none, [])
    | ["L2"]                         => some (some .l2, none, [])
    | ["global", "L1"]               => some (some .l1, some .global, [])
    | ["global", "L2"]               => some (some .l2, some .global, [])
    | ["local", "L1"]                => some (some .l1, some .local, [])
    | ["local", "L2"]                => some (some .l2, some .local, [])
    | ["global", "L2::evict_last"]   => some (some .evictLast, some .global, [evictFeature])
    | ["global", "L2::evict_normal"] => some (some .evictNormal, some .global, [evictFeature])
    | ["tensormap"]                  => some (some .tensormap, none, [tensormapFeature])
    | ["const", "tensormap"]         => some (some .tensormap, some .const, [tensormapFeature])
    | ["param", "tensormap"]         => some (some .tensormap, some .param, [tensormapFeature])
    | ["L1::32B", "valid_addr"]           => some (none, none, [validAddrFeature])
    | ["global", "L1::32B", "valid_addr"] => some (none, some .global, [validAddrFeature])
    | _ => none

def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  match mods i.opcode i.mods, i.operands with
  | none, _ =>
    invalid s!"{i.opcode}: the modifiers are those of a syntax line of 9.7.10.16, in its order"
  | some (h, sp, fs), [a] =>
    (Addr.of a).bind fun p =>
      if !p.goesWith sp then
        invalid s!"{i.opcode}: the state space of the variable is not that of the instruction"
      -- `ptxas`, as for `ld`: "Program uses 32-bit address ... which is conflicting with
      -- .address_size 64"; not for `.tensormap`, where it takes a generic address in a
      -- register of 32 bits (which is not defined here, `Parsed.get`).
      else if h != some .tensormap && !p.wide sp then
        invalid s!"{i.opcode}: an address register of 32 bits with .global or a generic address"
      -- `ptxas`: "Non-generic address is not supported as operand for prefetchu
      -- instruction" for the name of a `.shared` or `.local` variable.
      else if h == some .uniform && !(p.target matches .reg) && !p.goesWith (some .global) then
        invalid "prefetchu: the address is a register or a .global variable"
      else
        match h with
        | none =>
          unsupported "prefetch.L1::32B.valid_addr: outside this version (docs/coverage.md, 5a): it needs to ask whether the bytes at the address are valid without reading them"
        | some h =>
          if h == .tensormap then
            unsupported "prefetch.tensormap: it has a meaning only where a tensor map is at the address, in .const or .param memory; the core cannot ask whether bytes are there without reading them (docs/coverage.md, 5a, as for .valid_addr), and on the device a prefetch of a tensor map at an address of no memory makes the launch fail"
          else if cfg.addressSize != .a64 then unsupported s!"{i.opcode}: 32-bit addressing"
          else if (h == .l1 || h == .l2) && sp.isNone &&
              (match p.target with
               | .var v => v.space == .shared || v.space == .local
               | _ => false) then
            unsupported "prefetch: a generic address formed from the name of a .shared or .local variable, on which ptxas fails with an internal error (C7901)"
          else
            p.get.map fun addr =>
              ⟨h, sp, addr, fs ++ (if sp.isNone then [genericFeature] else [])⟩
  | some _, _ => invalid s!"{i.opcode}: one address operand is expected"

/-- The address can be computed. -/
def Form.typed (f : Form) : Bool := f.addr.typed

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

/-- What the claims of the decoder: `prefetch` and `prefetchu`. -/
def claims (i : LInstr) : Bool := i.opcode == "prefetch" || i.opcode == "prefetchu"

def features (f : Form) : List Feature := feature :: f.needs

/-- What a form does: the register that holds the address is read; nothing is written, and
no memory is read. Control goes on to the next instruction. -/
def exec (f : Form) : Prog Eff Control :=
  match f.addr with
  | .var _ _ => .pure .next
  | .reg r _ => (Sem.read .b64 (.reg r)).bind fun _ => .pure .next
  | .narrow r _ => (Sem.read (Addr.regType r) (.reg r)).bind fun _ => .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-- **What a prefetch does**, with the address a variable: nothing changes, and control
goes on to the next instruction. -/
theorem behaves_exec_var {d : Decls} {id : ThreadId} {s : Exec} {f : Form} {v : VarRef}
    {off : BitVec 64} (h : f.addr = .var v off) :
    Interp.Behaves d id (exec f) s (.ok (.next, s)) := by
  unfold exec; rw [h]; exact Interp.behaves_pure _ _

/-- **What a prefetch does**, with the address in a register of 64 bits: if the register
reads as some value, nothing changes, and control goes on to the next instruction. -/
theorem behaves_exec_reg {d : Decls} {id : ThreadId} {s : Exec} {f : Form} {r : RegRef}
    {off : BitVec 64} {x : BitVec DataType.b64.width} (h : f.addr = .reg r off)
    (hr : Interp.Reads d id .b64 (.reg r none) s x) :
    Interp.Behaves d id (exec f) s (.ok (.next, s)) := by
  unfold exec; rw [h]
  show Interp.Behaves d id ((Sem.read .b64 (.reg r none)).bind fun _ => Prog.pure Control.next) s _
  rw [hr.behaves_bind]
  exact Interp.behaves_pure _ _

end Prefetch

end Instructions

end PTX
