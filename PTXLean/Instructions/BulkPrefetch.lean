module

public import PTXLean.Instructions.Address
public import PTXLean.Instructions.CpAsync

/-!
# `cp.async.bulk.prefetch` (9.7.10.28.4.3)

"Provides a hint to the system to initiate the asynchronous prefetch of data to the cache."

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `cp.async.bulk.prefetch.L2.global [srcMem], size`, `srcMem` a `.global` variable or a register of 64 or 32 bits, with an optional offset; `size` a register of 32 bits or a constant | `.L2::cache_hint` with a `cache_policy` operand, whatever it holds: the model cannot tell for which policies the instruction is the section's, and the device stops for some (`docs/deviations.md`, D41) |
| `cp.async.bulk.prefetch.L2.global.L2::evict_last [srcMem], size`, the same operands (PTX 9.4, `sm_107f`: from the spec only) | an address register of 16 or 8 bits (D31); 32-bit addressing; an array element as the address (`Instructions/Address.lean`) |

**No effect.** The caches are not part of the state of the model (`docs/coverage.md`, the
row on cache operators and prefetch: "performance hints only"). A defined
`cp.async.bulk.prefetch` changes no register and no memory, makes no operation of the
trace, and goes on. What the section asks of its operands still holds:

* "in `.src` statespace", `.src = { .global }`: the address is one of global memory. With
  `.global` named, a variable of another state space is not PTX.
* "The address `srcMem` must be aligned to 16 bytes": undefined behaviour otherwise, as for
  `cp.async.bulk` (9.7.10.28.4.1).
* "The 32-bit operand `size` specifies the amount of memory to be prefetched in terms of
  number of bytes. `size` must be a multiple of 16. If the value is not a multiple of 16,
  then the behavior is undefined." A register of 32 bits whose value is not a multiple of 16
  is undefined when the instruction executes. A constant that is not, `ptxas` refuses
  ("expected to be multiple of 16"), and one outside 0 to 2^20 - 16 too ("expected to be in
  range [0..1048560]"): the decoder follows it and says invalid, as for `cp.async.bulk`
  (`CpAsync.oddConstant`).
* `.L2::evict_last`: "specifies the eviction priority to be applied for the prefetched
  cache line", a property of the cache, so the form is the plain one with a feature of its
  own.

**What is open.** The section gives no rule for bytes that are not memory of the program,
and the model has none: the instruction reads nothing into the thread and writes nothing,
so an aligned address and a size that is a multiple of 16 are all it asks. Nor for a
register `size` above 2^20 - 16, where the constant is refused. "`cp.async.bulk.prefetch`
is treated as a weak memory operation in the Memory Consistency Model": it gives the thread
no value and writes nothing, and the model makes no operation of it in the trace; so the
trace does not show a prefetch of bytes that another thread writes without order to it.

**The cache policy.** "The 64-bit operand `cache_policy` specifies the cache eviction policy
that may be used during the memory access. `cache_policy` is a hint to the cache subsystem
and may not always be respected. It is treated as a performance hint only." The section
gives no rule for bits that `createpolicy` (9.7.10.21) did not write. The model gives the
bits of a policy no meaning and cannot tell where the bits of a 64-bit register came from, so
it cannot say for which registers the instruction is the section's; and on the RTX 5090 some
policies stop the launch with an illegal instruction (of the values tried, those with bit 59
set; D41, which is under "Where the spec is silent"). So the forms with a `cache_policy`
operand are not defined, whatever the register holds, and those without one are. The
decoder first says what of such a form is not PTX: the
policy is a register of 64 bits of integer or bit type or an integer constant
(`isPolicy`), and `.L2::cache_hint` is written with it and it with `.L2::cache_hint` only
("When the optional argument `cache_policy` is specified, the qualifier
`.level::cache_hint` is required"; without the policy `ptxas` refuses the qualifier, which
the syntax line has as optional: the decoder follows `ptxas`).

Follows `ptxas` where it is narrower than the text: `.L2::cache_hint` without a policy is
invalid (above); a constant size as above; the address is a register or a `.global`
variable; an address register of 32 bits is extended with zeros (6.4.1; `ptxas` takes it
here, where it refuses it for `ld.global`); a constant address is refused ("Immediate
addresses allowed only for .local state space"). Follows the spec where `ptxas` takes more
(STRICTER): the modifiers in the order of the syntax line, `.L2` before `.global` and the
state space before `.L2::cache_hint` (`ptxas` takes `.global.L2` and
`.L2.L2::cache_hint.global`).

The other instructions of the `cp.async` family are in `Instructions/CpAsync.lean`; the
decoder table gives every `cp` that names `.prefetch` to this file (`claims`), except the
bulk tensor prefetch (`cp.async.bulk.prefetch.tensor`, 9.7.10.28.5.5), which stays with
`CpAsync.lean`. Before, `CpAsync.lean` refused them all by name with every other
`cp.async.bulk`; for the forms that do not name `.prefetch` nothing changes.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example for
each probe in `Tests/Instructions/BulkPrefetch.lean`); against an RTX 5090
(`scripts/probes/bulk-prefetch.py`) that the registers and the memory are as without the
instruction, for the plain form through five addresses (two of them registers, one that
differs from thread to thread), with three constant sizes and a register, under no guard, a
guard and its complement, and beyond the memory of the program; and the policies of D41. The
random programs have the plain form through the host buffer's register. What the device
does to its cache is not observed, and the probe claims nothing of it. The probe was run in
the gate with `-O0`, and by hand on 2026-12-11 with `-O3` (exit status 0). `.L2::evict_last` is
of PTX 9.4 and `sm_107f`, which neither the local `ptxas` (PTX 9.2 at most) nor the RTX 5090
(`sm_120`) has: it is from the spec only. Undefined behaviour is from the spec only.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace BulkPrefetch

/-- `cp.async.bulk.prefetch.L2.global{.L2::evict_last} [srcMem], size`: the address, the
size, and whether the eviction priority is named. -/
structure Form where
  addr      : Addr
  size      : LAtom
  evictLast : Bool
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 8.0", "requires `sm_90` or higher". -/
def feature : Feature := ⟨"cp.async.bulk.prefetch"⟩

/-- "Support for `.level::eviction_priority` qualifier introduced in PTX ISA version 9.4",
"supported on ... `sm_107f` or higher in the same family". -/
def evictLastFeature : Feature := ⟨"cp.async.bulk.prefetch.L2::evict_last"⟩

/-- The instruction is this one: `cp` with `.prefetch`, and not the tensor prefetch
(9.7.10.28.5.5), which is written `cp.async.bulk.prefetch.tensor`. No other instruction of
the family names `.prefetch`, so a `cp` with it in another place is a misspelling of this
one, and this decoder says it is not PTX. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "cp" && i.mods.contains "prefetch" &&
    i.mods.take 4 != ["async", "bulk", "prefetch", "tensor"]

/-- What the modifiers say: the plain form, `.L2::cache_hint`, or `.L2::evict_last`. -/
inductive Mods where
  | plain
  | hint
  | evictLast
deriving DecidableEq

def mods? : List String → Option Mods
  | ["async", "bulk", "prefetch", "L2", "global"]                   => some .plain
  | ["async", "bulk", "prefetch", "L2", "global", "L2::cache_hint"] => some .hint
  | ["async", "bulk", "prefetch", "L2", "global", "L2::evict_last"] => some .evictLast
  | _                                                               => none

def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  match mods? i.mods, i.operands with
  | none, _ =>
    invalid "cp.async.bulk.prefetch: the modifiers are .async.bulk.prefetch.L2.global, and \
      .L2::cache_hint or .L2::evict_last if wanted, in this order"
  | some m, a :: .atom size :: more =>
    if !(match m, more with
        | .hint, [p] => isPolicy p
        | .hint, _   => false
        | _,     []  => true
        | _,     _   => false) then
      invalid "cp.async.bulk.prefetch: a cache policy, a register of 64 bits or an integer \
        constant, with .L2::cache_hint and only with it"
    else
      (Addr.of a).bind fun p =>
        if !p.goesWith (some .global) then
          invalid "cp.async.bulk.prefetch: the address is a register or a .global variable"
        else if !(isValue size && Sem.canRead .u32 size) then
          invalid "cp.async.bulk.prefetch: the size is a register of 32 bits or a constant"
        else if CpAsync.oddConstant size then
          invalid "cp.async.bulk.prefetch: a constant size that is not a multiple of 16 from 0 \
            to 2^20 - 16"
        else if m == .hint then
          unsupported "cp.async.bulk.prefetch.L2::cache_hint: the section gives no rule for \
            bits of a cache policy that createpolicy did not write, the model cannot tell which \
            registers hold a policy, and the device stops for some (D41)"
        else if cfg.addressSize != .a64 then
          unsupported "cp.async.bulk.prefetch: 32-bit addressing"
        else
          p.getNarrow.map fun addr => ⟨addr, size, m == .evictLast⟩
  | some _, _ => invalid "cp.async.bulk.prefetch: an address and a size are expected"

/-- The address can be computed and the size read as 32 bits. -/
def Form.typed (f : Form) : Bool := f.addr.typed && Sem.canRead .u32 f.size

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

def features (f : Form) : List Feature :=
  feature :: (if f.evictLast then [evictLastFeature] else [])

/-- What the instruction does: the address is computed and the size read; where the
address is aligned to 16 and the size a multiple of 16, nothing else happens. -/
def exec (f : Form) : Prog Eff Control :=
  (f.addr.eval (some .global)).bind fun a =>
    (Sem.read .u32 f.size).bind fun n =>
      if a.2 % 16 != 0 then
        Sem.undefined (.violated "cp.async.bulk.prefetch: an address that is not a multiple of 16")
      else if n.toNat % 16 != 0 then
        Sem.undefined (.violated "cp.async.bulk.prefetch: a size that is not a multiple of 16")
      else .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end BulkPrefetch

end Instructions

end PTX
