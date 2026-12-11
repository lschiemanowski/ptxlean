module

public import PTXLean.Instructions.Address

/-!
# `applypriority` (9.7.10.17)

"Apply the cache eviction priority to the specified address in the specified cache level."

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `applypriority{.global}.L2::evict_normal [a], 128`, `a` a 64-bit register, a `.global` variable, or without `.global` also a `.local` variable, with an optional offset | 32-bit addressing (`Instructions/Address.lean`); an array element as the address (6.4.2) |

**No effect.** The caches and the eviction priority of a line are not part of the state of
the model (`docs/coverage.md`, the row on cache operators: "performance hints only"). A
defined `applypriority` changes no register and no memory, makes no operation of the
trace, and goes on. What the section asks of its operands still holds:

* "If no state space is specified then Generic Addressing is used. If the specified
  address does not fall within the address window of `.global` state space then the
  behavior is undefined." With `.global` the address is one of global memory. Without, a
  generic address is in the window of `.global` where it is in no other window
  (`Windows.resolve`; global memory has no window of its own in the core), and the
  address of a `.local` variable is not.
* "`a` must be aligned to 128 bytes": undefined behaviour otherwise, as for `discard`.
  The window is asked first, so that what is aligned is an address of global memory.
* "The only supported value for the size operand is 128", an integer constant: another
  value is not PTX (`ptxas`: "unexpected value ..., expected to be 128").

The section gives no rule for 128 bytes that are not all memory of the program, and the
model has none: unlike `discard`, which writes the bytes, `applypriority` reads and writes
nothing, so an aligned address of global memory is all it asks.

Follows `ptxas` where it is narrower than the text: without a state space the address is a
register, a `.global` variable or a `.local` variable (`ptxas` refuses a `.const` or a
`.param` variable, and fails on a `.shared` one with an internal error); with `.global` a
register or a `.global` variable; an address register is 64 bits wide (with a 32-bit one
`ptxas` stops: "32-Bit ABI ... is not supported on sm_90 or higher architectures"); a
constant address is refused ("Immediate addresses allowed only for .local state space").
Follows the spec where `ptxas` takes more (STRICTER): `.global` comes before the level.

`discard` (9.7.10.20) has the same conditions and is treated alike, with one difference:
its decoder refuses a `.local` variable without a state space, which `ptxas` takes for both
instructions; here it is accepted, and undefined when it runs.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example for
each probe in `Tests/Instructions/Applypriority.lean`); against an RTX 5090
(`scripts/probes/applypriority.py`) that the registers and the memory are as without the
instruction, for both forms, through a register with and without an offset, through a
`.global` variable, and under a guard and its complement; the random programs have both
forms through the host buffer's register. What the device does to its cache is not
observed, and the probe claims nothing of it. The probe was run in the gate with `-O0`, and
by hand on 2026-12-11 with `-O0` and with `-O3` (exit status 0 both times). Undefined behaviour
is from the spec only.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Applypriority

/-- `applypriority{.global}.L2::evict_normal [a], 128`: the state space the instruction
names, and the address. -/
structure Form where
  space : Option StateSpace
  addr  : Addr
  needs : List Feature
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 7.4", "requires `sm_80` or higher". -/
def feature : Feature := ⟨"applypriority"⟩

/-- The number of bytes: "the only supported value for the size operand is 128". -/
def size : Nat := 128

/-- The variables an address may name: with `.global` only a `.global` one; without a
state space also a `.local` one, which `ptxas` takes (a `.shared` one it fails on). -/
def named (sp : Option StateSpace) (p : Addr.Parsed) : Bool :=
  match p.target with
  | .var v => v.space == .global || (sp.isNone && v.space == .local)
  | .reg   => true
  | .imm   => false

def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  let space : Option (Option StateSpace) :=
    match i.mods with
    | ["global", "L2::evict_normal"] => some (some .global)
    | ["L2::evict_normal"]           => some none
    | _                              => none
  match space, i.operands with
  | none, _ => invalid "applypriority: the modifiers are .global, if wanted, and .L2::evict_normal"
  | some sp, [a, .atom (.imm c)] =>
    (Addr.of a).bind fun p =>
      if c.int?.map (·.1.toNat) != some size then invalid "applypriority: the size is 128"
      else if !named sp p then
        invalid "applypriority: the address is a register, a .global variable, or without a state space a .local variable"
      -- `ptxas`: "32-Bit ABI ... is not supported" for a register of 32 bits.
      else if (p.target matches .reg) && p.addr?.isNone then
        invalid "applypriority: an address register is 64 bits wide"
      else if cfg.addressSize != .a64 then unsupported "applypriority: 32-bit addressing"
      else
        p.get.map fun addr =>
          ⟨sp, addr, if sp.isNone then [genericFeature] else []⟩
  | some _, _ => invalid "applypriority: an address and the size 128 are expected"

/-- The address can be computed. -/
def Form.typed (f : Form) : Bool := f.addr.typed

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

def features (f : Form) : List Feature := feature :: f.needs

/-- The address is one of global memory: with `.global`, or a `.global` variable, always;
a generic address where no other window has it (6.4.1.1, `Windows.resolve`). -/
def global? (w : Windows) (acc : Access) (addr : Nat) : Bool :=
  match acc.space with
  | some s => s == .global
  | none   => (w.resolve addr).1 == .global

/-- What the instruction does: the address is computed, and where it is an address of
global memory aligned to 128 bytes, nothing else happens. -/
def exec (f : Form) : Prog Eff Control :=
  (f.addr.eval f.space).bind fun a => Sem.ctx.bind fun c =>
    if !global? c.windows a.1 a.2 then
      Sem.undefined (.violated "applypriority of an address that is not in global memory")
    else if a.2 % size != 0 then
      Sem.undefined (.violated "applypriority: an address that is not a multiple of 128")
    else .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end Applypriority

end Instructions

end PTX
