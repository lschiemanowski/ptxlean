module

public import PTXLean.Instructions.Address

/-!
# `discard` (9.7.10.20)

**Status: pilot.** "Discard the data at the specified address range and cache level."

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `discard{.global}.L2 [a], 128`, `a` a `.global` variable or a 64-bit register, with an optional offset | 32-bit addressing (`Instructions/Address.lean`) |

"Semantically, this behaves like a weak write of an unstable indeterminate value: reads of
memory locations with unstable indeterminate values may return different bit patterns
each time until the memory is overwritten." So the instruction takes the value of the 128
bytes away (`Eff.discard`, `Mem.forget`): a load of one of them asks the oracle, each
time, and a store gives the bytes it writes a value again. In the trace it is a store of
the thread to the 128 bytes, a weak one.

* "The only supported value for the `size` operand is 128", an integer constant.
* "If the specified address does not fall within the address window of `.global` state
  space then the behavior is undefined": the kernel says so, and also where the bytes are
  not 128 bytes of one region that can be written.
* "`a` must be aligned to 128 bytes": undefined behaviour otherwise.

That the cache may drop the data "without writing it back to memory" is a hint, and no
part of the model.

Follows `ptxas` where it is narrower than the text: without a state space the address is
a register or a `.global` variable. Follows the spec where `ptxas` takes more (STRICTER):
the state space comes before the level.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Discard.lean`); the feature against `ptxas` on every
version and target (`scripts/probes/gating.py`); what a load after it gives on an RTX
5090 is an observation (`scripts/probes/discard.py`), not something to compare with: the
model allows every value.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Discard

/-- `discard{.global}.L2 [a], 128`: the state space the instruction names, and the
address. -/
structure Form where
  space : Option StateSpace
  addr  : Addr
  needs : List Feature
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 7.4", "requires `sm_80` or higher". -/
def feature : Feature := ⟨"discard"⟩

/-- The number of bytes: "the only supported value for the `size` operand is 128". -/
def size : Nat := 128

def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  let space : Option (Option StateSpace) :=
    match i.mods with
    | ["global", "L2"] => some (some .global)
    | ["L2"]           => some none
    | _                => none
  match space, i.operands with
  | none, _ => invalid "discard: the modifiers are .global, if wanted, and the level .L2"
  | some sp, [a, .atom (.imm c)] =>
    (Addr.of a).bind fun p =>
      if c.int?.map (·.1.toNat) != some size then invalid "discard: the size is 128"
      else if !(p.target matches .reg) && !p.goesWith (some .global) then
        invalid "discard: the address is a register or a .global variable"
      -- `ptxas`: "Arguments mismatch" for a register of 32 bits.
      else if (p.target matches .reg) && p.addr?.isNone then
        invalid "discard: an address register is 64 bits wide"
      else if cfg.addressSize != .a64 then unsupported "discard: 32-bit addressing"
      else
        p.get.map fun addr =>
          ⟨sp, addr, if sp.isNone then [genericFeature] else []⟩
  | some _, _ => invalid "discard: an address and the size 128 are expected"

/-- The address can be computed. -/
def Form.typed (f : Form) : Bool := f.addr.typed

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

def features (f : Form) : List Feature := feature :: f.needs

/-- What the instruction does: the address is computed, and the 128 bytes there lose
their value. -/
def exec (f : Form) : Prog Eff Control :=
  (f.addr.eval f.space).bind fun a =>
    if a.2 % size != 0 then
      Sem.undefined (.violated "discard: an address that is not a multiple of 128")
    else (Sem.discard a.1 a.2 size).bind fun _ => .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end Discard

end Instructions

end PTX
