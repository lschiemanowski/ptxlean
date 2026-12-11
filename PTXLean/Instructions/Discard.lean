module

public import PTXLean.Instructions.Address

/-!
# `discard` (9.7.10.20)

```
discard{.global}.level [a], size;      .level = { .L2 }
```

"Discard the data at the specified address range and cache level."

| Form | | Checked |
|---|---|---|
| `discard.global.L2 [a], 128` | defined: the 128 bytes from `a` lose their value (below); `a` a 64-bit register or a `.global` variable, with an optional offset | the device: the probe and random programs (below); the decoder against `ptxas` |
| `discard.L2 [a], 128` | defined: the same, with a generic address; `a` a 64-bit register, a `.global` variable or a `.local` variable, with an optional offset | the same |
| either, with 32-bit addressing (`.address_size 32`), or an array element as the address (6.4.2) | **refused** (`unsupported`), as for every instruction with an address (`Instructions/Address.lean`) | |
| another size than 128, a register as the size, no size; no level, `.L1`, a type, a third operand; `.shared`, `.local` or `.const` as the state space; with `.global` a variable of another space; without a state space a `.shared`, `.const` or `.param` variable; with 64-bit addressing a 32-bit register; a constant address; an address without brackets | invalid; `ptxas` agrees ("Immediate addresses allowed only for .local state space", "State space mismatch between instruction and address", for a 32-bit register "Program uses 32-bit address", for a generic `.shared` variable an internal error) | `ptxas` (`scripts/probes/instructions.sh`) |
| `discard.L2.global` | invalid: the syntax has the state space before the level; `ptxas` takes it (`STRICTER`) | `ptxas` |

**What the section says, sentence by sentence, and what the model makes of it.**

* "Semantically, this behaves like a weak write of an unstable indeterminate value: reads of
  memory locations with unstable indeterminate values may return different bit patterns
  each time until the memory is overwritten." The 128 bytes lose their value (`Sem.discard`
  of the core, `Mem.forget`): a later load of one of them asks the oracle, each time, for
  any bit pattern, and two loads may get two; a store gives the bytes it writes a value
  again, and a load of those asks nothing. Bytes outside the range keep their value. In the
  trace the instruction is a weak store of the thread to the 128 bytes, so a load of
  another thread that is not ordered with it is a conflict.
* "This operation hints to the implementation that data in the specified cache `.level` can
  be destructively discarded without writing it back to memory." A hint about the cache,
  which is not part of the state of the model: nothing of it is modelled.
* "The operand size is an integer constant that specifies the length in bytes of the
  address range [a, a + size) to write unstable indeterminate values into. The only
  supported value for the size operand is 128." Another constant is not PTX (`ptxas`
  agrees), and a register is not a constant.
* "If no state space is specified then Generic Addressing is used. If the specified address
  does not fall within the address window of `.global` state space then the behavior is
  undefined." Undefined in the model (the kernel, `Sem.discard`): a generic address in the
  window of another state space, the address of a `.local` variable among them.
* "Supported addressing modes for address operand a are described in Addresses as
  Operands." Those `Instructions/Address.lean` reads, narrowed as `ptxas` has them (the
  table).
* "`a` must be aligned to 128 bytes." The section gives no rule for an address that is not;
  the model gives the program no meaning there (undefined behaviour), as for an access that
  is not aligned, and invents no result. `applypriority` (9.7.10.17) reads the same
  sentence so.

**Open: what the section does not say.** It gives no rule for 128 bytes from an aligned
address of global memory that are not all bytes of one allocation; the model has the
core's rule for any write there, undefined (`Mem.forget` faults). Nor does it say what a
load of the bytes returns beyond "different bit patterns each time": the model allows
every bit pattern, and the oracle chooses it.

**What the device was seen to do, and the model does not take from it.** On an RTX 5090
the loads of a discarded word returned what the buffer held before, in every launch tried
(`scripts/probes/discard.py --observe`; on 2026-12-03, and again by hand on 2026-12-11,
exit status 0; not in the saved logs). The text makes those bytes indeterminate, and the
model keeps the text's meaning. `ptxas -O0` assembles each site, with and without
`.global`, to one `CCTL.E.RML2` (by hand, 2026-12-11). What the cache does is not observed.

**Checked against the device** (RTX 5090, `sm_120`, the module PTX 7.4 for `sm_80`,
assembled by `ptxas -O0`): `scripts/probes/discard.py`, one thread, the cases that do not
depend on bytes without a value, with the model's results for the same kernels in
`Tests/Instructions/Discard.lean`: a store after a `discard` is read back, and the words
beside the 128 bytes keep their value, with `.global` and with a generic address, through
the register with an offset and through another register, and under a guard that holds and
one that does not. The random programs (`genDiscard` of `Harness/InstrFuzz.lean`): both
forms through the host buffer's register at the offset 128, outside the area the programs
read, with a guard one time in four, each followed by stores of zeros over the 128 bytes,
so that the comparison of the buffer at the end reads no byte the text leaves without a
value. They show that a program with `discard` ends as on the device: that no other byte
changes and the thread's later stores win; not what a discarded byte holds. Undefined
behaviour (another window, not aligned) is from the spec only. The feature row against
`ptxas` on every version and target (`scripts/probes/gating.py`).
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

/-- The variables an address may name: with `.global` only a `.global` one; without a
state space also a `.local` one, which `ptxas` takes (and which is undefined when it runs:
its address is in the window of `.local`). -/
def named (sp : Option StateSpace) (p : Addr.Parsed) : Bool :=
  match p.target with
  | .var v => v.space == .global || (sp.isNone && v.space == .local)
  | .reg   => true
  | .imm   => false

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
      else if !named sp p then
        invalid "discard: the address is a register, a .global variable, or without a state space a .local variable"
      else if cfg.addressSize != .a64 then unsupported "discard: 32-bit addressing"
      -- `ptxas`: "Program uses 32-bit address ... conflicting with .address_size 64".
      else if (p.target matches .reg) && p.addr?.isNone then
        invalid "discard: an address register is 64 bits wide"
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
