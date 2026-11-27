module

public import PTXLean.Core.Effect

/-!
# The instruction interface: definitions

The core defines no instruction. An instruction set is supplied from outside, as two
halves over one type `Form` of decoded instructions:

* the **static half**, `Decoder Form` (`Linked/Basic.lean`): how an instruction is decoded
  under a configuration, where its operands are checked against its type, and which
  features a decoded form needs;
* the **dynamic half**, `Semantics Form`: what a decoded form does when a thread executes
  it, as a program over the effects (`Effect/Basic.lean`) whose result says where control
  goes.

Both are stated over `Form`, so they cannot disagree on what was decoded. `InstrSet`
puts them together. How an instruction set is organised inside (one form per opcode, a
table, a sum of forms) is its own business.

The program of a form is a value built from the effects, so it can do nothing the effect
list does not have, and the kernel decides what each effect does (`Interp`). The guard of
an instruction is not part of the form; the kernel handles it.

Not here yet: which threads execute a form together (one thread, a warp, a warpgroup, a
CTA). It comes with the first instruction that is executed by a group.
-/

@[expose] public section

namespace PTX

universe u

/-- The dynamic half of an instruction set: what each decoded form does. -/
structure Semantics (Form : Type u) where
  /-- What a thread does when it executes the form, and where control goes then. -/
  exec : Form → Prog Eff Control

/-- An instruction set: how instructions are decoded and what the decoded forms do. -/
structure InstrSet (Form : Type u) where
  decoder   : Decoder Form
  semantics : Semantics Form

end PTX
