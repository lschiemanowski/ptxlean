module

public import PTXLean.Core.Linked.Names
public import PTXLean.Core.Linked.SpecialReg
public import PTXLean.Core.Linked.Features
public import PTXLean.Core.Linked.Basic
public import PTXLean.Core.Linked.Link

/-!
# Linked programs

The executable form of a module, and the step that produces it from the syntax.

* `Linked/SpecialReg.lean`: the predefined registers.
* `Linked/Basic.lean`: resolved operands, the `Decoder` interface, linked functions and modules.
* `Linked/Link.lean`: `link`, which resolves names and decodes instructions.
-/
