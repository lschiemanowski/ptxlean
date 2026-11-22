module

public import PTXLean.Core.Syntax.Const
public import PTXLean.Core.Syntax.Instr
public import PTXLean.Core.Syntax.Module
public import PTXLean.Core.Syntax.Init

/-!
# Syntax

A PTX module as written, as a tree (spec chapters 4, 5.4, 6, 7 and 11).

* `Syntax/Const.lean`: constant expressions, their evaluation, and the conversion of a
  constant to the type that uses it.
* `Syntax/Instr.lean`: operands and instruction statements, in a uniform shape that does
  not depend on which instructions exist.
* `Syntax/Module.lean`: declarations, statements, functions and modules.
* `Syntax/Init.lean`: the array shape and the initializer of a declaration.

Turning text into this tree is the parser's job and is outside the core.
-/
