module

public import PTXLean.Core.Types.Basic
public import PTXLean.Core.Types.Operand
public import PTXLean.Core.Types.Float
public import PTXLean.Core.Types.Lemmas

/-!
# Data types

The type vocabulary of PTX (spec 5.2 and 5.4.2) and the rules relating the type of an
instruction to the declared type of its operands (5.2.1, 9.4.1).

* `Types/Basic.lean`: `DataType`, its named instances, lanes.
* `Types/Operand.lean`: `VarType`, compatibility, the relaxed rule of `ld`/`st`/`cvt`.
* `Types/Float.lean`: the floating-point format of each floating-point type.
* `Types/Lemmas.lean`: the laws.
-/
