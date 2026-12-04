module

public import PTXLean.Core.Config
public import PTXLean.Core.Bits
public import PTXLean.Core.Float
public import PTXLean.Core.Types
public import PTXLean.Core.Syntax
public import PTXLean.Core.Linked
public import PTXLean.Core.Check
public import PTXLean.Core.Memory
public import PTXLean.Core.Thread
public import PTXLean.Core.Machine
public import PTXLean.Core.Prog
public import PTXLean.Core.Effect
public import PTXLean.Core.InstrDef
public import PTXLean.Core.Interp
public import PTXLean.Core.Step
public import PTXLean.Core.Run
public import PTXLean.Core.Trace
public import PTXLean.Core.Logic
public import PTXLean.Core.Trust

/-!
# PTXLean.Core

The core semantics of the PTX ISA: configuration and gating, bit-level values, the float
layer, syntax, state, memory, execution, and the interface instruction definitions are
written against. See `docs/design.md`.

Files under `PTXLean/Core` may import only `PTXLean.Core.*` and Lean's own `Init`, `Std`
and `Lean` (checked by `scripts/check-imports.py`).
-/
