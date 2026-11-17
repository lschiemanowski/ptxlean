module

public import PTXLean.Core.Config
public import PTXLean.Core.Bits
public import PTXLean.Core.Float
public import PTXLean.Core.Types

/-!
# PTXLean.Core

The core semantics of the PTX ISA: configuration and gating, bit-level values, the float
layer, syntax, state, memory, execution, and the interface instruction definitions are
written against. See `docs/design.md`.

Files under `PTXLean/Core` may import only `PTXLean.Core.*` and Lean's own `Init`, `Std`
and `Lean` (checked by `scripts/check-imports.py`).
-/
