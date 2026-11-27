module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `ret`

What the decoder of `PTXLean/Instructions/Ret.lean` says, with one example for each probe
on `ret` of `scripts/probes/instructions.sh`, under the same name.
-/

namespace PTX.Tests.Instructions.Ret

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

-- ret-uni: PART
example : verdict (ins "ret" ["uni"] []) = .undefined := by decide +kernel
example : verdict (ins "ret" [] []) = .accepted := by decide +kernel

/-! ### More forms, valid and malformed

A decoder says `invalid` only of what is not PTX, and `undefined` only of what is. -/

-- ret-operand
example : verdict (ins "ret" [] [r "%r"]) = .invalid := by decide +kernel
-- ret-type
example : verdict (ins "ret" ["u32"] []) = .invalid := by decide +kernel

end PTX.Tests.Instructions.Ret
