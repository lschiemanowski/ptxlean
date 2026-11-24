module

import Tests.Core.Config
import Tests.Core.Bits
import Tests.Core.Types
import Tests.Core.Float
import Tests.Core.FloatGpu
import Tests.Core.Syntax
import Tests.Core.Linked
import Tests.Core.Variables
import Tests.Core.Memory
import Tests.Core.Thread
import Tests.Core.Machine

/-!
# Tests

Checked examples for the libraries. They live outside `PTXLean/` so that they can keep growing
after the core is locked. Building this library runs them.
-/
