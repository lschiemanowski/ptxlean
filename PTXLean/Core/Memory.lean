module

public import PTXLean.Core.Memory.Basic
public import PTXLean.Core.Memory.Address
public import PTXLean.Core.Memory.Lemmas
public import PTXLean.Core.Memory.Regions
public import PTXLean.Core.Memory.Layout
public import PTXLean.Core.Memory.Image
public import PTXLean.Core.Memory.Mbarrier

/-!
# Memory

Byte storage, addresses and the layout of a module's variables (spec 5.1, 5.4, 6.4, 8.2).

* `Memory/Basic.lean`: `Mem`, the memory of one state space as allocated regions; access
  with bounds, write protection and alignment.
* `Memory/Address.lean`: generic addresses and the windows that resolve them.
* `Memory/Lemmas.lean`: the laws clients reason with.
* `Memory/Regions.lean`: an access that ends and the region it falls in.
* `Memory/Layout.lean`: where the static variables are, as an input with conditions, and
  the initial memory image of a module.
* `Memory/Image.lean`: what the initial memory image guarantees.
* `Memory/Mbarrier.lean`: the `mbarrier` object, which lives at an address of shared memory
  and is not in its bytes, and what each operation does to it.

Which memories exist, and who owns them, is the machine state (`PTXLean.Core.Machine`).
-/
