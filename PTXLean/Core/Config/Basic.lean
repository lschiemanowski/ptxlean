module

public import PTXLean.Core.Config.Arch

/-!
# The configuration of a module

What the module header fixes: PTX ISA version, target architecture, address size and
platform options (spec 11.1).
-/

@[expose] public section

namespace PTX

/-- The address size of a module, from `.address_size` (spec 11.1.3). -/
inductive AddrSize where
  | a32
  | a64
deriving DecidableEq, Repr

/-- The number of bits in an address. -/
def AddrSize.bits : AddrSize → Nat
  | .a32 => 32
  | .a64 => 64

/-- The texturing mode named in a `.target` directive. -/
inductive TexMode where
  | unified
  | independent
deriving DecidableEq, Repr

/-- The platform options of a `.target` directive (spec 11.1.2). -/
structure TargetOptions where
  texMode     : Option TexMode := none
  mapF64ToF32 : Bool := false
  debug       : Bool := false
deriving DecidableEq, Repr

/-- The configuration a module is checked and run under. -/
structure Config where
  version     : Version
  arch        : Arch
  /-- The spec's default when `.address_size` is omitted is 32. -/
  addressSize : AddrSize := .a32
  options     : TargetOptions := {}
deriving DecidableEq, Repr

namespace Config

/-- Whether the target name is one the module's version accepts. -/
def targetValid (c : Config) : Bool := c.arch.validAt c.version

/-- The target floor: this formalization gives dynamic semantics only to targets `sm_70` and
later, where the spec's memory consistency model and independent thread scheduling apply
(spec 3.2, 8.1). Modules for older targets can be checked but not run: a launch asks this
of all the code of the module (`LModule.inScope`). -/
def hasSemantics (c : Config) : Bool := 70 ≤ c.arch.canonNum

end Config

end PTX
