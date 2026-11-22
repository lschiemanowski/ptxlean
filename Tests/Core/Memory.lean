module

import PTXLean.Core
import Tests.Core.Syntax
import Tests.Core.Linked
import Tests.Core.Variables

/-!
# Checked examples for `PTXLean.Core.Memory`

Access to a memory, generic addresses, and what makes a layout admissible. The initial
memory of a module is compared with what `ptxas` stores in `Tests/Core/Variables.lean`.
-/

namespace PTX.Tests.Memory

open PTX.Tests.Linked PTX.Tests.Variables DataType

deriving instance DecidableEq for Except

/-! ### Access -/

/-- Sixteen zero bytes from address 32 on, and four read-only bytes at 64. -/
def mem : Mem where
  regions := [Region.zeros 32 16, { base := 64, bytes := #[1, 2, 3, 4], writable := false }]

example : mem.WellFormed := by decide +kernel

/-- What is loaded after a store, or the fault of either. -/
def roundTrip (m : Mem) (addr n : Nat) (v : BitVec (8 * n)) (from_ k : Nat) :
    Except Fault (BitVec (8 * k)) :=
  (m.store addr n v).bind fun m => m.load from_ k

-- A value comes back, and its bytes are stored least significant first.
example : roundTrip mem 36 4 0x11223344 36 4 = .ok 0x11223344 := by decide +kernel
example : roundTrip mem 36 4 0x11223344 36 1 = .ok 0x44 := by decide +kernel
example : roundTrip mem 36 4 0x11223344 38 2 = .ok 0x1122 := by decide +kernel
example : roundTrip mem 36 4 0x11223344 32 8 = .ok 0x1122334400000000 := by decide +kernel
-- Other bytes keep their value.
example : roundTrip mem 36 4 0x11223344 40 4 = .ok 0 := by decide +kernel
example : mem.load 64 4 = .ok 0x04030201 := by decide +kernel

-- Outside every region, and across the end of one.
example : mem.load 16 4 = .error (.unmapped 16 4) := by decide +kernel
example : mem.load 48 4 = .error (.unmapped 48 4) := by decide +kernel
example : mem.load 32 32 = .error (.unmapped 32 32) := by decide +kernel
example : mem.load 44 4 = .ok 0 := by decide +kernel
-- Two regions that touch are still two objects: no access spans both.
example : ((mem.alloc (Region.zeros 48 16)).map fun m => m.load 32 32)
    = some (.error (.unmapped 32 32)) := by decide +kernel
-- But an access that lies wholly in the second is an access to the second, whatever the
-- address was computed from: the memory does not know that 48 was reached from 32.
example : ((mem.alloc (Region.zeros 48 16)).map fun m => m.load (32 + 16) 4)
    = some (.ok 0) := by decide +kernel
-- An address that is not a multiple of the access size (6.4.1).
example : mem.load 34 4 = .error (.misaligned 34 4) := by decide +kernel
example : mem.load 34 2 = .ok 0 := by decide +kernel
example : (mem.store 33 2 0).toOption = none := by decide +kernel
-- A read-only region.
example : (mem.store 64 4 0).toOption = none := by decide +kernel
example : (mem.store 64 4 0) = .error (.readOnly 64 4) := by decide +kernel

-- A new region must not overlap one that is there.
example : (mem.alloc (Region.zeros 40 16)).isSome = false := by decide +kernel
example : (mem.alloc (Region.zeros 48 16)).isSome = true := by decide +kernel
-- After a region is freed, its addresses are unmapped.
example : (mem.free 32).load 32 4 = .error (.unmapped 32 4) := by decide +kernel

/-! ### Generic addresses

With the windows of `Tests/Core/Variables.lean`: `.const` at `0x10000`, `.local` at
`0x20000`, `.shared` at `0x30000`, the kernel parameters at `0x40000`. -/

example : windows.wellFormed 64 = true := by decide +kernel
example : windows.wellFormed 16 = false := by decide +kernel

example : windows.resolve 0x10008 = (.const, 8) := by decide +kernel
example : windows.resolve 0x2fff0 = (.local, 0xfff0) := by decide +kernel
example : windows.resolve 0x30000 = (.shared, 0) := by decide +kernel
example : windows.resolve 0x40010 = (.param, 0x10) := by decide +kernel
-- Outside the windows an address is global, also right after one.
example : windows.resolve 0x41000 = (.global, 0x41000) := by decide +kernel
example : windows.resolve 0x100000 = (.global, 0x100000) := by decide +kernel

-- `cvta` and back.
example : windows.generic? .shared 0x40 = some 0x30040 := by decide +kernel
example : windows.generic? .global 0x100000 = some 0x100000 := by decide +kernel
example : windows.generic? .reg 0 = none := by decide +kernel
example : windows.toSpace? .shared 0x30040 = some 0x40 := by decide +kernel
example : windows.toSpace? .const 0x30040 = none := by decide +kernel

-- `isspacep`: the global window holds the kernel parameters too.
example : windows.inSpace .shared 0x30040 = true := by decide +kernel
example : windows.inSpace .global 0x30040 = false := by decide +kernel
example : windows.inSpace .global 0x40010 = true := by decide +kernel
example : windows.inSpace .param 0x40010 = true := by decide +kernel

-- The window of the kernel parameters is part of the global window
-- (`scripts/probes/param-window.ptx`): `cvta.to.global` leaves an address in it unchanged,
-- and an access with `.global` through it reads the parameter.
example : windows.toSpace? .global 0x40010 = some 0x40010 := by decide +kernel
example : windows.toSpace? .param 0x40010 = some 0x10 := by decide +kernel
example : windows.toSpace? .global 0x100000 = some 0x100000 := by decide +kernel
example : windows.toSpace? .global 0x30040 = none := by decide +kernel
example : windows.route .global 0x40010 = (.param, 0x10) := by decide +kernel
example : windows.route .global 0x100000 = (.global, 0x100000) := by decide +kernel
example : windows.route .param 0x10 = (.param, 0x10) := by decide +kernel
example : windows.route .shared 0x40 = (.shared, 0x40) := by decide +kernel
-- Whenever the test for a state space succeeds, the conversion is defined.
example : [StateSpace.const, .global, .local, .param, .shared].all (fun s =>
    [0x10010, 0x20010, 0x30040, 0x40010, 0x41000, 0x100000].all fun a =>
      (windows.toSpace? s a).isSome == windows.inSpace s a) = true := by decide +kernel

-- Windows that overlap, or one that does not start at a multiple of 16, are not well formed.
example : ({ windows with shared := ⟨0x2ff00, 0x1000⟩ } : Windows).wellFormed 64 = false := by
  decide +kernel
example : ({ windows with shared := ⟨0x30008, 0x1000⟩ } : Windows).wellFormed 64 = false := by
  decide +kernel

/-! ### Layouts

A module with a `.global .u32 x[4]`, a `.global .u64 p` and a `.const .u16 c[2]`. -/

def items : List Item :=
  [gl u32 "x" [some 4], gl u64 "p", .var (var .const u16 "c" [some 2])]

/-- Whether a layout with these placements for `x`, `p` and `c` is admissible. -/
def ok (x p c : Placement) : Option Bool :=
  (checked items).map fun m => ({ windows, vars := [x, p, c] } : Layout).admissible m

example : ok ⟨0x100000, 16⟩ ⟨0x100010, 8⟩ ⟨0, 4⟩ = some true := by decide +kernel
-- Any order and any gaps will do.
example : ok ⟨0x200040, 16⟩ ⟨0x100010, 8⟩ ⟨0x80, 4⟩ = some true := by decide +kernel
-- Two variables of one state space overlap.
example : ok ⟨0x100000, 16⟩ ⟨0x100008, 8⟩ ⟨0, 4⟩ = some false := by decide +kernel
-- Variables of different state spaces may have the same offset: `x` and `c` at `0x1000`.
example : ok ⟨0x1000, 16⟩ ⟨0x100010, 8⟩ ⟨0x1000, 4⟩ = some true := by decide +kernel
-- Not at a multiple of the alignment: `p` is a `.u64`.
example : ok ⟨0x100000, 16⟩ ⟨0x100014, 8⟩ ⟨0, 4⟩ = some false := by decide +kernel
-- Not the size the declaration gives.
example : ok ⟨0x100000, 12⟩ ⟨0x100010, 8⟩ ⟨0, 4⟩ = some false := by decide +kernel
-- A `.global` variable inside a window.
example : ok ⟨0x30000, 16⟩ ⟨0x100010, 8⟩ ⟨0, 4⟩ = some false := by decide +kernel
-- A `.const` variable beyond the end of constant memory.
example : ok ⟨0x100000, 16⟩ ⟨0x100010, 8⟩ ⟨0xfffe, 4⟩ = some false := by decide +kernel
-- A placement too few.
example : (checked items).map (fun m => ({ windows, vars := [⟨0x100000, 16⟩] } : Layout).admissible m)
    = some false := by decide +kernel

-- Without an admissible layout there is no image: a variable is not silently left out.
example : (checked items).map (fun m =>
    (({ windows, vars := [⟨0x100000, 16⟩] } : Layout).image m).isSome) = some false := by
  decide +kernel
example : (checked [gl u32]).map (fun m => (({ windows } : Layout).image m).isSome)
    = some false := by decide +kernel

/-! ### Names for the shared memory of a launch

`.extern .shared` arrays of open size are names for the shared memory the launch provides,
not allocations. `ptxas` gives them all the same address, after the `.shared` variables the
module defines (`scripts/probes/shared-extern.ptx`). -/

def ext (name : String) (dims : List (Option Nat)) : Item :=
  .var { var .shared b8 name dims with linkage := .extern }

/-- Whether placements for `s`, `a` and `b` are admissible, for a `.shared .u32 s[4]` and
two `.extern .shared .b8` arrays `a` and `b` with the given dimensions. -/
def shared (dims : List (Option Nat)) (s a b : Placement) : Option Bool :=
  (checked [.var (var .shared u32 "s" [some 4]), ext "a" dims, ext "b" dims]).map fun m =>
    ({ windows, vars := [s, a, b] } : Layout).admissible m

-- What the GPU does: `s` at 0x400, `a` and `b` both at 0x410.
example : shared [none] ⟨0x400, 16⟩ ⟨0x410, 64⟩ ⟨0x410, 64⟩ = some true := by decide +kernel
-- They need not coincide.
example : shared [none] ⟨0x400, 16⟩ ⟨0x410, 64⟩ ⟨0x450, 64⟩ = some true := by decide +kernel
-- They do not overlap a variable the module defines.
example : shared [none] ⟨0x400, 16⟩ ⟨0x408, 64⟩ ⟨0x408, 64⟩ = some false := by decide +kernel
-- With a size they are variables of their own, and `ptxas` places them apart.
example : shared [some 64] ⟨0x400, 16⟩ ⟨0x410, 64⟩ ⟨0x410, 64⟩ = some false := by decide +kernel
example : shared [some 64] ⟨0x400, 16⟩ ⟨0x410, 64⟩ ⟨0x450, 64⟩ = some true := by decide +kernel

/-! ### Function addresses -/

/-- Whether these addresses for the functions `f` and `g` are admissible. -/
def funcsOk (f g : Nat) : Option Bool :=
  (checked [func "f" [] (some [ret]), func "g" [] (some [ret])]).map fun m =>
    ({ windows, funcVars := [[], []], funcs := [f, g] } : Layout).admissible m

example : funcsOk 16 32 = some true := by decide +kernel
example : funcsOk 16 16 = some false := by decide +kernel
-- Different numbers that are the same 64 bits when stored.
example : funcsOk 16 (2 ^ 64 + 16) = some false := by decide +kernel

-- The image puts each variable where the layout says, constants read-only.
example : (checked items).bind (fun m =>
    (({ windows, vars := [⟨0x100000, 16⟩, ⟨0x100010, 8⟩, ⟨0x80, 4⟩] } : Layout).image m).map
      fun im => (im.global.regions.map fun r => (r.base, r.size, r.writable),
                 im.const.regions.map fun r => (r.base, r.size, r.writable)))
    = some ([(0x100000, 16, true), (0x100010, 8, true)], [(0x80, 4, false)]) := by decide +kernel

end PTX.Tests.Memory
