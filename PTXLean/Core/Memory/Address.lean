module

public import PTXLean.Core.Syntax
public import PTXLean.Core.Memory.Basic

/-!
# Generic addresses: definitions

An address in a memory instruction that names a state space is an offset in that space. An
instruction that names none uses a **generic address** (spec 6.4.1.1): `.const`, `.local`,
`.shared` and the kernel parameters appear as windows in one address space, and an address
outside these windows is in global memory. The window of the kernel parameters lies inside
the global window.

Where the windows are is up to the implementation, so `Windows` is an input: part of the
memory layout (`Memory/Layout.lean`) that a launch supplies.

Two questions are kept apart. **Which memory holds the bytes** of an access:

* `Windows.resolve`: the state space and offset a generic address stands for.
* `Windows.route`: the same for an address in an instruction that names a state space.

And **which conversions are defined**:

* `Windows.generic?`: the generic address of an offset in a state space (`cvta`).
* `Windows.toSpace?`: back again (`cvta.to`); undefined outside the window.
* `Windows.inSpace`: whether a generic address is in a window (`isspacep`).

They differ for the kernel parameters. Their window is part of the global window, so a
generic address in it is also a global address: `isspacep.global` is true for it,
`cvta.to.global` returns it unchanged, and `ld.global` reads the parameter through it
(`scripts/probes/param-window.ptx`). The bytes are still those of the parameters. So
`inSpace` and `toSpace?` treat the parameter window as global too, and `route` sends a
global address in that window to the parameter memory. A global address in one of the other
windows is routed to global memory, where a well-formed machine has nothing allocated.

`.local` memory exists once per thread. The window is the same for all of them: which
thread's memory an offset refers to is decided by who executes the access.

**The width of an address.** "Addresses are zero-extended to the specified width as
needed, and truncated if the register width exceeds the state space address width for the
target architecture" (6.4.1). The spec does not give the width, so it is part of the
windows (`Windows.spaceBits`). It applies to an address in a named state space other than
global memory: a 64-bit register that holds one is cut to that width. On an RTX 5090 the
width is 32 bits for `.shared`, `.local` and `.const`: adding `2^32`, `2^40` or `2^63` to
the address in the register reads the same word (`scripts/probes/space-width.ptx`). A
global address and a generic address use the full address size.

`.shared` memory exists once per CTA, and the CTAs of a **cluster** see each other's. The
shared window is the window of the cluster, cut into **slices** of `Windows.slice` bytes:
the CTA of rank `r` in its cluster owns the offsets from `r * slice` on. So the same
`.shared` variable has a different address in each CTA of a cluster, and an address says
whose shared memory it is in (`Windows.owner`). On an RTX 5090 the slices are 16 MB apart
(`scripts/probes/cluster-shared.ptx`). A CTA is in the `.shared` space only at its own
slice (`isspacep.shared`); the whole cluster is the `.shared::cluster` space
(`Windows.inCluster`). Two clusters use the same addresses: which cluster is meant is
decided by who executes the access. A launch without clusters is the case of one slice,
rank 0, which is the default.
-/

@[expose] public section

namespace PTX

/-- A range of generic addresses that shows one state space. -/
structure Window where
  base : Nat
  size : Nat
deriving DecidableEq, Repr

namespace Window

def contains (w : Window) (addr : Nat) : Bool := w.base ≤ addr && addr < w.base + w.size

def disjoint (v w : Window) : Bool := v.base + v.size ≤ w.base || w.base + w.size ≤ v.base

end Window

/-- The windows of the generic address space. -/
structure Windows where
  const   : Window
  «local» : Window
  shared  : Window
  /-- The kernel parameters. -/
  param   : Window
  /-- The distance between the shared memory of one CTA of a cluster and that of the next
  (by rank). By default the whole shared window is one slice. -/
  slice   : Nat := shared.size
  /-- The width of an address in a state space other than global memory. An address a
  register holds is cut to this width when an instruction names such a space (6.4.1). -/
  spaceBits : Nat := 32
deriving DecidableEq, Repr

namespace Windows

/-- Every window base is a multiple of this many bytes: the largest access size. So an
offset in a window and its generic address are aligned alike. -/
def grain : Nat := 16

/-- The window of a state space; global memory has none. -/
def window? (w : Windows) : StateSpace → Option Window
  | .const  => some w.const
  | .local  => some w.local
  | .shared => some w.shared
  | .param  => some w.param
  | _       => none

def all (w : Windows) : List Window := [w.const, w.local, w.shared, w.param]

/-- No window is larger than a state space has addresses, the windows do not overlap,
start at multiples of `grain`, and end below `2^bits`, where `bits` is the address size. A slice of the shared window is a multiple of `grain`
too and no larger than the window; it is empty only if the window is. Otherwise an address
of the window would be in the `.shared` space of a CTA and in no cluster, and the spec has
the first inside the second (5.1.7; `Windows.inCluster_iff`). -/
def wellFormed (w : Windows) (bits : Nat) : Bool :=
  (w.all.all fun v => decide (v.size ≤ 2 ^ w.spaceBits)) &&
  w.const.disjoint w.local && w.const.disjoint w.shared && w.const.disjoint w.param &&
  w.local.disjoint w.shared && w.local.disjoint w.param && w.shared.disjoint w.param &&
  (w.all.all fun v => v.base % grain == 0 && decide (v.base + v.size ≤ 2 ^ bits)) &&
  w.slice % grain == 0 && decide (w.slice ≤ w.shared.size) &&
  (decide (0 < w.slice) || w.shared.size == 0)

/-- The rank, in its cluster, of the CTA whose shared memory holds an offset of the shared
window. -/
def owner (w : Windows) (off : Nat) : Nat := off / w.slice

/-- Where the shared memory of the CTA of a rank begins in the shared window. -/
def sliceBase (w : Windows) (rank : Nat) : Nat := rank * w.slice

/-- The state space and offset a generic address stands for (6.4.1.1). -/
def resolve (w : Windows) (addr : Nat) : StateSpace × Nat :=
  if w.const.contains addr then (.const, addr - w.const.base)
  else if w.local.contains addr then (.local, addr - w.local.base)
  else if w.shared.contains addr then (.shared, addr - w.shared.base)
  else if w.param.contains addr then (.param, addr - w.param.base)
  else (.global, addr)

/-- Whether the generic address formed from a variable of a state space, which is at
`base`, and an offset is an address of the same memory, at `addr`: then the access without
a state space is the access to that space at `addr`.

* In a state space with a window: `addr` is inside the window; past it the generic
  address is an address of something else, or of nothing. In the shared window it is in
  the slice of the same CTA as the variable: in another slice it is the shared memory of
  another CTA of the cluster.
* In global memory, which has no window and where an offset is the generic address: the
  address is in no window. -/
def keeps (w : Windows) (space : StateSpace) (base addr : Nat) : Bool :=
  match w.window? space with
  | some v => decide (addr < v.size) && (space != .shared || w.owner addr == w.owner base)
  | none   => (w.resolve addr).1 == space

/-- The generic address of an offset in an addressable state space. -/
def generic? (w : Windows) (space : StateSpace) (offset : Nat) : Option Nat :=
  match space with
  | .global => some offset
  | s       => (w.window? s).map fun v => v.base + offset

/-- Whether a generic address is in the window of a state space, for a CTA of the given
rank in its cluster. The global window holds the kernel parameters too. Of the shared
window only the CTA's own slice counts. -/
def inSpace (w : Windows) (space : StateSpace) (addr : Nat) (rank : Nat := 0) : Bool :=
  let s := (w.resolve addr).1
  (s == space && (s != .shared || w.owner (w.resolve addr).2 == rank)) ||
    (space == .global && s == .param)

/-- Whether a generic address is in the shared memory of a cluster of `n` CTAs
(`.shared::cluster`). -/
def inCluster (w : Windows) (n : Nat) (addr : Nat) : Bool :=
  (w.resolve addr).1 == .shared && decide ((w.resolve addr).2 < n * w.slice)

/-- The address in `space` that a generic address stands for, if it is in the window of
that space: the offset in the window, and for global memory the address itself. -/
def toSpace? (w : Windows) (space : StateSpace) (addr : Nat) (rank : Nat := 0) : Option Nat :=
  if w.inSpace space addr rank then
    some (if space == .global then addr else (w.resolve addr).2)
  else none

/-- The memory that holds the bytes of an access that names a state space, and the offset
in it. A global address in the window of the kernel parameters is in parameter memory. An
address in another space is cut to the address width of a state space. -/
def route (w : Windows) (space : StateSpace) (addr : Nat) : StateSpace × Nat :=
  if space == .global && w.param.contains addr then (.param, addr - w.param.base)
  else if space == .global then (space, addr)
  else (space, addr % 2 ^ w.spaceBits)

end Windows

end PTX
