module

public import PTXLean.Core.Bits

/-!
# Memory: definitions

Byte storage for one state space, as the instructions see it (spec 6.4.1, 8.2).

A `Mem` is a set of **regions**: ranges of addresses that are allocated, each with its bytes
and a flag saying whether it may be written. One region is one object: a variable, a buffer
the host allocated, a stack allocation. An access is a range of bytes at an address. It is
defined only if it lies inside a single region; reading or writing outside every region,
across the end of one, or writing a read-only one is a `Fault`, which the kernel turns into
undefined behaviour. So is an address that is not a multiple of the access size (6.4.1).

Regions are per object and not per state space because the spec promises nothing about how
objects lie relative to each other (5.1.6). What this gives is exact: an access that
**straddles** the end of a region is a fault, even if the next region begins right there.
It does not give more. Addresses are numbers and carry no trace of the object they were
computed from, so an address that started in one variable and was moved wholly into
another is a valid access to that other variable. A proof that pointer arithmetic stays
inside its object has to say so in its hypotheses; the memory does not check it.

Bytes are concrete; there is no "undefined byte". Memory the spec leaves uninitialized
(8.2.6: "an unknown but constant value") gets its bytes from whoever allocates the region.

Multi-byte values are little-endian: byte `i` of a value is at the address plus `i`. The
spec does not say; `scripts/probes/run.sh` confirms it on the GPU.

Clients are meant to reason with the laws of `Memory/Lemmas.lean`, not with the
representation.
-/

@[expose] public section

namespace PTX

/-- Why a memory access has no meaning. -/
inductive Fault where
  /-- The `size` bytes at `addr` are not inside one allocated region. -/
  | unmapped (addr size : Nat)
  /-- A write to a read-only region. -/
  | readOnly (addr size : Nat)
  /-- The address is not a multiple of the access size. -/
  | misaligned (addr size : Nat)
deriving DecidableEq, Repr

/-- An allocated range of addresses with its contents: `bytes[i]` is at address `base + i`. -/
structure Region where
  base     : Nat
  bytes    : Array (BitVec 8)
  writable : Bool := true
deriving DecidableEq, Repr

namespace Region

def size (r : Region) : Nat := r.bytes.size

/-- A region of `size` zero bytes. -/
def zeros (base size : Nat) (writable : Bool := true) : Region :=
  { base, bytes := Array.replicate size 0, writable }

/-- The `n` bytes at `addr` lie inside the region. -/
def covers (r : Region) (addr n : Nat) : Bool := r.base ≤ addr && addr + n ≤ r.base + r.size

/-- Two regions share an address. -/
def overlaps (r s : Region) : Bool := r.base < s.base + s.size && s.base < r.base + r.size

/-- The byte at an address of the region; zero outside it. -/
def get (r : Region) (addr : Nat) : BitVec 8 :=
  if r.base ≤ addr then r.bytes.getD (addr - r.base) 0 else 0

/-- Replace the byte at an address of the region; nothing changes outside it. -/
def set (r : Region) (addr : Nat) (b : BitVec 8) : Region :=
  if r.base ≤ addr then { r with bytes := r.bytes.setIfInBounds (addr - r.base) b } else r

/-- The `n` bytes from `addr` on, lowest address first. -/
def read (r : Region) (addr n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => r.get (addr + i)

/-- Replace the bytes from `addr` on. -/
def write (r : Region) (addr : Nat) : List (BitVec 8) → Region
  | [] => r
  | b :: bs => (r.set addr b).write (addr + 1) bs

end Region

/-- The memory of one state space: its allocated regions. -/
structure Mem where
  regions : List Region := []
deriving DecidableEq, Repr

namespace Mem

/-- No two regions share an address. -/
def WellFormed (m : Mem) : Prop := m.regions.Pairwise fun r s => r.overlaps s = false

instance (m : Mem) : Decidable m.WellFormed := inferInstanceAs (Decidable (List.Pairwise _ _))

/-- The region an access of `n` bytes at `addr` falls in: the first that covers it. -/
def region? (m : Mem) (addr n : Nat) : Option Region := m.regions.find? (·.covers addr n)

/-- Apply `f` to the first region that covers the access. -/
def update (addr n : Nat) (f : Region → Region) : List Region → List Region
  | [] => []
  | r :: rest => if r.covers addr n then f r :: rest else r :: update addr n f rest

/-- Add a region, if it overlaps none that is there. -/
def alloc (m : Mem) (r : Region) : Option Mem :=
  if m.regions.any (·.overlaps r) then none else some { regions := m.regions ++ [r] }

/-- Add several regions. -/
def allocAll (m : Mem) (rs : List Region) : Option Mem := rs.foldlM alloc m

/-- Remove the region that starts at `base`. -/
def free (m : Mem) (base : Nat) : Mem := { regions := m.regions.filter (·.base != base) }

/-- The bytes of an access, lowest address first. -/
def readBytes (m : Mem) (addr n : Nat) : Except Fault (List (BitVec 8)) :=
  match m.region? addr n with
  | some r => .ok (r.read addr n)
  | none   => .error (.unmapped addr n)

/-- Replace the bytes from `addr` on. -/
def writeBytes (m : Mem) (addr : Nat) (bs : List (BitVec 8)) : Except Fault Mem :=
  match m.region? addr bs.length with
  | none => .error (.unmapped addr bs.length)
  | some r =>
    if r.writable then .ok { regions := update addr bs.length (·.write addr bs) m.regions }
    else .error (.readOnly addr bs.length)

/-- The bytes of a value of `n` bytes, least significant first. -/
def toBytes (n : Nat) (v : BitVec (8 * n)) : List (BitVec 8) :=
  (List.range n).map fun i => Bits.lane 8 8 v i

/-- The value whose bytes, least significant first, are `bs`. -/
def ofBytes (n : Nat) (bs : List (BitVec 8)) : BitVec (8 * n) :=
  Bits.pack (8 * n) 8 fun i => bs.getD i 0

/-- The address is a multiple of the access size (6.4.1). -/
def aligned (addr n : Nat) : Bool := addr % n == 0

/-- Read a value of `n` bytes. -/
def load (m : Mem) (addr n : Nat) : Except Fault (BitVec (8 * n)) :=
  if aligned addr n then (m.readBytes addr n).map (ofBytes n) else .error (.misaligned addr n)

/-- Write a value of `n` bytes. -/
def store (m : Mem) (addr n : Nat) (v : BitVec (8 * n)) : Except Fault Mem :=
  if aligned addr n then m.writeBytes addr (toBytes n v) else .error (.misaligned addr n)

end Mem

end PTX
