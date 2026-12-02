module

import PTXLean.Core
import Tests.Core.Syntax
import Tests.Core.Linked
import Tests.Core.Variables

/-!
# Checked examples for `PTXLean.Core.Thread`

Registers by component, and the frames and frame variables of calls. What the GPU does in
the same situations is in `scripts/probes/frames.ptx`.
-/

namespace PTX.Tests.Thread

open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables DataType

/-! ### Registers -/

/-- A `.u32` register, another, and a `.v2 .f32` register. -/
def b : RegRef := ⟨0, ⟨u32, 1⟩⟩
def c : RegRef := ⟨1, ⟨u32, 1⟩⟩
def v : RegRef := ⟨2, ⟨f32, 2⟩⟩

def frame : Frame := { func := 0 }

-- A register that was never written has no value.
example : frame.readReg b = none := by decide +kernel
example : frame.readComp v 0 = none := by decide +kernel
-- A register that was written holds that value, and another register is still unwritten.
example : (frame.writeReg b 7).readReg b = some 7 := by decide +kernel
example : (frame.writeReg b 7).readReg c = none := by decide +kernel
example : ((frame.writeReg b 7).writeReg c 9).readReg b = some 7 := by decide +kernel
example : ((frame.writeReg b 7).writeReg b 9).readReg b = some 9 := by decide +kernel
-- A scalar register is its component 0.
example : (frame.writeReg b 7).readComp b 0 = some 7 := by decide +kernel
example : (frame.writeComp b 0 7).readReg b = some 7 := by decide +kernel

-- One component of a vector register is written: it has a value, the register has none.
example : (frame.writeComp v 0 0x11111111).readComp v 0 = some 0x11111111 := by decide +kernel
example : (frame.writeComp v 0 0x11111111).readComp v 1 = none := by decide +kernel
example : (frame.writeComp v 0 0x11111111).readReg v = none := by decide +kernel
-- Both are written: component 0 is in the low bits (`frames.ptx`, bytes 8 to 15).
example : ((frame.writeComp v 0 0x11111111).writeComp v 1 0x22222222).readReg v
    = some 0x2222222211111111 := by decide +kernel
-- A register written whole, read by component; and one component replaced.
example : (frame.writeReg v 0x2222222211111111).readComp v 1 = some 0x22222222 := by
  decide +kernel
example : ((frame.writeReg v 0x2222222211111111).writeComp v 0 0x33333333).readReg v
    = some 0x2222222233333333 := by decide +kernel
-- Writing a register does not move the frame.
example : (frame.writeReg b 7).pc = 0 := by decide +kernel
example : ((frame.jump 5).advance).pc = 6 := by decide +kernel
example : ({ frame with pc := 5, phase := 1 }.advance).phase = 0 := by decide +kernel

/-! ### Which variables live in a frame

A device function `f` with a return value `res` and a parameter `a` in `.param` space, two
`.local` variables and a `.global` one; and a kernel `k` with the parameter `pbuf`, a
`.param` block `arg` for a call, and a `.local` variable. -/

def items : List Item :=
  [func "f" (ret := [par u32 "res"]) (params := [par u32 "a", decl .reg u32 "b"])
     (body := some
       [reg u32 "c", .decl { space := .reg, type := .data ⟨f32, 2⟩, name := "v" },
        .decl (var .local u32 "l" [some 4]),
        .decl { var .local b8 "buf" [some 3] with align := some 16 },
        .decl (var .global u32 "g"),
        ret]),
   func "k" (params := [par u64 "pbuf"]) (kind := .entry)
     (body := some [.decl (par u32 "arg"), .decl (var .local u64 "t"), ret]),
   -- declared and not defined
   func "h" (linkage := .extern)]

def linked : Option (LModule LInstr) := checked items

example : linked.isSome = true := by decide +kernel

/-- For each variable of a function, its name and whether it lives in the frame. -/
def inFrame (name : String) : Option (List (String × Bool)) :=
  linked.bind fun m => (m.func? name).map fun f =>
    f.vars.zipIdx.map fun (v, i) => (v.name, f.inFrame i v)

-- Everything of a device function but its `.global` variable.
example : inFrame "f"
    = some [("res", true), ("a", true), ("l", true), ("buf", true), ("g", false)] := by
  decide +kernel
-- The parameter of a kernel belongs to the launch; the block it declares for a call does not.
example : inFrame "k" = some [("pbuf", false), ("arg", true), ("t", true)] := by decide +kernel

/-! ### Calls

The local window of the examples has `0x10000` bytes. -/

/-- Regions for the frame variables of `k`: `arg` and `t`. -/
def kRegions : List (Option Region) :=
  [none, some (Region.zeros 0x100 4), some (Region.zeros 0x108 8)]

/-- Regions for the frame variables of `f`, from `base` on: `res`, `a`, `l` and `buf`. The
first contents are the caller's choice. -/
def fRegions (base : Nat) : List (Option Region) :=
  [some (Region.zeros base 4), some (Region.zeros (base + 4) 4),
   some { base := base + 16, bytes := (Array.replicate 16 0xAA) },
   some { base := base + 32, bytes := #[1, 2, 3] }, none]

/-- The fault of an access, if it has one. -/
def fault? {α : Type} : Except Fault α → Option Fault
  | .error e => some e
  | .ok _    => none

/-- A thread that has begun the kernel (function 1). -/
def started : Option Thread := linked.bind fun m => ({} : Thread).push m 1 windows kRegions

/-- The thread after it has called `f` (function 0) with the given regions. -/
def called (rs : List (Option Region)) : Option Thread :=
  linked.bind fun m => started.bind (·.push m 0 windows rs)

/-- The thread after `f` has called itself. -/
def nested : Option Thread :=
  linked.bind fun m => (called (fRegions 0x200)).bind (·.push m 0 windows (fRegions 0x300))

example : started.map (·.frames.map (·.func)) = some [1] := by decide +kernel
example : started.map (·.done) = some false := by decide +kernel
example : started.map (·.carry) = some none := by decide +kernel
-- The variables of the frame have their addresses; the kernel parameter is not in it.
example : started.map (fun t => [t.addr? 0, t.addr? 1, t.addr? 2])
    = some [none, some 0x100, some 0x108] := by decide +kernel
-- The thread is at the first instruction of the kernel, its only one.
example : (linked.bind fun m => started.bind fun t => (t.stmt? m).map (·.instr.opcode))
    = some "ret" := by decide +kernel
example : (linked.bind fun m => started.bind fun t =>
    ((t.modifyTop (·.advance)).stmt? m).map (·.instr.opcode)) = none := by decide +kernel

-- After the call the thread is in `f`, whose registers are unwritten and whose variables
-- are where the regions are.
example : (called (fRegions 0x200)).map (·.frames.map (·.func)) = some [0, 1] := by
  decide +kernel
example : (called (fRegions 0x200)).map (fun t => [t.addr? 0, t.addr? 2, t.addr? 3, t.addr? 4])
    = some [some 0x200, some 0x210, some 0x220, none] := by decide +kernel
example : (called (fRegions 0x200)).map (·.readReg c) = some none := by decide +kernel
-- A register of the caller is not seen in the callee, and is there again after the return.
example : (linked.bind fun m => started.bind fun t =>
    ((t.writeReg c 5).push m 0 windows (fRegions 0x200)).map (·.readReg c)) = some none := by
  decide +kernel
example : (linked.bind fun m => started.bind fun t =>
    (((t.writeReg c 5).push m 0 windows (fRegions 0x200)).bind (·.pop)).map (·.readReg c))
    = some (some 5) := by decide +kernel

-- Local memory holds the variables of both calls, with the contents the regions came with.
example : (called (fRegions 0x200)).map (·.local.regions.map fun r => (r.base, r.size))
    = some [(0x100, 4), (0x108, 8), (0x200, 4), (0x204, 4), (0x210, 16), (0x220, 3)] := by
  decide +kernel
example : (called (fRegions 0x200)).map (fun t => (t.local.load 0x210 4).toOption)
    = some (some 0xAAAAAAAA) := by decide +kernel
-- The last element of the local array `l` can be read. Bytes that run over its end are a
-- fault, although `buf` follows at once.
example : (called (fRegions 0x200)).map (fun t => (t.local.load 0x21c 4).toOption)
    = some (some 0xAAAAAAAA) := by decide +kernel
example : (called (fRegions 0x200)).map (fun t => fault? (t.local.readBytes 0x21c 8))
    = some (some (.unmapped 0x21c 8)) := by decide +kernel

-- Recursion: the same variable of the inner call is elsewhere (`frames.ptx`, byte 3).
example : nested.map (·.frames.map (·.func)) = some [0, 0, 1] := by decide +kernel
example : nested.map (·.addr? 2) = some (some 0x310) := by decide +kernel
example : (nested.bind (·.pop)).map (·.addr? 2) = some (some 0x210) := by decide +kernel
-- A return frees the variables of the frame, and only those.
example : (nested.bind (·.pop)) = called (fRegions 0x200) := by decide +kernel
example : ((called (fRegions 0x200)).bind (·.pop)) = started := by decide +kernel
example : ((called (fRegions 0x200)).bind (·.pop)).map (fun t => fault? (t.local.load 0x210 4))
    = some (some (.unmapped 0x210 4)) := by decide +kernel
-- After the return of the kernel the thread has exited; there is nothing more to return from.
example : (started.bind (·.pop)).map (·.done) = some true := by decide +kernel
example : (started.bind (·.pop)).map (·.local.regions) = some [] := by decide +kernel
example : ((started.bind (·.pop)).bind (·.pop)) = none := by decide +kernel
example : nested.map (·.halt) = some {} := by decide +kernel

/-! ### The carry flag does not survive a call (9.7.2) -/

/-- The thread with the carry flag set, as after an `add.cc` that overflowed. -/
def withCarry (t : Thread) : Thread := { t with carry := some (.carry, true) }

example : started.map (fun t => (withCarry t).carry) = some (some (.carry, true)) := by decide +kernel
-- Set in the caller, it has no value in the callee.
example : (linked.bind fun m => started.bind fun t =>
    ((withCarry t).push m 0 windows (fRegions 0x200)).map (·.carry)) = some none := by
  decide +kernel
-- Set in the callee, it has no value after the return.
example : ((called (fRegions 0x200)).bind fun t => (withCarry t).pop).map (·.carry)
    = some none := by decide +kernel
-- Set before a call that returns at once, it has no value afterwards; the rest of the
-- thread is as it was.
example : (linked.bind fun m => started.bind fun t =>
    (((withCarry t).push m 0 windows (fRegions 0x200)).bind (·.pop)).map (·.carry))
    = some none := by decide +kernel
example : (linked.bind fun m => started.bind fun t =>
    ((withCarry t).push m 0 windows (fRegions 0x200)).bind (·.pop)) = started := by
  decide +kernel
-- Writing a register does not touch it.
example : started.map (fun t => ((withCarry t).writeReg c 5).carry) = some (some (.carry, true)) := by
  decide +kernel

/-! ### Regions that do not fit -/

/-- Whether a call of `f` with these regions for `res`, `a`, `l` and `buf` is possible. -/
def fitsF (res a l buf : Option Region) (g : Option Region := none) : Option Bool :=
  (called [res, a, l, buf, g]).isSome

def zr (base size : Nat) : Option Region := some (Region.zeros base size)

example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0x210 16) (zr 0x220 3) = some true := by
  decide +kernel
-- Any addresses and any order will do.
example : fitsF (zr 0x900 4) (zr 0x20 4) (zr 0x40 16) (zr 0x10 3) = some true := by
  decide +kernel
-- A frame variable may be without a region (the assembler drops one the code does not
-- use): it then has no address, and the regions are not complete. A region for a variable
-- that is not in the frame does not fit.
example : fitsF (zr 0x200 4) (zr 0x204 4) none (zr 0x220 3) = some true := by decide +kernel
example : (called [zr 0x200 4, zr 0x204 4, none, zr 0x220 3, none]).map
    (fun t => [t.addr? 1, t.addr? 2, t.addr? 3]) = some [some 0x204, none, some 0x220] := by
  decide +kernel
example : (linked.bind fun m => m.funcs[0]?.map fun f =>
    (Frame.complete f [zr 0x200 4, zr 0x204 4, none, zr 0x220 3, none],
     Frame.complete f (fRegions 0x200),
     Frame.placesNamed f [none, none, none, none, none])) = some (false, true, true) := by
  decide +kernel
example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0x210 16) (zr 0x220 3) (zr 0x230 4)
    = some false := by decide +kernel
-- The wrong size.
example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0x210 8) (zr 0x220 3) = some false := by
  decide +kernel
-- Not at a multiple of the alignment: `l` needs 4, `buf` was declared with `.align 16`.
example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0x212 16) (zr 0x230 3) = some false := by
  decide +kernel
example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0x210 16) (zr 0x228 3) = some false := by
  decide +kernel
-- Outside the local window.
example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0xfff8 16) (zr 0x220 3) = some false := by
  decide +kernel
-- Read-only.
example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0x210 16)
    (some { base := 0x220, bytes := #[0, 0, 0], writable := false }) = some false := by
  decide +kernel
-- Two of the regions overlap, or one overlaps a variable of the caller (`t` at 0x108).
example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0x200 16) (zr 0x220 3) = some false := by
  decide +kernel
example : fitsF (zr 0x200 4) (zr 0x204 4) (zr 0x10c 16) (zr 0x220 3) = some false := by
  decide +kernel

-- A function that does not exist, and one that is only declared (`h`, function 2).
example : (linked.bind fun m => started.map fun t => (t.push m 7 windows []).isSome)
    = some false := by decide +kernel
example : (linked.bind fun m => started.map fun t => (t.push m 2 windows []).isSome)
    = some false := by decide +kernel
-- The kernel parameter gets no region.
example : (linked.map fun m =>
    (({} : Thread).push m 1 windows [zr 0x80 8, zr 0x100 4, zr 0x108 8]).isSome) = some false := by
  decide +kernel

end PTX.Tests.Thread
