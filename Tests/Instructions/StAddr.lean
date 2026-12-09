module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `st` through an address register of less than 64 bits

A register of 32 bits holds an address that is extended with zeros (6.4.1;
`PTXLean/Instructions/Address.lean`, which `st` asks with `Parsed.getNarrow`). Here: the
kernels of `scripts/probes/st-addr.py` whose names begin with `model:`, run by the model; a
register of 16 or 8 bits is not defined for `st` (`docs/deviations.md`, D31), and its
kernels run on the device only. What the decoder says of these forms is in
`Tests/Instructions/St.lean`.
-/

namespace PTX.Tests.Instructions.StAddr

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

def at' (x : String) (off : Nat := 0) : Operand :=
  if off == 0 then .brackets [.atom (.ident x)] else .brackets [.atom (.sum x (.int off))]
def atn (x : String) (off : Nat) : Operand := .brackets [.atom (.sum x (.un .neg (.int off)))]

/-! ### Kernels

The kernels of `scripts/probes/st-addr.py` whose names begin with `model:`, run by the
model, under the same names: the same instructions, without the stores of the results to
the host's buffer, which the probe adds at the end; here the registers are read at the
end. The layout is the model's, as on the device where it matters: `s` at `0x400`, `pad`
at `0x440` and `hi` at `0x8440` in shared memory, where `pad` has 16 bytes and not the
32768 of the probe, which only make the device place `hi` there; `g` at `0x100000` in
global memory; the kernel's `l` at `0x100` in local memory (on the device it is at
`0xfffd80`; the kernels look at addresses only relative to it); the kernel parameter `pbuf`
at `0x10` in parameter memory, which holds the address `0x200000` of a host buffer. One
thread. The registers `%x` to `%n` and `%buf` are `.u64`, numbers 0 to 10. -/

namespace Kernels

abbrev IForm := PTX.Instructions.Form

def arr (space : StateSpace) (name : String) (size : Nat) (align : Nat := 16) : VarDecl :=
  { space, align := some align, type := .data ⟨b8, 1⟩, name, dims := [some size] }

def regNames : List String := ["%x", "%y", "%z", "%t", "%a", "%b", "%e", "%k", "%m", "%n", "%buf"]

def items (body : List Stmt) : List Item :=
  [.var (arr .global "g" 64), .var (arr .shared "s" 64), .var (arr .shared "pad" 16),
   .var (arr .shared "hi" 16),
   .func { kind := .entry, name := "k", params := [par u64 "pbuf"],
           body := some ([.decl (arr .local "l" 64)] ++ regNames.map (reg u64 ·) ++
             [reg u32 "%r1", reg u32 "%r2", reg u32 "%r3", reg u32 "%r4",
              reg u32 "%r19", reg u32 "%r20", reg u32 "%r21", reg u32 "%r22", reg u32 "%r23",
              reg s32 "%si", reg b32 "%bi", reg u16 "%h", reg s16 "%hs", reg u8 "%c",
              .decl { decl .reg u32 "%v4" with type := .data ⟨u32, 4⟩ },
              reg pred "%p", reg pred "%q",
              ins "ld" ["param", "u64"] [r "%buf", mem "pbuf"]] ++ body ++ [ret]) }]

def kernelVars (m : LModule IForm) : List LVar := (m.funcs.getLast?.map (·.vars)).getD []

def frameAt (v : LVar) : Option Region :=
  if v.name == "l" then some (Region.zeros 0x100 64) else none

def launch (m : LModule IForm) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows,
                vars := [some ⟨0x100000, 64⟩, some ⟨0x400, 64⟩, some ⟨0x440, 16⟩,
                         some ⟨0x8440, 16⟩],
                funcVars := [(kernelVars m).map fun _ => none], funcs := [0x80000000] },
    params := (kernelVars m).map fun v => if v.name == "pbuf" then some ⟨0x10, 8⟩ else none }

def start (m : LModule IForm) : Option Start :=
  ((launch m).layout.image m).bind fun img =>
    (img.global.alloc (Region.zeros 0x200000 64)).map fun global =>
      { args := [((List.range 8).map fun i => BitVec.ofNat 8 (0x200000 / 2 ^ (8 * i))).toArray],
        global, const := img.const,
        shared := [[Region.zeros 0x400 64, Region.zeros 0x440 16, Region.zeros 0x8440 16]],
        frames := [[(kernelVars m).map frameAt]] }

/-- The run of the kernel by its thread as far as its `ret`: why it stopped, or the
registers `%x` to `%buf`. -/
def run (body : List Stmt) : Option (Stop ⊕ List (Option Nat)) :=
  (link PTX.Instructions.decoder (modOf (items body))).toOption.bind fun m =>
    (start m).bind fun st => (Machine.init m (launch m) st).map fun M =>
      let steps := 1 + (body.filter fun s => match s with | .instr _ => true | _ => false).length
      match Run.exec PTX.Instructions.semantics m (List.replicate steps ⟨0, 0⟩) ⟨M, []⟩ with
      | .error e => .inl e
      | .ok s    =>
        .inr ((List.range 11).map fun i => (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨i, ⟨u64, 1⟩⟩).map BitVec.toNat)

def buf : Nat := 0x200000
def carry : Nat := 2 ^ 31 - 8
def stored (k : Nat) : Nat := 0x1111111111111111 * k
def kept0 : Nat := 0x0102030405060708
def kept1 : Nat := 0x1112131415161718
def kept2 : Nat := 0x2122232425262728

/-- `model: SPACE through a .RTY register` of the probe: `kept0`, `kept2` and `kept1` at
var+8, var+40 and var+56 through the 64-bit address `%a`; stores through `[r+16]` (r = var),
`[r+-4]` (r = var+28), `[r]` (r = var+32) and `[r+carry]` (r = var+48-carry modulo 2^32, a
sum that carries out of 32 bits); var+8 to var+63 read back through `%a`, so the 8 bytes
directly before and after each store are a sentinel or another store. -/
def spaceBody (space var : String) (rty : String) : List Stmt :=
  let reg := if rty == "u32" then "%r1" else if rty == "s32" then "%si" else "%bi"
  let aty := if rty == "s32" then "s32" else "u32"
  -- The space without its sub-qualifier (no `String.splitOn`, which the kernel does not
  -- reduce).
  let named := if space == "local" then space else "shared"
  [ins "mov" ["u64"] [r "%a", r var], ins "st" [named, "u64"] [at' "%a" 8, n kept0],
   ins "st" [named, "u64"] [at' "%a" 56, n kept1], ins "st" [named, "u64"] [at' "%a" 40, n kept2],
   ins "mov" [rty] [r reg, r var], ins "st" [space, "u64"] [at' reg 16, n (stored 1)],
   ins "add" [aty] [r reg, r reg, n 28], ins "st" [space, "u64"] [atn reg 4, n (stored 2)],
   ins "add" [aty] [r reg, r reg, n 4], ins "st" [space, "u64"] [at' reg, n (stored 3)],
   ins "sub" [aty] [r reg, r reg, n (carry - 16)],
   ins "st" [space, "u64"] [at' reg carry, n (stored 4)],
   ins "ld" [named, "u64"] [r "%x", at' "%a" 8], ins "ld" [named, "u64"] [r "%y", at' "%a" 16],
   ins "ld" [named, "u64"] [r "%z", at' "%a" 24], ins "ld" [named, "u64"] [r "%t", at' "%a" 32],
   ins "ld" [named, "u64"] [r "%e", at' "%a" 40], ins "ld" [named, "u64"] [r "%b", at' "%a" 48],
   ins "ld" [named, "u64"] [r "%m", at' "%a" 56]]

/-- What the probe checks of it: each store at its place, the bytes next to them kept, and
`%a` the address of the variable. -/
def spaceWant (addr : Nat) : Option (Stop ⊕ List (Option Nat)) :=
  some (.inr [some kept0, some (stored 1), some (stored 2), some (stored 3), some addr,
    some (stored 4), some kept2, none, some kept1, none, some buf])

def rtys : List String := ["u32", "s32", "b32"]

-- model: shared through a .u32, .s32 and .b32 register
example : rtys.map (fun t => run (spaceBody "shared" "s" t))
    = rtys.map fun _ => spaceWant 0x400 := by decide +kernel
-- model: shared::cta through a .u32, .s32 and .b32 register
example : rtys.map (fun t => run (spaceBody "shared::cta" "s" t))
    = rtys.map fun _ => spaceWant 0x400 := by decide +kernel
-- model: shared::cluster through a .u32, .s32 and .b32 register: a launch without a cluster
example : rtys.map (fun t => run (spaceBody "shared::cluster" "s" t))
    = rtys.map fun _ => spaceWant 0x400 := by decide +kernel
-- model: local through a .u32, .s32 and .b32 register
example : rtys.map (fun t => run (spaceBody "local" "l" t))
    = rtys.map fun _ => spaceWant 0x100 := by decide +kernel

/-- `model: SPACE: 32-bit registers that wider operations wrote` of the probe: an offset with
bits above 8 and above 16 set, and registers that `cvt.u32.u64` of a value with high bits,
an `add.u32` that wraps and a `shl.b32` that shifts a set bit out wrote; neither fault of
D31 applies to a register of 32 bits. -/
def wideBody (space var : String) : List Stmt :=
  [ins "mov" ["u64"] [r "%a", r var], ins "st" [space, "u64"] [at' "%a" 8, n kept0],
   ins "st" [space, "u64"] [at' "%a" 48, n kept2],
   ins "mov" ["u32"] [r "%r1", r var], ins "sub" ["u32"] [r "%r1", r "%r1", n (0x12350 - 16)],
   ins "st" [space, "u64"] [at' "%r1" 0x12350, n (stored 1)],
   ins "add" ["u64"] [r "%b", r "%a", n 0xdeadbeef00000018], ins "cvt" ["u32", "u64"] [r "%r2", r "%b"],
   ins "st" [space, "u64"] [at' "%r2", n (stored 2)],
   ins "mov" ["u32"] [r "%r3", r var], ins "add" ["u32"] [r "%r3", r "%r3", n 0xffffff00],
   ins "add" ["u32"] [r "%r3", r "%r3", n 0x120], ins "st" [space, "u64"] [at' "%r3", n (stored 3)],
   ins "mov" ["u32"] [r "%r4", r var], ins "add" ["u32"] [r "%r4", r "%r4", n 40],
   ins "shr" ["u32"] [r "%r4", r "%r4", n 3], ins "or" ["b32"] [r "%r4", r "%r4", n 0x20000000],
   ins "shl" ["b32"] [r "%r4", r "%r4", n 3], ins "st" [space, "u64"] [at' "%r4", n (stored 4)],
   ins "ld" [space, "u64"] [r "%x", at' "%a" 8], ins "ld" [space, "u64"] [r "%y", at' "%a" 16],
   ins "ld" [space, "u64"] [r "%z", at' "%a" 24], ins "ld" [space, "u64"] [r "%t", at' "%a" 32],
   ins "ld" [space, "u64"] [r "%e", at' "%a" 40], ins "ld" [space, "u64"] [r "%k", at' "%a" 48]]

def wideWant (addr : Nat) : Option (Stop ⊕ List (Option Nat)) :=
  some (.inr [some kept0, some (stored 1), some (stored 2), some (stored 3), some addr,
    some (addr + 0xdeadbeef00000018), some (stored 4), some kept2, none, none, some buf])

-- model: shared: 32-bit registers that wider operations wrote
example : run (wideBody "shared" "s") = wideWant 0x400 := by decide +kernel
-- model: local: 32-bit registers that wider operations wrote
example : run (wideBody "local" "l") = wideWant 0x100 := by decide +kernel

-- model: compiled kernel: the lines `nvcc` writes for a `.shared` array, as written: the
-- store and the load through the 32-bit address `%r20`, and the same bytes read through
-- the 64-bit address of `s`
example : run [ins "mov" ["u32"] [r "%r21", n 0x5a5a1234], ins "mov" ["b32"] [r "%r19", r "s"],
      ins "add" ["s32"] [r "%r20", r "%r19", n 8],
      ins "st" ["shared", "b32"] [at' "%r20", r "%r21"],
      ins "ld" ["shared", "b32"] [r "%r22", at' "%r20"],
      ins "mov" ["u64"] [r "%a", r "s"], ins "ld" ["shared", "b32"] [r "%r23", at' "%a" 8],
      ins "cvt" ["u64", "u32"] [r "%x", r "%r22"], ins "cvt" ["u64", "u32"] [r "%y", r "%r23"]]
    = some (.inr [some 0x5a5a1234, some 0x5a5a1234, none, none, some 0x400, none, none, none,
        none, none, some buf]) := by decide +kernel

-- model: vectors: `st.shared.v4.u32` of a list and of a vector register, `st.shared.v2.u64`
-- through a 32-bit register with an offset, and `st.local.v2.u32`
example : run [ins "mov" ["u64"] [r "%a", r "s"], ins "mov" ["u32"] [r "%r1", r "s"],
      ins "mov" ["u32"] [r "%r2", n 0x01020304], ins "mov" ["u32"] [r "%r3", n 0x05060708],
      ins "st" ["shared", "v4", "u32"] [at' "%r1" 16,
        .braces [.ident "%r2", .ident "%r3", .imm (.int 7), .imm (.int 9)]],
      ins "mov" ["u32"] [sel "%v4" 0, n 11], ins "mov" ["u32"] [sel "%v4" 1, n 12],
      ins "mov" ["u32"] [sel "%v4" 2, n 13], ins "mov" ["u32"] [sel "%v4" 3, n 14],
      ins "st" ["shared", "v4", "u32"] [at' "%r1" 32, r "%v4"],
      ins "add" ["u32"] [r "%r1", r "%r1", n 8],
      ins "st" ["shared", "v2", "u64"] [at' "%r1" 40, .braces [.ident "%buf", .imm (.int 21)]],
      ins "ld" ["shared", "u64"] [r "%x", at' "%a" 16], ins "ld" ["shared", "u64"] [r "%y", at' "%a" 24],
      ins "ld" ["shared", "u64"] [r "%z", at' "%a" 32], ins "ld" ["shared", "u64"] [r "%t", at' "%a" 40],
      ins "ld" ["shared", "u64"] [r "%b", at' "%a" 48], ins "ld" ["shared", "u64"] [r "%e", at' "%a" 56],
      ins "mov" ["u32"] [r "%r4", r "l"], ins "mov" ["u64"] [r "%k", r "l"],
      ins "st" ["local", "v2", "u32"] [at' "%r4" 8, .braces [.ident "%r3", .ident "%r2"]],
      ins "ld" ["local", "u64"] [r "%m", at' "%k" 8]]
    = some (.inr [some 0x0506070801020304, some 0x0000000900000007, some 0x0000000c0000000b,
        some 0x0000000e0000000d, some 0x400, some buf, some 21, some 0x100,
        some 0x0102030405060708, none, some buf]) := by decide +kernel

-- device: 16 bits, in the probe: `st` through a register of 16 bits is not defined
-- (`docs/deviations.md`, D31), so a kernel with one is not linked
example : (run [ins "mov" ["u64"] [r "%a", r "s"], ins "mov" ["u32"] [r "%r1", r "s"],
      ins "cvt" ["u16", "u32"] [r "%h", r "%r1"],
      ins "st" ["shared", "u64"] [at' "%h" 8, n 77]]).isNone = true := by decide +kernel
-- and of 8 bits
example : (run [ins "mov" ["u32"] [r "%r1", n 0], ins "cvt" ["u8", "u32"] [r "%c", r "%r1"],
      ins "st" ["shared", "u32"] [at' "%c" 1024, n 5]]).isNone = true := by decide +kernel

-- model: guards: `%buf` is not zero
example : run [ins "mov" ["u64"] [r "%a", r "s"], ins "st" ["shared", "u64"] [at' "%a", n 5],
      ins "st" ["shared", "u64"] [at' "%a" 8, n 6],
      ins "setp" ["eq", "u64"] [r "%p", r "%buf", n 0], ins "setp" ["ne", "u64"] [r "%q", r "%buf", n 0],
      ins "mov" ["u32"] [r "%r1", r "s"],
      ins "st" ["shared", "u64"] [at' "%r1", n 7] (gd "%p"),
      ins "st" ["shared", "u64"] [at' "%r1" 8, n 8] (gd "%q"),
      ins "ld" ["shared", "u64"] [r "%x", at' "%a"], ins "ld" ["shared", "u64"] [r "%y", at' "%a" 8]]
    = some (.inr [some 5, some 8, none, none, some 0x400, none, none, none, none, none,
        some buf]) := by decide +kernel

end Kernels

end PTX.Tests.Instructions.StAddr
