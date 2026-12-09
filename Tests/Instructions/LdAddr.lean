module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `ld` through an address register of less than 64 bits

A register of 32, 16 or 8 bits holds an address that is extended with zeros (6.4.1;
`PTXLean/Instructions/Address.lean`, which `ld` asks with `Parsed.getNarrow`). Here: the
kernels of `scripts/probes/ld-addr.py` whose names begin with `model:`, run by the model.
What the decoder says of these forms is in `Tests/Instructions/Ld.lean`.
-/

namespace PTX.Tests.Instructions.LdAddr

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

def at' (x : String) (off : Nat := 0) : Operand :=
  if off == 0 then .brackets [.atom (.ident x)] else .brackets [.atom (.sum x (.int off))]
def atn (x : String) (off : Nat) : Operand := .brackets [.atom (.sum x (.un .neg (.int off)))]
def neg (k : Nat) : Operand := .const (.un .neg (.int k))

/-! ### Kernels

The kernels of `scripts/probes/ld-addr.py` whose names begin with `model:`, run by the
model, under the same names: the same instructions, without the stores of the results to
the host's buffer, which the probe adds at the end; here the registers are read at the
end. The layout is the model's, as on the device where it matters: `s` at `0x400`, `pad`
at `0x440`, `hi` at `0x8440` and `mb` at `0x8450` in shared memory, where `pad` has 16 bytes
and not the 32768 of the probe, which only make the device place `hi` there;
`c` at 0 in constant memory, with the bytes 1, 8, 15, ...; `g` at `0x100000` in global
memory; the kernel's `l` at `0x100` in local memory; the kernel parameter `pbuf` at `0x10`
in parameter memory, which holds the address `0x200000` of a host buffer. One thread. The
registers `%x` to `%n` and `%buf` are `.u64`, numbers 0 to 10. -/

namespace Kernels

abbrev IForm := PTX.Instructions.Form

def constBytes : List Nat := (List.range 64).map fun k => (7 * k + 1) % 256

def arr (space : StateSpace) (name : String) (size : Nat) (init : List InitItem := [])
    (align : Nat := 16) : VarDecl :=
  { space, align := some align, type := .data ⟨b8, 1⟩, name, dims := [some size], init }

def regNames : List String := ["%x", "%y", "%z", "%t", "%a", "%b", "%e", "%k", "%m", "%n", "%buf"]

def items (body : List Stmt) : List Item :=
  [.var (arr .global "g" 64 (br ((List.range 64).map fun k => val (.int (k + 1))))),
   .var (arr .const "c" 64 (br (constBytes.map fun k => val (.int k)))),
   .var (arr .shared "s" 64), .var (arr .shared "pad" 16), .var (arr .shared "hi" 16),
   .var (var .shared b64 "mb"),
   .func { kind := .entry, name := "k", params := [par u64 "pbuf"],
           body := some ([.decl (arr .local "l" 64)] ++ regNames.map (reg u64 ·) ++
             [reg u32 "%r1", reg u32 "%r2", reg u32 "%r3", reg u32 "%r4", reg u32 "%r5",
              reg u32 "%r19", reg u32 "%r20", reg u32 "%r21", reg u32 "%r22", reg u32 "%r23",
              reg s32 "%si", reg b32 "%bi", reg u16 "%h", reg s16 "%hs", reg u8 "%c",
              .decl { decl .reg u32 "%v4" with type := .data ⟨u32, 4⟩ },
              .decl { decl .reg u32 "%v2" with type := .data ⟨u32, 2⟩ },
              .decl { decl .reg u64 "%vd" with type := .data ⟨u64, 2⟩ },
              reg pred "%p", reg pred "%q",
              ins "ld" ["param", "u64"] [r "%buf", mem "pbuf"]] ++ body ++ [ret]) }]

def kernelVars (m : LModule IForm) : List LVar := (m.funcs.getLast?.map (·.vars)).getD []

def frameAt (v : LVar) : Option Region :=
  if v.name == "l" then some (Region.zeros 0x100 64) else none

def launch (m : LModule IForm) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows,
                vars := [some ⟨0x100000, 64⟩, some ⟨0, 64⟩, some ⟨0x400, 64⟩,
                         some ⟨0x440, 16⟩, some ⟨0x8440, 16⟩, some ⟨0x8450, 8⟩],
                funcVars := [(kernelVars m).map fun _ => none], funcs := [0x80000000] },
    params := (kernelVars m).map fun v => if v.name == "pbuf" then some ⟨0x10, 8⟩ else none }

def start (m : LModule IForm) : Option Start :=
  ((launch m).layout.image m).bind fun img =>
    (img.global.alloc (Region.zeros 0x200000 64)).map fun global =>
      { args := [((List.range 8).map fun i => BitVec.ofNat 8 (0x200000 / 2 ^ (8 * i))).toArray],
        global, const := img.const,
        shared := [[Region.zeros 0x400 64, Region.zeros 0x440 16, Region.zeros 0x8440 16,
          Region.zeros 0x8450 8]],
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
def carry : Nat := 2 ^ 31 - 16
def stored (k : Nat) : Nat := 0x1111111111111111 * k

/-- `model: SPACE through a .RTY register` of the probe. -/
def spaceBody (space var : String) (store : Bool) (rty : String) : List Stmt :=
  let reg := if rty == "u32" then "%r1" else if rty == "s32" then "%si" else "%bi"
  let aty := if rty == "s32" then "s32" else "u32"
  -- The space without its sub-qualifier (no `String.splitOn`, which the kernel does not
  -- reduce).
  let named := if space == "local" || space == "const" then space else "shared"
  [ins "mov" ["u64"] [r "%a", r var]] ++
  (if store then [ins "st" [named, "u64"] [at' "%a" 8, n (stored 1)]] else []) ++
  [ins "mov" [rty] [r reg, r var], ins "ld" [space, "u64"] [r "%x", at' reg 8],
   ins "add" [aty] [r reg, r reg, n 12], ins "ld" [space, "u64"] [r "%y", atn reg 4],
   ins "add" [aty] [r reg, r reg, neg 4], ins "ld" [space, "u64"] [r "%z", at' reg],
   ins "sub" [aty] [r reg, r reg, n carry], ins "ld" [space, "u64"] [r "%t", at' reg carry]]

/-- What the probe checks of it: the four loads read `want`, and `%a` is the address of the
variable. -/
def spaceWant (addr want : Nat) : Option (Stop ⊕ List (Option Nat)) :=
  some (.inr [some want, some want, some want, some want, some addr, none, none, none, none,
    none, some buf])

def rtys : List String := ["u32", "s32", "b32"]

-- model: shared through a .u32, .s32 and .b32 register
example : rtys.map (fun t => run (spaceBody "shared" "s" true t))
    = rtys.map fun _ => spaceWant 0x400 (stored 1) := by decide +kernel
-- model: shared::cta through a .u32, .s32 and .b32 register
example : rtys.map (fun t => run (spaceBody "shared::cta" "s" true t))
    = rtys.map fun _ => spaceWant 0x400 (stored 1) := by decide +kernel
-- model: shared::cluster through a .u32, .s32 and .b32 register: a launch without a cluster
example : rtys.map (fun t => run (spaceBody "shared::cluster" "s" true t))
    = rtys.map fun _ => spaceWant 0x400 (stored 1) := by decide +kernel
-- model: local through a .u32, .s32 and .b32 register
example : rtys.map (fun t => run (spaceBody "local" "l" true t))
    = rtys.map fun _ => spaceWant 0x100 (stored 1) := by decide +kernel
-- model: const through a .u32, .s32 and .b32 register: the bytes 8 to 15 of the initializer
example : rtys.map (fun t => run (spaceBody "const" "c" false t))
    = rtys.map fun _ => spaceWant 0 0x6a635c554e474039 := by decide +kernel

-- model: compiled kernel: the lines `nvcc` writes for a `.shared` array, with the store
-- through the 64-bit address of `s`
example : run [ins "mov" ["u32"] [r "%r21", n 0x5a5a1234], ins "mov" ["b32"] [r "%r19", r "s"],
      ins "add" ["s32"] [r "%r20", r "%r19", n 8], ins "mov" ["u64"] [r "%a", r "s"],
      ins "st" ["shared", "b32"] [at' "%a" 8, r "%r21"],
      ins "ld" ["shared", "b32"] [r "%r22", at' "%r20"],
      ins "ld" ["shared", "b32"] [r "%r23", at' "%a" 8],
      ins "cvt" ["u64", "u32"] [r "%x", r "%r22"], ins "cvt" ["u64", "u32"] [r "%y", r "%r23"]]
    = some (.inr [some 0x5a5a1234, some 0x5a5a1234, none, none, some 0x400, none, none, none,
        none, none, some buf]) := by decide +kernel

-- The store of the compiled kernel as written, through `%r20`, which `st` takes since unit
-- 9.7.10.11 (`Tests/Instructions/StAddr.lean` runs the whole kernel as written).
example : (run [ins "mov" ["b32"] [r "%r19", r "s"], ins "add" ["s32"] [r "%r20", r "%r19", n 8],
      ins "st" ["shared", "b32"] [at' "%r20", r "%r21"]]).isNone = false := by decide +kernel

-- model: vectors
example : run [ins "mov" ["u64"] [r "%a", r "s"],
      ins "st" ["shared", "v2", "u64"] [at' "%a" 16, .braces [.ident "%a", .ident "%buf"]],
      ins "mov" ["u32"] [r "%r1", r "s"], ins "ld" ["shared", "v4", "u32"] [r "%v4", at' "%r1" 16],
      ins "cvt" ["u64", "u32"] [r "%x", sel "%v4" 0], ins "cvt" ["u64", "u32"] [r "%y", sel "%v4" 1],
      ins "cvt" ["u64", "u32"] [r "%z", sel "%v4" 2], ins "cvt" ["u64", "u32"] [r "%t", sel "%v4" 3],
      ins "mov" ["u32"] [r "%r2", r "l"], ins "mov" ["u32"] [r "%r3", n 0x01020304],
      ins "mov" ["u32"] [r "%r4", n 0x05060708], ins "mov" ["u64"] [r "%b", r "l"],
      ins "st" ["local", "v2", "u32"] [at' "%b" 8, .braces [.ident "%r3", .ident "%r4"]],
      ins "ld" ["local", "v2", "u32"] [r "%v2", at' "%r2" 8],
      ins "ld" ["local", "u64"] [r "%b", at' "%b" 8],
      ins "cvt" ["u64", "u32"] [r "%e", sel "%v2" 0], ins "cvt" ["u64", "u32"] [r "%k", sel "%v2" 1],
      ins "mov" ["u32"] [r "%r5", r "c"], ins "ld" ["const", "v2", "u64"] [r "%vd", at' "%r5" 16],
      ins "mov" ["u64"] [r "%m", sel "%vd" 0], ins "mov" ["u64"] [r "%n", sel "%vd" 1]]
    = some (.inr [some 0x400, some 0, some buf, some 0, some 0x400, some 0x0506070801020304,
        some 0x01020304, some 0x05060708, some 0xa29b948d867f7871, some 0xdad3ccc5beb7b0a9,
        some buf]) := by decide +kernel

-- model: 16 bits: a `.u16` register with the address of `s`, and a `.s16` register with
-- the address of `hi`, whose top bit is set: extended with zeros, it is `hi`
example : run [ins "mov" ["u64"] [r "%a", r "s"], ins "st" ["shared", "u64"] [at' "%a" 8, n 77],
      ins "st" ["shared", "u64"] [at' "%a", n 66], ins "st" ["shared", "u64"] [at' "%a" 16, n 55],
      ins "mov" ["u32"] [r "%r1", r "s"],
      ins "cvt" ["u16", "u32"] [r "%h", r "%r1"], ins "ld" ["shared", "u64"] [r "%x", at' "%h" 8],
      ins "ld" ["shared", "u64"] [r "%y", at' "%h"], ins "ld" ["shared", "u64"] [r "%z", at' "%h" 16],
      ins "mov" ["u64"] [r "%e", r "pad"], ins "mov" ["u64"] [r "%b", r "hi"],
      ins "st" ["shared", "u64"] [at' "%b", n 88], ins "mov" ["u32"] [r "%r2", r "hi"],
      ins "cvt" ["u16", "u32"] [r "%hs", r "%r2"], ins "ld" ["shared", "u64"] [r "%t", at' "%hs"]]
    = some (.inr [some 77, some 66, some 55, some 88, some 0x400, some 0x8440, some 0x440, none,
        none, none, some buf]) := by decide +kernel

-- model: 8 bits: a `.u8` register with the address `c+8`
example : run [ins "mov" ["u32"] [r "%r1", r "c"], ins "add" ["u32"] [r "%r1", r "%r1", n 8],
      ins "cvt" ["u8", "u32"] [r "%c", r "%r1"], ins "ld" ["const", "u64"] [r "%x", at' "%c"],
      ins "ld" ["const", "u64"] [r "%y", at' "%c" 8], ins "mov" ["u64"] [r "%a", r "c"]]
    = some (.inr [some 0x6a635c554e474039, some 0xa29b948d867f7871, none, none, some 0, none,
        none, none, none, none, some buf]) := by decide +kernel

-- model: guards: `%buf` is not zero
example : run [ins "mov" ["u64"] [r "%a", r "s"], ins "st" ["shared", "u64"] [at' "%a", n 5],
      ins "st" ["shared", "u64"] [at' "%a" 8, n 6],
      ins "setp" ["eq", "u64"] [r "%p", r "%buf", n 0], ins "setp" ["ne", "u64"] [r "%q", r "%buf", n 0],
      ins "mov" ["u32"] [r "%r1", r "s"],
      ins "mov" ["u64"] [r "%x", n 7], ins "ld" ["shared", "u64"] [r "%x", at' "%r1" 8] (gd "%p"),
      ins "mov" ["u64"] [r "%y", n 7], ins "ld" ["shared", "u64"] [r "%y", at' "%r1"] (gd "%q")]
    = some (.inr [some 7, some 5, none, none, some 0x400, none, none, none, none, none,
        some buf]) := by decide +kernel

end Kernels

end PTX.Tests.Instructions.LdAddr
