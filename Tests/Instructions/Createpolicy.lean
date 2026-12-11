module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `createpolicy`

What the decoder of `PTXLean/Instructions/Createpolicy.lean` says, with an example for each
case of `scripts/probes/instructions.sh` under the same name; and kernels: the cases of
`scripts/probes/createpolicy.py`, run with the bits the device gave as the answers of the
oracle, and what the section makes undefined.
-/

namespace PTX.Tests.Instructions.Createpolicy

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

def cp (mods : List String) (ops : List Operand) (g : Option Guard := none) : Stmt :=
  ins "createpolicy" mods ops g
def range (ops : List Operand) (g : Option Guard := none) : Stmt :=
  cp ["range", "L2::evict_last", "b64"] ops g
def frac (ops : List Operand) (g : Option Guard := none) : Stmt :=
  cp ["fractional", "L2::evict_last", "b64"] ops g
def cvt (ops : List Operand) (g : Option Guard := none) : Stmt := cp ["cvt", "L2", "b64"] ops g
def at_ (name : String) (off : Int := 0) : Operand :=
  .brackets [.atom (if off == 0 then .ident name
    else .sum name (if off < 0 then .un .neg (.int off.natAbs) else .int off.toNat))]
def f32c (bits : Nat) : Operand := .const (.f32Bits (BitVec.ofNat 32 bits))
def f64c (bits : Nat) : Operand := .const (.f64Bits (BitVec.ofNat 64 bits))
def bucket : Operand := .atom .bucket

/-! ### Forms -/

-- createpolicy-range
example : verdict (range [r "%d", at_ "g", n 64, n 128]) = .accepted := by decide +kernel
-- createpolicy-range-secondary
example : verdict (cp ["range", "L2::evict_last", "L2::evict_first", "b64"] [r "%d", at_ "g", n 64, n 128])
    = .accepted := by decide +kernel
-- createpolicy-range-global
example : verdict (cp ["range", "global", "L2::evict_normal", "L2::evict_unchanged", "b64"]
    [r "%bd", at_ "g" 8, n 0, n 0]) = .accepted := by decide +kernel
-- createpolicy-range-unchanged-first
example : verdict (cp ["range", "L2::evict_unchanged", "L2::evict_first", "b64"] [r "%d", at_ "g", n 64, n 128])
    = .accepted := by decide +kernel
-- createpolicy-range-register
example : verdict (range [r "%d", at_ "%d", r "%r", r "%r2"]) = .accepted := by decide +kernel
-- createpolicy-range-register-offset
example : verdict (cp ["range", "global", "L2::evict_first", "b64"] [r "%d", at_ "%d" (-8), r "%s", r "%br"])
    = .accepted := by decide +kernel
-- createpolicy-range-register-u32
example : verdict (range [r "%d", at_ "%r", n 64, n 128]) = .accepted := by decide +kernel
-- createpolicy-range-global-register-u32
example : verdict (cp ["range", "global", "L2::evict_last", "b64"] [r "%d", at_ "%r", n 64, n 128])
    = .accepted := by decide +kernel
-- createpolicy-range-register-u16
example : verdict (range [r "%d", at_ "%h", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-register-u8
example : verdict (range [r "%d", at_ "%b", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-component-address
example : verdict (range [r "%d", .brackets [.atom (.ident "%vd" (some 0))], n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-generic-shared: PTX, and undefined at run time
example : verdict (range [r "%d", at_ "s", n 64, n 128]) = .accepted := by decide +kernel
-- createpolicy-range-generic-local: the same
example : verdict (range [r "%d", at_ "l", n 64, n 128]) = .accepted := by decide +kernel
-- createpolicy-range-global-shared
example : verdict (cp ["range", "global", "L2::evict_last", "b64"] [r "%d", at_ "s", n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-const
example : verdict (range [r "%d", at_ "c", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-param
example : verdict (range [r "%d", at_ "pa", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-constant-address
example : verdict (range [r "%d", .brackets [.atom (.imm (.int 100))], n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-no-brackets
example : verdict (range [r "%d", r "%d", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-function
example : verdict (range [r "%d", at_ "nop", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-shared-space
example : verdict (cp ["range", "shared", "L2::evict_last", "b64"] [r "%d", at_ "s", n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-two-addresses
example : verdict (range [r "%d", .brackets [.atom (.ident "%d"), .atom (.ident "%d")], n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-sizes-equal
example : verdict (range [r "%d", at_ "g", neg 1, neg 1]) = .accepted := by decide +kernel
-- createpolicy-range-sizes-largest
example : verdict (range [r "%d", at_ "g", n 0xffffffff, n 0xffffffff]) = .accepted := by decide +kernel
-- createpolicy-range-sizes-unsigned
example : verdict (range [r "%d", at_ "g", n 1, n 0x80000000]) = .accepted := by decide +kernel
-- createpolicy-range-sizes-unsigned-low
example : verdict (range [r "%d", at_ "g", n 5, neg 1]) = .accepted := by decide +kernel
-- createpolicy-range-primary-greater
example : verdict (range [r "%d", at_ "g", n 128, n 64]) = .invalid := by decide +kernel
-- createpolicy-range-primary-greater-unsigned
example : verdict (range [r "%d", at_ "g", n 0x80000000, n 1]) = .invalid := by decide +kernel
-- createpolicy-range-primary-greater-negative
example : verdict (range [r "%d", at_ "g", neg 1, n 5]) = .invalid := by decide +kernel
-- createpolicy-range-wide-total: the low 32 bits of the constant, 0
example : verdict (range [r "%d", at_ "g", n 64, n 0x100000000]) = .invalid := by decide +kernel
-- createpolicy-range-size-expression
example : verdict (range [r "%d", at_ "g", n 64, .const (.bin .add (.int 1) (.int 127))])
    = .accepted := by decide +kernel
-- createpolicy-range-size-registers
example : verdict (range [r "%d", at_ "g", n 64, r "%r"]) = .accepted := by decide +kernel
-- createpolicy-range-size-u16
example : verdict (range [r "%d", at_ "g", r "%h", r "%r"]) = .invalid := by decide +kernel
-- createpolicy-range-size-u64
example : verdict (range [r "%d", at_ "g", r "%d", r "%r"]) = .invalid := by decide +kernel
-- createpolicy-range-size-f32
example : verdict (range [r "%d", at_ "g", r "%f", r "%r"]) = .invalid := by decide +kernel
-- createpolicy-range-size-component
example : verdict (range [r "%d", at_ "g", r "%r", sel "%v" 0]) = .invalid := by decide +kernel
-- createpolicy-range-size-sreg
example : verdict (range [r "%d", at_ "g", sel "%tid" 0, r "%r"]) = .invalid := by decide +kernel
-- createpolicy-range-size-float
example : verdict (range [r "%d", at_ "g", dec 1, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-size-variable
example : verdict (range [r "%d", at_ "g", r "n", n 128]) = .invalid := by decide +kernel
-- createpolicy-range-dest-b64
example : verdict (range [r "%bd", at_ "g", n 64, n 128]) = .accepted := by decide +kernel
-- createpolicy-range-dest-f64
example : verdict (range [r "%fd", at_ "g", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-dest-u32
example : verdict (range [r "%r", at_ "g", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-dest-b128
example : verdict (range [r "%q", at_ "g", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-dest-bucket
example : verdict (range [bucket, at_ "g", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-dest-component
example : verdict (range [sel "%vd" 0, at_ "g", n 64, n 128]) = .accepted := by decide +kernel
-- createpolicy-range-guard
example : verdict (range [r "%d", at_ "g", n 64, n 128] (gd "%p")) = .accepted := by decide +kernel
-- createpolicy-range-guard-component: DEVICE, D1
example : verdict (range [sel "%vd" 1, at_ "g", n 64, n 128] (gd "%p")) = .undefined := by
  decide +kernel
-- createpolicy-range-u64
example : verdict (cp ["range", "L2::evict_last", "u64"] [r "%d", at_ "g", n 64, n 128]) = .invalid := by
  decide +kernel
-- createpolicy-range-no-type
example : verdict (cp ["range", "L2::evict_last"] [r "%d", at_ "g", n 64, n 128]) = .invalid := by
  decide +kernel
-- createpolicy-range-no-priority
example : verdict (cp ["range", "b64"] [r "%d", at_ "g", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-secondary-last
example : verdict (cp ["range", "L2::evict_first", "L2::evict_last", "b64"] [r "%d", at_ "g", n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-secondary-normal
example : verdict (cp ["range", "L2::evict_first", "L2::evict_normal", "b64"] [r "%d", at_ "g", n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-three-priorities
example : verdict (cp ["range", "L2::evict_last", "L2::evict_first", "L2::evict_first", "b64"]
    [r "%d", at_ "g", n 64, n 128]) = .invalid := by decide +kernel
-- createpolicy-range-global-after: STRICTER, the syntax has the state space before the priorities
example : verdict (cp ["range", "L2::evict_last", "global", "b64"] [r "%d", at_ "g", n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-type-first: STRICTER, the syntax has the type last
example : verdict (cp ["range", "b64", "L2::evict_first"] [r "%d", at_ "g", n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-two-spaces
example : verdict (cp ["range", "global", "global", "L2::evict_last", "b64"] [r "%d", at_ "g", n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-global-first
example : verdict (cp ["global", "range", "L2::evict_last", "b64"] [r "%d", at_ "g", n 64, n 128])
    = .invalid := by decide +kernel
-- createpolicy-range-three-operands
example : verdict (range [r "%d", at_ "g", n 64]) = .invalid := by decide +kernel
-- createpolicy-range-five-operands
example : verdict (range [r "%d", at_ "g", n 64, n 128, n 1]) = .invalid := by decide +kernel
-- createpolicy-range-fabric: PART, refused by name (PTX 9.4, which this ptxas does not know)
example : verdict (cp ["range", "fabric", "L2::evict_last", "b64"]
    [r "%d", .brackets [.atom (.ident "%d"), .atom (.ident "%d")], n 64, n 128]) = .undefined := by
  decide +kernel
-- createpolicy-range-fabric-one-address
example : verdict (cp ["range", "fabric", "L2::evict_last", "b64"] [r "%d", at_ "%d", n 64, n 128])
    = .invalid := by decide +kernel
-- The fabric form checks the sizes and the destination as `.range` does.
example : [verdict (cp ["range", "fabric", "L2::evict_last", "b64"]
      [r "%d", .brackets [.atom (.ident "%d"), .atom (.ident "%d")], n 128, n 64]),
    verdict (cp ["range", "fabric", "L2::evict_last", "b64"]
      [r "%fd", .brackets [.atom (.ident "%d"), .atom (.ident "%d")], n 64, n 128])]
    = [.invalid, .invalid] := by decide +kernel
-- createpolicy-fractional
example : verdict (frac [r "%d", dec 1]) = .accepted := by decide +kernel
-- createpolicy-fractional-default
example : verdict (frac [r "%d"]) = .accepted := by decide +kernel
-- createpolicy-fractional-secondary
example : verdict (cp ["fractional", "L2::evict_last", "L2::evict_unchanged", "b64"] [r "%d", dec (1/2)])
    = .accepted := by decide +kernel
-- createpolicy-fractional-normal
example : verdict (cp ["fractional", "L2::evict_normal", "L2::evict_first", "b64"] [r "%bd", dec (1/4)])
    = .accepted := by decide +kernel
-- createpolicy-fractional-bits
example : verdict (frac [r "%d", f32c 0x3F000000]) = .accepted := by decide +kernel
-- createpolicy-fractional-double
example : verdict (frac [r "%d", f64c 0x3FE0000000000000]) = .accepted := by decide +kernel
-- createpolicy-fractional-least
example : verdict (frac [r "%d", f32c 0x00000001]) = .accepted := by decide +kernel
-- createpolicy-fractional-rounds-to-one
example : verdict (frac [r "%d", f64c 0x3FF0000000000001]) = .accepted := by decide +kernel
-- createpolicy-fractional-zero
example : verdict (frac [r "%d", dec 0]) = .invalid := by decide +kernel
-- createpolicy-fractional-negative-zero
example : verdict (frac [r "%d", f32c 0x80000000]) = .invalid := by decide +kernel
-- createpolicy-fractional-above-one
example : verdict (frac [r "%d", f32c 0x3F800001]) = .invalid := by decide +kernel
-- createpolicy-fractional-nan
example : verdict (frac [r "%d", f32c 0x7FC00000]) = .invalid := by decide +kernel
-- createpolicy-fractional-infinity
example : verdict (frac [r "%d", f32c 0xFF800000]) = .invalid := by decide +kernel
-- createpolicy-fractional-negative
example : verdict (frac [r "%d", .const (.un .neg (.float (1/2)))]) = .invalid := by decide +kernel
-- createpolicy-fractional-rounds-to-zero
example : verdict (frac [r "%d", f64c 0x3690000000000000]) = .invalid := by decide +kernel
-- createpolicy-fractional-integer
example : verdict (frac [r "%d", n 1]) = .invalid := by decide +kernel
-- createpolicy-fractional-register
example : verdict (frac [r "%d", r "%f"]) = .accepted := by decide +kernel
-- createpolicy-fractional-b32
example : verdict (frac [r "%d", r "%br"]) = .accepted := by decide +kernel
-- createpolicy-fractional-component
example : verdict (frac [r "%d", sel "%vf" 0]) = .accepted := by decide +kernel
-- createpolicy-fractional-u32
example : verdict (frac [r "%d", r "%r"]) = .invalid := by decide +kernel
-- createpolicy-fractional-f64
example : verdict (frac [r "%d", r "%fd"]) = .invalid := by decide +kernel
-- createpolicy-fractional-f16
example : verdict (frac [r "%d", r "%fh"]) = .invalid := by decide +kernel
-- createpolicy-fractional-variable
example : verdict (frac [r "%d", r "pa"]) = .invalid := by decide +kernel
-- createpolicy-fractional-global
example : verdict (cp ["fractional", "global", "L2::evict_last", "b64"] [r "%d", dec (1/4)])
    = .invalid := by decide +kernel
-- createpolicy-fractional-secondary-last
example : verdict (cp ["fractional", "L2::evict_last", "L2::evict_last", "b64"] [r "%d", dec (1/4)])
    = .invalid := by decide +kernel
-- createpolicy-fractional-three
example : verdict (frac [r "%d", dec (1/4), dec (1/2)]) = .invalid := by decide +kernel
-- createpolicy-fractional-dest-f64
example : verdict (frac [r "%fd", dec (1/4)]) = .invalid := by decide +kernel
-- createpolicy-fractional-dest-component
example : verdict (frac [sel "%vd" 1, dec (1/4)]) = .accepted := by decide +kernel
-- createpolicy-fractional-guard
example : verdict (frac [r "%d", r "%f"] (gd "%p")) = .accepted := by decide +kernel
-- createpolicy-fractional-type-first: STRICTER, the syntax has the type last
example : verdict (cp ["fractional", "b64", "L2::evict_first"] [r "%d"]) = .invalid := by
  decide +kernel
-- createpolicy-cvt
example : verdict (cvt [r "%d", r "%bd"]) = .accepted := by decide +kernel
-- createpolicy-cvt-u64
example : verdict (cvt [r "%bd", r "%d"]) = .accepted := by decide +kernel
-- createpolicy-cvt-component-source
example : verdict (cvt [r "%d", sel "%vd" 0]) = .accepted := by decide +kernel
-- createpolicy-cvt-component-dest
example : verdict (cvt [sel "%vd" 0, r "%d"]) = .accepted := by decide +kernel
-- createpolicy-cvt-constant: STRICTER, "the source operand access-property is a 64-bit opaque register"
example : verdict (cvt [r "%d", n 5]) = .invalid := by decide +kernel
-- createpolicy-cvt-f64
example : verdict (cvt [r "%d", r "%fd"]) = .invalid := by decide +kernel
-- createpolicy-cvt-u32
example : verdict (cvt [r "%d", r "%r"]) = .invalid := by decide +kernel
-- createpolicy-cvt-sreg
example : verdict (cvt [r "%d", r "%clock64"]) = .invalid := by decide +kernel
-- createpolicy-cvt-variable
example : verdict (cvt [r "%d", r "g"]) = .invalid := by decide +kernel
-- createpolicy-cvt-one
example : verdict (cvt [r "%d"]) = .invalid := by decide +kernel
-- createpolicy-cvt-three
example : verdict (cvt [r "%d", r "%bd", n 1]) = .invalid := by decide +kernel
-- createpolicy-cvt-no-level
example : verdict (cp ["cvt", "b64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- createpolicy-cvt-priority
example : verdict (cp ["cvt", "L2", "L2::evict_last", "b64"] [r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- createpolicy-cvt-L1
example : verdict (cp ["cvt", "L1", "b64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- createpolicy-cvt-u64-type
example : verdict (cp ["cvt", "L2", "u64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- createpolicy-cvt-bucket
example : verdict (cvt [bucket, r "%d"]) = .invalid := by decide +kernel
-- createpolicy-cvt-guard
example : verdict (cvt [r "%d", r "%bd"] (gd "%p" true)) = .accepted := by decide +kernel
-- createpolicy-level-first
example : verdict (cp ["L2", "cvt", "b64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- createpolicy-no-kind
example : verdict (cp ["L2::evict_last", "b64"] [r "%d", dec (1/2)]) = .invalid := by
  decide +kernel

/-! ### Kernels

The kernels of `scripts/probes/createpolicy.py`, as far as the instruction: the operands
are put into the registers with `mov` instead of being loaded. The module has a `.global`
array `g` and a `.shared` array `s` of 64 bytes; the registers are `%pol`, `%a`, `%x`
(`.u64`), `%p`, `%t` (`.u32`), `%f` (`.f32`) and `%q` (`.pred`). `%a` holds an address of
global memory, inside `g`. -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u64 "%pol", reg u64 "%a", reg u64 "%x", reg u32 "%p", reg u32 "%t", reg f32 "%f",
   reg pred "%q"]

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 64⟩, some ⟨0, 64⟩], funcVars := [[]],
    funcs := [0x80000000] }

def world (body : List Stmt) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var (var .global b8 "g" [some 64]), .var (var .shared b8 "s" [some 64]),
     kernel (regs ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {}, shared := [[Region.zeros 0 64]],
        frames := [[[]]] }).map (m, ·)

/-- The operands of the probe: `%pol` 0x707, `%x` 0x606, `%p` 0x202, `%t` 0x303, `%f` 0.5,
`%a` the address 0x100010, and `%q` whether `%p` is 0 (it is not). -/
def setup : List Stmt :=
  [ins "mov" ["u64"] [r "%pol", n 0x707], ins "mov" ["u64"] [r "%x", n 0x606],
   ins "mov" ["u32"] [r "%p", n 0x202], ins "mov" ["u32"] [r "%t", n 0x303],
   ins "mov" ["b32"] [r "%f", f32c 0x3F000000], ins "mov" ["u64"] [r "%a", n 0x100010],
   ins "setp" ["eq", "u32"] [r "%q", r "%p", n 0]]

/-- The run of a kernel by one thread as far as its `ret`, under an oracle: why it
stopped; or the registers `%pol`, `%a`, `%x`, `%p`, `%t`, `%f`, and how many answers of
the oracle are left. -/
def run (body : List Stmt) (oracle : List Nat) :
    Option (Stop ⊕ (List (Option Nat) × Nat)) :=
  (world (setup ++ body)).map fun (m, M) =>
    let steps := ((setup ++ body).filter fun st => match st with | .instr _ => true | _ => false).length
    match Run.exec PTX.Instructions.semantics m (List.replicate steps ⟨0, 0⟩) ⟨M, oracle⟩ with
    | .error e => .inl e
    | .ok s    =>
      let th := s.machine.thread? ⟨0, 0⟩
      let get (i : Nat) (t : DataType) : Option Nat :=
        th.bind fun th => (th.readReg ⟨i, ⟨t, 1⟩⟩).map BitVec.toNat
      .inr ([get 0 u64, get 1 u64, get 2 u64, get 3 u32, get 4 u32, get 5 f32], s.oracle.length)

/-- What the probe stores of a kernel that runs to the end, with the policy `pol`: the
other registers as they were. -/
def kept (pol : Nat) (x : Nat := 0x606) : Option (Stop ⊕ (List (Option Nat) × Nat)) :=
  some (.inr ([some pol, some 0x100010, some x, some 0x202, some 0x303, some 0x3F000000], 0))

-- range, generic, a register (`%a` in `g`; in the probe it is in the buffer), with the
-- bits the device gave
example : run [cp ["range", "L2::evict_last", "L2::evict_first", "b64"] [r "%pol", at_ "%a", r "%p", r "%t"]]
    [0x1d00002000000000] = kept 0x1d00002000000000 := by decide +kernel
-- range, .global, a register with offset
example : run [cp ["range", "global", "L2::evict_normal", "b64"] [r "%pol", at_ "%a" 64, n 4096, n 8192]]
    [0x1e00004000000000] = kept 0x1e00004000000000 := by decide +kernel
-- range, a variable
example : run [cp ["range", "L2::evict_unchanged", "b64"] [r "%pol", at_ "g" 8, n 0, n 0xffffffff]]
    [0x18d6c02000000000] = kept 0x18d6c02000000000 := by decide +kernel
-- range, .global, a variable
example : run [cp ["range", "global", "L2::evict_first", "L2::evict_unchanged", "b64"]
      [r "%pol", at_ "g", r "%t", r "%t"]]
    [0x1a00002000000000] = kept 0x1a00002000000000 := by decide +kernel
-- fractional, no fraction
example : run [frac [r "%pol"]] [0x14f0000000000000] = kept 0x14f0000000000000 := by
  decide +kernel
-- fractional, a constant
example : run [cp ["fractional", "L2::evict_first", "L2::evict_unchanged", "b64"] [r "%pol", dec (1/4)]]
    [0x1230000000000000] = kept 0x1230000000000000 := by decide +kernel
-- fractional, a register
example : run [cp ["fractional", "L2::evict_unchanged", "L2::evict_first", "b64"] [r "%pol", r "%f"]]
    [0x1170000000000000] = kept 0x1170000000000000 := by decide +kernel
-- fractional, the least fraction
example : run [cp ["fractional", "L2::evict_normal", "b64"] [r "%pol", f32c 1]]
    [0x1600000000000000] = kept 0x1600000000000000 := by decide +kernel
-- cvt of a policy: two answers, one for each instruction
example : run [cp ["fractional", "L2::evict_last", "b64"] [r "%pol", dec (1/2)], cvt [r "%pol", r "%pol"]]
    [0x1470000000000000, 0x1470000000000000] = kept 0x1470000000000000 := by decide +kernel
-- cvt of any bits
example : run [cvt [r "%pol", r "%x"]] [0x606] = kept 0x606 := by decide +kernel
-- guard that fails: nothing is asked, and `%pol` keeps its value
example : run [range [r "%pol", at_ "%a", r "%p", r "%t"] (gd "%q"), cvt [r "%pol", r "%x"] (gd "%q")]
    [] = kept 0x707 := by decide +kernel

/-! #### The bits are the oracle's

Any bits, and other bits each time: the model does not say that two executions with the
same operands give the same policy. Without an answer there is no run. -/

example : run [frac [r "%pol"], frac [r "%x"]] [1, 2] = kept 1 2 := by decide +kernel
example : run [cvt [r "%pol", r "%x"]] [0xffffffffffffffff] = kept 0xffffffffffffffff := by
  decide +kernel
example : run [frac [r "%pol"]] [] = some (.inl .noAnswer) := by decide +kernel
-- An answer is asked only of the instruction: the third is left.
example : run [frac [r "%pol"], cvt [r "%x", r "%pol"]] [5, 6, 7] = some (.inr
    ([some 5, some 0x100010, some 6, some 0x202, some 0x303, some 0x3F000000], 1)) := by
  decide +kernel
-- A component of a vector register as destination.
example : ((world [.decl { decl .reg b64 "%vd" with type := .data ⟨b64, 2⟩ },
      ins "mov" ["u64"] [sel "%vd" 0, n 3], cvt [sel "%vd" 1, sel "%vd" 0]]).map fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (List.replicate 2 ⟨0, 0⟩) ⟨M, [9]⟩ with
    | .ok s => ((s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨7, ⟨b64, 2⟩⟩).map BitVec.toNat)
    | .error _ => none)
    = some (some (9 * 2 ^ 64 + 3)) := by decide +kernel

/-! #### What the section makes undefined, and what it does not -/

def violated (what : String) : Option (Stop ⊕ (List (Option Nat) × Nat)) :=
  some (.inl (.failed (.undefined (.violated what))))

-- `primary-size` greater than `total-size`, in registers (the probe's undefined case:
-- `%t` is 0x303, `%p` 0x202).
example : run [range [r "%pol", at_ "%a", r "%t", r "%p"]] [1]
    = violated "createpolicy: primary-size greater than total-size" := by decide +kernel
-- A generic address in the window of shared memory: a variable of `.shared`, and a
-- register (196608 is in the window of shared memory); with `.global` the register is
-- an address of global memory, and the section has no rule for it.
example : [run [range [r "%pol", at_ "s", n 64, n 128]] [1],
    run [ins "mov" ["u64"] [r "%a", n 196608], range [r "%pol", at_ "%a", n 64, n 128]] [1],
    run [ins "mov" ["u64"] [r "%a", n 196608],
      cp ["range", "global", "L2::evict_last", "b64"] [r "%pol", at_ "%a", n 64, n 128]] [1]]
    = [violated "createpolicy: an address that is not in the window of .global",
       violated "createpolicy: an address that is not in the window of .global",
       some (.inr ([some 1, some 196608, some 0x606, some 0x202, some 0x303, some 0x3F000000], 0))] := by
  decide +kernel
-- The window of the kernel parameters counts as global (6.4.1.1).
example : run [ins "mov" ["u64"] [r "%a", n (windows.param.base + 4)],
      range [r "%pol", at_ "%a", n 64, n 128]] [1]
    = some (.inr ([some 1, some (windows.param.base + 4), some 0x606, some 0x202, some 0x303,
        some 0x3F000000], 0)) := by decide +kernel
-- A fraction outside (0.0, 1.0] in a register: 0.0, -0.0, 2.0, a NaN, and the number
-- after 1.0; 1.0 itself is in.
example : [0x00000000, 0x80000000, 0x40000000, 0x7FC00000, 0x3F800001].map (fun b =>
      run [ins "mov" ["b32"] [r "%f", f32c b], frac [r "%pol", r "%f"]] [1])
    = List.replicate 5 (violated "createpolicy: a fraction outside (0.0, 1.0]") := by
  decide +kernel
example : run [ins "mov" ["b32"] [r "%f", f32c 0x3F800000], frac [r "%pol", r "%f"]] [1]
    = some (.inr ([some 1, some 0x100010, some 0x606, some 0x202, some 0x303, some 0x3F800000], 0)) := by
  decide +kernel
-- The sizes equal, and `total-size` the largest: defined.
example : run [range [r "%pol", at_ "%a", n 0xffffffff, n 0xffffffff]] [1] = kept 1 := by
  decide +kernel
-- A register that was never written, as the access property.
example : (world [cvt [r "%pol", r "%x"]]).map (fun (m, M) =>
      match Run.exec PTX.Instructions.semantics m [⟨0, 0⟩] ⟨M, [1]⟩ with
      | .error (.failed (.undefined (.unwritten _))) => true
      | _ => false) = some true := by decide +kernel

end PTX.Tests.Instructions.Createpolicy
