module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `prefetch` and `prefetchu`

What the decoder of `PTXLean/Instructions/Prefetch.lean` says, with an example for each
probe of `scripts/probes/instructions.sh` under the same name; the feature rows; and
kernels: with the prefetches and without them the registers and the memory are the same,
also where the address is that of no memory, and a register that was never written is
undefined as the address, as anywhere.
-/

namespace PTX.Tests.Instructions.Prefetch

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

/-! #### The examples of the section -/

-- prefetch-global-L1
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- prefetch-evict-last
example : verdict (ins "prefetch" ["global", "L2::evict_last"] [.brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- prefetchu
example : verdict (ins "prefetchu" ["L1"] [.brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- prefetch-tensormap-const: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["const", "tensormap"] [.brackets [.atom (.ident "c")]])
    = .undefined := by decide +kernel
-- prefetch-valid-addr: PART: `.valid_addr` and `.L1::32B` are PTX 9.4, which this ptxas does not know; outside this version (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["global", "L1::32B", "valid_addr"] [.brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel

/-! #### State spaces and levels -/

-- prefetch-global-L2
example : verdict (ins "prefetch" ["global", "L2"] [.brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- prefetch-local-L1
example : verdict (ins "prefetch" ["local", "L1"] [.brackets [.atom (.ident "l")]])
    = .accepted := by decide +kernel
-- prefetch-local-L2-register
example : verdict (ins "prefetch" ["local", "L2"] [.brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- prefetch-local-offset
example : verdict (ins "prefetch" ["local", "L2"] [.brackets [.atom (.sum "l" (.int 4))]])
    = .accepted := by decide +kernel
-- prefetch-generic-L1
example : verdict (ins "prefetch" ["L1"] [.brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- prefetch-generic-L2-global-var
example : verdict (ins "prefetch" ["L2"] [.brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- prefetch-generic-shared-var: COARSE: ptxas fails with an internal error (C7907; C7901 with -O0); the section makes it PTX
example : verdict (ins "prefetch" ["L1"] [.brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- prefetch-generic-local-var: COARSE: ptxas fails with an internal error (C7901)
example : verdict (ins "prefetch" ["L1"] [.brackets [.atom (.ident "l")]])
    = .undefined := by decide +kernel
-- prefetch-generic-const-var
example : verdict (ins "prefetch" ["L1"] [.brackets [.atom (.ident "c")]])
    = .invalid := by decide +kernel
-- prefetch-global-param-var
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "pbuf")]])
    = .invalid := by decide +kernel
-- prefetch-shared
example : verdict (ins "prefetch" ["shared", "L1"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- prefetch-const
example : verdict (ins "prefetch" ["const", "L1"] [.brackets [.atom (.ident "c")]])
    = .invalid := by decide +kernel
-- prefetch-param
example : verdict (ins "prefetch" ["param", "L1"] [.brackets [.atom (.ident "pa")]])
    = .invalid := by decide +kernel
-- prefetch-level-first: STRICTER: the syntax of the section has the state space before the level
example : verdict (ins "prefetch" ["L1", "global"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-no-level
example : verdict (ins "prefetch" ["global"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-bare
example : verdict (ins "prefetch" [] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-two-levels
example : verdict (ins "prefetch" ["global", "L1", "L2"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-type
example : verdict (ins "prefetch" ["global", "L1", "u32"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel

/-! #### Eviction priorities -/

-- prefetch-evict-normal-register
example : verdict (ins "prefetch" ["global", "L2::evict_normal"] [.brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- prefetch-evict-bits-register
example : verdict (ins "prefetch" ["global", "L2::evict_last"] [.brackets [.atom (.ident "%bd")]])
    = .accepted := by decide +kernel
-- prefetch-evict-generic: STRICTER: the syntax of the section has `prefetch.global.level::eviction_priority`
example : verdict (ins "prefetch" ["L2::evict_last"] [.brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- prefetch-evict-space-last: STRICTER: the syntax of the section has the state space first
example : verdict (ins "prefetch" ["L2::evict_last", "global"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-evict-local
example : verdict (ins "prefetch" ["local", "L2::evict_last"] [.brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- prefetch-evict-first
example : verdict (ins "prefetch" ["global", "L2::evict_first"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-evict-L1
example : verdict (ins "prefetch" ["global", "L1::evict_last"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-evict-with-level
example : verdict (ins "prefetch" ["global", "L2::evict_last", "L1"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel

/-! #### Prefetchu -/

-- prefetchu-global-var
example : verdict (ins "prefetchu" ["L1"] [.brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- prefetchu-offset
example : verdict (ins "prefetchu" ["L1"] [.brackets [.atom (.sum "g" (.int 8))]])
    = .accepted := by decide +kernel
-- prefetchu-shared-var: ptxas: "Non-generic address is not supported as operand for prefetchu instruction"; the decoder follows ptxas
example : verdict (ins "prefetchu" ["L1"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- prefetchu-local-var
example : verdict (ins "prefetchu" ["L1"] [.brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- prefetchu-L2
example : verdict (ins "prefetchu" ["L2"] [.brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- prefetchu-global
example : verdict (ins "prefetchu" ["global", "L1"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetchu-guard-negated
example : verdict (ins "prefetchu" ["L1"] [.brackets [.atom (.ident "%d")]] (gd "%p" true))
    = .accepted := by decide +kernel

/-! #### .tensormap -/

-- prefetch-tensormap: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["tensormap"] [.brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-const-offset: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["const", "tensormap"] [.brackets [.atom (.sum "c" (.int 8))]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-const-register: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["const", "tensormap"] [.brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-param-register: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["param", "tensormap"] [.brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-kernel-param: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["param", "tensormap"] [.brackets [.atom (.ident "pbuf")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-param-var: COARSE: "Illegal to take address of parameter 'pa'": not a parameter of the kernel; the decoder says not defined, as for every `.tensormap`
example : verdict (ins "prefetch" ["param", "tensormap"] [.brackets [.atom (.ident "pa")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-global-var: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["tensormap"] [.brackets [.atom (.ident "g")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-shared-var: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["tensormap"] [.brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-local-var: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["tensormap"] [.brackets [.atom (.ident "l")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-generic-param
example : verdict (ins "prefetch" ["tensormap"] [.brackets [.atom (.ident "pbuf")]])
    = .invalid := by decide +kernel
-- prefetch-tensormap-generic-const
example : verdict (ins "prefetch" ["tensormap"] [.brackets [.atom (.ident "c")]])
    = .invalid := by decide +kernel
-- prefetch-tensormap-global
example : verdict (ins "prefetch" ["global", "tensormap"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-tensormap-space-last: STRICTER: the syntax of the section has the state space first
example : verdict (ins "prefetch" ["tensormap", "const"] [.brackets [.atom (.ident "c")]])
    = .invalid := by decide +kernel

/-! #### The address -/

-- prefetch-var-offset
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.sum "g" (.int 8))]])
    = .accepted := by decide +kernel
-- prefetch-register-offset
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.sum "%d" (.int 8))]])
    = .accepted := by decide +kernel
-- prefetch-large-offset: STRICTER: an offset is a signed 32-bit number (6.4.1)
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.sum "g" (.int 4294967296))]])
    = .invalid := by decide +kernel
-- prefetch-register-u32
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- prefetch-generic-register-u32
example : verdict (ins "prefetch" ["L1"] [.brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- prefetch-s32-register
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "%s")]])
    = .invalid := by decide +kernel
-- prefetchu-register-u32
example : verdict (ins "prefetchu" ["L1"] [.brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- prefetch-local-register-u32: PART: an address register of 32 bits
example : verdict (ins "prefetch" ["local", "L1"] [.brackets [.atom (.ident "%r")]])
    = .undefined := by decide +kernel
-- prefetch-local-register-u16: PART: an address register of 16 bits
example : verdict (ins "prefetch" ["local", "L1"] [.brackets [.atom (.ident "%h")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-const-register-u32: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a)
example : verdict (ins "prefetch" ["const", "tensormap"] [.brackets [.atom (.ident "%r")]])
    = .undefined := by decide +kernel
-- prefetch-tensormap-generic-register-u32: PART: `.tensormap` has a meaning only where a tensor map is at the address, which the core cannot ask (docs/coverage.md, 5a); ptxas takes a register of 32 bits as a generic address here
example : verdict (ins "prefetch" ["tensormap"] [.brackets [.atom (.ident "%r")]])
    = .undefined := by decide +kernel
-- prefetch-local-constant-address: COARSE: a constant address; ptxas -O0 takes it, and with the optimizer fails with an internal error (C7907)
example : verdict (ins "prefetch" ["local", "L1"] [.brackets [.atom (.imm (.int 8))]])
    = .undefined := by decide +kernel
-- prefetch-global-constant-address
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.imm (.int 8))]])
    = .invalid := by decide +kernel
-- prefetch-bits-register
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "%bd")]])
    = .accepted := by decide +kernel
-- prefetch-b128-register
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "%q")]])
    = .invalid := by decide +kernel
-- prefetch-float-register
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "%fd")]])
    = .invalid := by decide +kernel
-- prefetch-no-brackets
example : verdict (ins "prefetch" ["global", "L1"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- prefetch-two-operands
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- prefetch-guard
example : verdict (ins "prefetch" ["global", "L1"] [.brackets [.atom (.ident "g")]] (gd "%p"))
    = .accepted := by decide +kernel

/-! #### .valid_addr -/

-- prefetch-valid-addr-generic: PART: PTX 9.4, which this ptxas does not know; outside this version
example : verdict (ins "prefetch" ["L1::32B", "valid_addr"] [.brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- prefetch-valid-addr-local
example : verdict (ins "prefetch" ["local", "L1::32B", "valid_addr"] [.brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- prefetch-32B-alone
example : verdict (ins "prefetch" ["global", "L1::32B"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-valid-addr-first
example : verdict (ins "prefetch" ["global", "valid_addr", "L1::32B"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- prefetch-L2-64B
example : verdict (ins "prefetch" ["global", "L2::64B"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel

/-! ### Versions and targets

"Introduced in PTX ISA version 2.0", "require `sm_20` or higher"; the eviction priority
7.4 and `sm_80`; `.tensormap` 8.0 and `sm_90`; `.valid_addr` and `.L1::32B` 9.4 and `sm_90`.
Before PTX 7.0 and for the forms of 9.4 from the text of the spec only. -/

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

open PTX.Instructions.Prefetch in
example : [[(⟨1, 4⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩), (⟨2, 0⟩, ⟨20, .base⟩),
        (⟨7, 0⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map (there feature),
      [(⟨7, 3⟩, ⟨80, .base⟩), (⟨7, 4⟩, ⟨75, .base⟩), (⟨7, 4⟩, ⟨80, .base⟩),
        (⟨9, 2⟩, ⟨120, .base⟩)].map (there evictFeature),
      [(⟨7, 8⟩, ⟨90, .base⟩), (⟨8, 0⟩, ⟨89, .base⟩), (⟨8, 0⟩, ⟨90, .base⟩),
        (⟨9, 2⟩, ⟨120, .base⟩)].map (there tensormapFeature),
      [(⟨9, 3⟩, ⟨90, .base⟩), (⟨9, 4⟩, ⟨89, .base⟩), (⟨9, 4⟩, ⟨90, .base⟩),
        (⟨9, 5⟩, ⟨120, .base⟩)].map (there validAddrFeature)]
    = [[false, false, true, true, true], [false, false, true, true],
       [false, false, true, true], [false, false, true, true]] := by decide +kernel

/-- A kernel with one instruction, its address in `%d`, is valid for the version and the
target. -/
def validOn (i : Stmt) (version : Version) (arch : Arch) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u64 "%d", ins "mov" ["u64"] [r "%d", n 0], i, ret]]
        version with target := { arch } }).toOption.isSome

def addr : Operand := .brackets [.atom (.ident "%d")]

example : [validOn (ins "prefetch" ["global", "L1"] [addr]) ⟨7, 0⟩ ⟨75, .base⟩,
      validOn (ins "prefetchu" ["L1"] [addr]) ⟨7, 0⟩ ⟨75, .base⟩,
      validOn (ins "prefetch" ["global", "L2::evict_last"] [addr]) ⟨7, 4⟩ ⟨80, .base⟩,
      validOn (ins "prefetch" ["global", "L2::evict_last"] [addr]) ⟨7, 3⟩ ⟨80, .base⟩,
      validOn (ins "prefetch" ["global", "L2::evict_normal"] [addr]) ⟨7, 4⟩ ⟨75, .base⟩,
      validOn (ins "prefetch" ["L1"] [addr]) ⟨7, 0⟩ ⟨75, .base⟩,
      validOn (ins "prefetch" ["const", "tensormap"] [addr]) ⟨9, 2⟩ ⟨120, .base⟩]
    = [true, true, true, false, false, true, false] := by decide +kernel

/-! ### Kernels

The module has a `.global` array `g` of 64 bytes whose first byte is 42. With the
prefetches between them, the other instructions leave the registers and the memory as they
leave them without:

```
mov.u32 %a, 7
mov.u64 %d, 0                         // an address of no memory
prefetch.global.L1 [g]
prefetch.L2 [%d]
add.u32 %b, %a, 1                     // 8
prefetch.local.L1 [%d+8]
prefetch.global.L2::evict_last [g+8]
prefetch.global.L2::evict_normal [%d]
prefetchu.L1 [%d]
setp.eq.u32 %q, %a, 0                 // false
@%q prefetch.global.L1 [%d]           // not executed
@!%q prefetch.L1 [g]                  // executed
ld.global.u32 %e, [g]                 // 42
add.u32 %c, %b, %a                    // 15
```
-/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u32 "%a", reg u32 "%b", reg u32 "%c", reg u32 "%e", reg u64 "%d", reg pred "%q"]

/-- An address: a variable or a register, with an offset. -/
def at_ (name : String) (off : Nat := 0) : Operand :=
  .brackets [.atom (if off == 0 then .ident name else .sum name (.int off))]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 7], ins "mov" ["u64"] [r "%d", n 0],
   ins "prefetch" ["global", "L1"] [at_ "g"],
   ins "prefetch" ["L2"] [at_ "%d"],
   ins "add" ["u32"] [r "%b", r "%a", n 1],
   ins "prefetch" ["local", "L1"] [at_ "%d" 8],
   ins "prefetch" ["global", "L2::evict_last"] [at_ "g" 8],
   ins "prefetch" ["global", "L2::evict_normal"] [at_ "%d"],
   ins "prefetchu" ["L1"] [at_ "%d"],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 0],
   ins "prefetch" ["global", "L1"] [at_ "%d"] (gd "%q"),
   ins "prefetch" ["L1"] [at_ "g"] (gd "%q" true),
   ins "ld" ["global", "u32"] [r "%e", at_ "g"],
   ins "add" ["u32"] [r "%c", r "%b", r "%a"]]

/-- The same body without its prefetches. -/
def plain : List Stmt := body.filter fun
  | .instr i => i.opcode != "prefetch" && i.opcode != "prefetchu"
  | _ => true

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 64⟩], funcVars := [[]], funcs := [0x80000000] }

/-- The body run by one thread from the start, with the registers `rs` declared: the
state after it, or where it stopped; nothing if the module is not valid. -/
def run (rs body : List Stmt) : Option (Except Stop Exec) :=
  (PTX.Instructions.checkModule (modOf
    [.var (var .global b8 "g" [some 64] (init := [.open, val (.int 42), .close])),
     kernel (rs ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {}, shared := [[]],
        frames := [[[]]] }).map fun M =>
      Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩) ⟨M, []⟩

/-- The registers `%a`, `%b`, `%c`, `%e`, `%d` and `%q` after the body; nothing if it
stopped. -/
def results (body : List Stmt) : Option (List (Option Nat)) :=
  (run regs body).bind fun e => e.toOption.map fun s =>
    let th := s.machine.thread? ⟨0, 0⟩
    ((List.range 4).map fun k => th.bind fun th => (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat) ++
    [th.bind fun th => (th.readReg ⟨4, ⟨u64, 1⟩⟩).map BitVec.toNat,
     th.bind fun th => (th.readReg ⟨5, ⟨pred, 1⟩⟩).map BitVec.toNat]

-- Eight of the fourteen lines are prefetches, and the plain body has the six others.
example : (body.length, plain.length) = (14, 6) := by decide +kernel

-- With them and without them the registers are the same, and as computed; the load after
-- them reads what `g` holds.
example : results body = some [some 7, some 8, some 15, some 42, some 0, some 0] := by
  decide +kernel
example : results body = results plain := by decide +kernel

/-- Where a body stops: nothing if it does not, or the module is not valid. -/
def stop (rs body : List Stmt) : Option Stop :=
  (run rs body).bind fun
    | .error e => some e
    | .ok _ => none

-- An address in a register that was never written: the read of it is undefined, as
-- anywhere.
example : stop [reg u64 "%u"] [ins "prefetch" ["global", "L1"] [at_ "%u"]]
    = some (.failed (.undefined (.unwritten ⟨0, ⟨u64, 1⟩⟩))) := by decide +kernel
example : stop [reg u64 "%u"] [ins "prefetchu" ["L1"] [at_ "%u" 8]]
    = some (.failed (.undefined (.unwritten ⟨0, ⟨u64, 1⟩⟩))) := by decide +kernel
-- Under a guard that does not hold, it is not read.
example : stop [reg u64 "%u", reg pred "%q"]
      [ins "setp" ["eq", "u32"] [r "%q", n 1, n 0],
       ins "prefetch" ["global", "L1"] [at_ "%u"] (gd "%q")]
    = none := by decide +kernel
-- A form with `.tensormap` is refused for every version, also where its feature is there.
example : verdict (ins "prefetch" ["param", "tensormap"] [.brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- Addresses of no memory, and of shared memory through a generic address (196608 is in
-- the window of shared memory): nothing stops.
example : [stop [reg u64 "%d"] [ins "mov" ["u64"] [r "%d", n 0xffffffffffffffff],
      ins "prefetch" ["global", "L2"] [at_ "%d"], ins "prefetch" ["L1"] [at_ "%d" 8]],
    stop [reg u64 "%d"] [ins "mov" ["u64"] [r "%d", n 196608],
      ins "prefetch" ["L1"] [at_ "%d"], ins "prefetchu" ["L1"] [at_ "%d"]]]
    = [none, none] := by decide +kernel

end PTX.Tests.Instructions.Prefetch
