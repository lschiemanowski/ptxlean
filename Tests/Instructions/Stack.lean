module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `stacksave`, `stackrestore` and `alloca`

What the decoder of `PTXLean/Instructions/Stack.lean` says, with an example for each probe
of `scripts/probes/instructions.sh` under the same name; kernels with what an RTX 5090 did
(`scripts/probes/stack.py`, under the same names); and what has no meaning.
-/

namespace PTX.Tests.Instructions.Stack

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- stacksave
example : verdict (ins "stacksave" ["u64"] [.atom (.ident "%d")])
    = .accepted := by decide +kernel
-- stacksave-u32: PART: the type `.u32`
example : verdict (ins "stacksave" ["u32"] [.atom (.ident "%r")])
    = .undefined := by decide +kernel
-- stacksave-u64-into-u32
example : verdict (ins "stacksave" ["u64"] [.atom (.ident "%r")])
    = .invalid := by decide +kernel
-- stacksave-u32-into-u64
example : verdict (ins "stacksave" ["u32"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- stacksave-s64
example : verdict (ins "stacksave" ["s64"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- stacksave-b64-register
example : verdict (ins "stacksave" ["u64"] [.atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- stacksave-no-type
example : verdict (ins "stacksave" [] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- stacksave-bucket
example : verdict (ins "stacksave" ["u64"] [.atom (.bucket)])
    = .invalid := by decide +kernel
-- stacksave-two
example : verdict (ins "stacksave" ["u64"] [.atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- stacksave-component: PART: a component of a vector register as destination
example : verdict (ins "stacksave" ["u64"] [.atom (.ident "%vd" (some 0))])
    = .undefined := by decide +kernel
-- stacksave-guard
example : verdict (ins "stacksave" ["u64"] [.atom (.ident "%d")] (gd "%p"))
    = .accepted := by decide +kernel
-- stackrestore
example : verdict (ins "stackrestore" ["u64"] [.atom (.ident "%d")])
    = .accepted := by decide +kernel
-- stackrestore-u32: PART: the type `.u32`
example : verdict (ins "stackrestore" ["u32"] [.atom (.ident "%r")])
    = .undefined := by decide +kernel
-- stackrestore-u64-from-u32
example : verdict (ins "stackrestore" ["u64"] [.atom (.ident "%r")])
    = .invalid := by decide +kernel
-- stackrestore-constant
example : verdict (ins "stackrestore" ["u64"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- stackrestore-b64-register
example : verdict (ins "stackrestore" ["u64"] [.atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- stackrestore-no-type
example : verdict (ins "stackrestore" [] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- stackrestore-guard
example : verdict (ins "stackrestore" ["u64"] [.atom (.ident "%d")] (gd "%p"))
    = .accepted := by decide +kernel
-- alloca
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- alloca-constant
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- alloca-align
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16)), .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- alloca-align-1
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16)), .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- alloca-align-3
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16)), .atom (.imm (.int 3))])
    = .invalid := by decide +kernel
-- alloca-align-0
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16)), .atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- alloca-align-max
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16)), .atom (.imm (.int 8388608))])
    = .accepted := by decide +kernel
-- alloca-align-over
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16)), .atom (.imm (.int 16777216))])
    = .invalid := by decide +kernel
-- alloca-align-register
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16)), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- alloca-zero
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- alloca-u32: PART: the type `.u32`
example : verdict (ins "alloca" ["u32"] [.atom (.ident "%r"), .atom (.imm (.int 16))])
    = .undefined := by decide +kernel
-- alloca-u64-into-u32
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%r"), .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- alloca-size-u32
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- alloca-b64-register
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%bd"), .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- alloca-s64
example : verdict (ins "alloca" ["s64"] [.atom (.ident "%d"), .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- alloca-no-type
example : verdict (ins "alloca" [] [.atom (.ident "%d"), .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- alloca-bucket
example : verdict (ins "alloca" ["u64"] [.atom (.bucket), .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- alloca-no-size
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- alloca-four
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16)), .atom (.imm (.int 8)), .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- alloca-guard
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16))] (gd "%p"))
    = .accepted := by decide +kernel
-- alloca-negative
example : verdict (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.un .neg (.int 16)))])
    = .accepted := by decide +kernel

/-! ### Kernels

As in `scripts/probes/stack.py`, under the same names. The registers of the kernel are
`%s0`, `%s1`, `%p1`, `%p2`, `%x` and `%y` (`.u64`). One thread. The module has a function
before the kernel:

```
.func (.reg .u64 %res) callee (.reg .u64 %a)
  alloca.u64 %p, 16
  st.local.u64 [%p], %a
  ld.local.u64 %res, [%p]
  ret
```

The oracle says where the top of the stack of a call is when the call first uses it, a
multiple of 8 in the local window (which has 65536 bytes here); and for each `alloca`
where the bytes begin and what they hold. The examples give it what the device does: the
stack grows down from its top, in steps of 8 bytes. -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u64 "%s0", reg u64 "%s1", reg u64 "%p1", reg u64 "%p2", reg u64 "%x", reg u64 "%y"]

def callee : Item :=
  func "callee" [preg u64 "%a"]
    (some [reg u64 "%p", ins "alloca" ["u64"] [r "%p", n 16],
       ins "st" ["local", "u64"] [.brackets [.atom (.ident "%p")], r "%a"],
       ins "ld" ["local", "u64"] [r "%res", .brackets [.atom (.ident "%p")]], ret])
    (ret := [preg u64 "%res"])

def launch : Launch :=
  { entry := 1, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[], []],
                funcs := [0x80000000, 0x80000100] } }

def world (body : List Stmt) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf [callee, kernel (regs ++ body ++ [ret])])).toOption.bind
    fun m => (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)

def save (dst : String) : Stmt := ins "stacksave" ["u64"] [r dst]
def restore (src : String) : Stmt := ins "stackrestore" ["u64"] [r src]
def alloca (dst : String) (size : Nat) (align : Option Nat := none) : Stmt :=
  ins "alloca" ["u64"] ([r dst, n size] ++ (align.map n).toList)
def stl (ptr src : String) (off : Nat := 0) : Stmt :=
  ins "st" ["local", "u64"] [.brackets [.atom (if off == 0 then .ident ptr else .sum ptr (.int off))], r src]
def ldl (dst ptr : String) (off : Nat := 0) : Stmt :=
  ins "ld" ["local", "u64"] [r dst, .brackets [.atom (if off == 0 then .ident ptr else .sum ptr (.int off))]]

/-- The run of a kernel by its thread as far as its `ret`, with `steps` steps, under an
oracle: why it stopped; or the six registers, and how many answers are left. -/
def run (body : List Stmt) (oracle : List Nat) (extra : Nat := 0) :
    Option (Stop ⊕ (List (Option Nat) × Nat)) :=
  (world body).map fun (m, M) =>
    let steps := (body.filter fun st => match st with | .instr _ => true | _ => false).length + extra
    match Run.exec PTX.Instructions.semantics m (List.replicate steps ⟨0, 0⟩) ⟨M, oracle⟩ with
    | .error e => .inl e
    | .ok s    =>
      .inr ((List.range 6).map (fun i => (s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨i, ⟨u64, 1⟩⟩).map BitVec.toNat), s.oracle.length)

/-- `call (%y), callee, (%x)` -/
def callIt : Stmt := ins "call" [] [.parens [.ident "%y"], r "callee", .parens [.ident "%x"]]

-- The stack of a call has a top once the call uses it: the oracle is asked once.
example : run [save "%s0", save "%s1"] [0xfdc0]
    = some (.inr ([some 0xfdc0, some 0xfdc0, none, none, none, none], 0)) := by decide +kernel
-- `save and alloca`: the pointer of an allocation is the stack pointer afterwards; the
-- second allocation, of 24 bytes aligned to 32, is 64 bytes below the top.
example : run [save "%s0", alloca "%p1" 16, save "%s1", alloca "%p2" 24 (some 32)]
      [0xfdc0, 0xfdb0, 0, 0xfd80, 0]
    = some (.inr ([some 0xfdc0, some 0xfdb0, some 0xfdb0, some 0xfd80, none, none], 0)) := by
  decide +kernel
example : run [save "%s0", alloca "%p1" 16, save "%s1", alloca "%p2" 24 (some 32), save "%s1"]
      [0xfdc0, 0xfdb0, 0, 0xfd80, 0]
    = some (.inr ([some 0xfdc0, some 0xfd80, some 0xfdb0, some 0xfd80, none, none], 0)) := by
  decide +kernel
-- `store and load`: the bytes hold what the oracle said until they are written; the
-- pointer is an address for `st.local` and `ld.local`.
example : run [alloca "%p1" 16, ldl "%x" "%p1", ins "mov" ["u64"] [r "%y", n 77],
      stl "%p1" "%y", stl "%p1" "%p1" 8, ldl "%s0" "%p1", ldl "%s1" "%p1" 8] [0xfdc0, 0xfdb0, 0xabcd]
    = some (.inr ([some 77, some 0xfdb0, some 0xfdb0, none, some 0xabcd, some 77], 0)) := by
  decide +kernel
-- `restore`: the second allocation can be where the first was.
example : run [save "%s0", alloca "%p1" 16, restore "%s0", alloca "%p2" 16, save "%s1"]
      [0xfdc0, 0xfdb0, 0, 0xfdb0, 0]
    = some (.inr ([some 0xfdc0, some 0xfdb0, some 0xfdb0, some 0xfdb0, none, none], 0)) := by
  decide +kernel
-- Restoring to a pointer between two allocations frees the later one only.
example : run [save "%s0", alloca "%p1" 16, save "%s1", alloca "%p2" 16, restore "%s1",
      ldl "%x" "%p1", save "%y"] [0xfdc0, 0xfdb0, 5, 0xfda0, 0]
    = some (.inr ([some 0xfdc0, some 0xfdb0, some 0xfdb0, some 0xfda0, some 5, some 0xfdb0], 0)) := by
  decide +kernel
-- `call`: the callee allocates on a stack of its own call, which its return frees; the
-- stack pointer of the caller is as before, and it can allocate where it could.
example : run [save "%s0", ins "mov" ["u64"] [r "%x", n 5], callIt, save "%s1", alloca "%p1" 16]
      [0xfdc0, 0xfd00, 0xfcf0, 0, 0xfdb0, 0] 4
    = some (.inr ([some 0xfdc0, some 0xfdc0, some 0xfdb0, none, some 5, some 5], 0)) := by
  decide +kernel
-- After the return the bytes of the callee are no memory: the caller can allocate there.
example : run [save "%s0", ins "mov" ["u64"] [r "%x", n 5], callIt, alloca "%p1" 16]
      [0xfdc0, 0xfd00, 0xfcf0, 0, 0xfcf0, 0] 4
    = some (.inr ([some 0xfdc0, none, some 0xfcf0, none, some 5, some 5], 0)) := by
  decide +kernel

/-! #### Where an allocation can be

The oracle says where; an answer that does not fit is none, and there is no run. -/

-- Not at a multiple of the alignment, which is at least 8; not above the stack pointer;
-- not where bytes are allocated; and the top of a stack is a multiple of 8. The last:
-- an oracle that does not say what the bytes hold.
example : [run [alloca "%p1" 24 (some 32)] [0xfdc0, 0xfd90, 0],
    run [alloca "%p1" 16] [0xfdc0, 0xfdb4, 0], run [alloca "%p1" 16] [0xfdc0, 0xfdb8, 0],
    run [alloca "%p1" 16, alloca "%p2" 16] [0xfdc0, 0xfdb0, 0, 0xfda8, 0],
    run [alloca "%p1" 16] [0xfdc4, 0xfdb0, 0], run [alloca "%p1" 16] [0xfdc0, 0xfdb0]]
    = List.replicate 6 (some (.inl .noAnswer)) := by decide +kernel

/-! #### What has no meaning -/

-- A load from bytes that `stackrestore` gave back; `generic address` of the probe: the
-- pointer as a generic address, which is one of global memory here; `stackrestore` of a
-- value that is no stack pointer of the call: before the call has used its stack, a
-- number, and an address inside an allocation.
example : [run [save "%s0", alloca "%p1" 16, restore "%s0", ldl "%x" "%p1"] [0xfdc0, 0xfdb0, 0],
    run [alloca "%p1" 16, ins "st" ["u64"] [.brackets [.atom (.ident "%p1")], r "%p1"]]
      [0xfdc0, 0xfdb0, 0],
    run [ins "mov" ["u64"] [r "%x", n 0xfdc0], restore "%x"] [],
    run [save "%s0", ins "mov" ["u64"] [r "%x", n 0xfdb8], restore "%x"] [0xfdc0],
    run [save "%s0", alloca "%p1" 16, ins "add" ["u64"] [r "%x", r "%p1", n 8], restore "%x"]
      [0xfdc0, 0xfdb0, 0]]
    = [some (.inl (.failed (.undefined (.fault .local (.unmapped 0xfdb0 8))))),
       some (.inl (.failed (.undefined (.fault .global (.unmapped 0xfdb0 8))))),
       some (.inl (.failed (.undefined (.violated
         "stackrestore of a value that is not a stack pointer of the call")))),
       some (.inl (.failed (.undefined (.violated
         "stackrestore of a value that is not a stack pointer of the call")))),
       some (.inl (.failed (.undefined (.violated
         "stackrestore of a value that is not a stack pointer of the call"))))] := by
  decide +kernel
-- `alloca` of no bytes is not defined.
example : run [alloca "%p1" 0] [0xfdc0]
    = some (.inl (.failed (.unsupported "alloca of no bytes"))) := by decide +kernel

end PTX.Tests.Instructions.Stack
