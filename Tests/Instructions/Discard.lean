module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `discard`

What the decoder of `PTXLean/Instructions/Discard.lean` says, with an example for each
probe of `scripts/probes/instructions.sh` under the same name; and kernels: what a load
gives after a `discard`, under an oracle, and what has no meaning. The parts of
`scripts/probes/discard.py` that do not depend on what the device returns for bytes
without a value are here under the same names.
-/

namespace PTX.Tests.Instructions.Discard

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- discard
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))])
    = .accepted := by decide +kernel
-- discard-generic
example : verdict (ins "discard" ["L2"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 128))])
    = .accepted := by decide +kernel
-- discard-generic-var
example : verdict (ins "discard" ["L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))])
    = .accepted := by decide +kernel
-- discard-register
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 128))])
    = .accepted := by decide +kernel
-- discard-offset
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.sum "%d" (.int 128))], .atom (.imm (.int 128))])
    = .accepted := by decide +kernel
-- discard-var-offset
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.sum "g" (.int 128))], .atom (.imm (.int 128))])
    = .accepted := by decide +kernel
-- discard-64
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 64))])
    = .invalid := by decide +kernel
-- discard-256
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 256))])
    = .invalid := by decide +kernel
-- discard-zero
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- discard-size-register
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- discard-no-size
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- discard-no-level
example : verdict (ins "discard" ["global"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-L1
example : verdict (ins "discard" ["global", "L1"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-level-first: STRICTER: the syntax of the spec has the state space before the level
example : verdict (ins "discard" ["L2", "global"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-shared
example : verdict (ins "discard" ["shared", "L2"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-shared-var
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-generic-shared
example : verdict (ins "discard" ["L2"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-generic-local: `ptxas` takes a `.local` variable without a state space; it is
-- undefined when it runs (below)
example : verdict (ins "discard" ["L2"] [.brackets [.atom (.ident "l")], .atom (.imm (.int 128))])
    = .accepted := by decide +kernel
-- discard-generic-local-offset
example : verdict (ins "discard" ["L2"] [.brackets [.atom (.sum "l" (.int 128))], .atom (.imm (.int 128))])
    = .accepted := by decide +kernel
-- discard-global-local
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "l")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-generic-const
example : verdict (ins "discard" ["L2"] [.brackets [.atom (.ident "c")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-generic-param
example : verdict (ins "discard" ["L2"] [.brackets [.atom (.ident "pa")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-imm
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.imm (.int 256))], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-generic-imm
example : verdict (ins "discard" ["L2"] [.brackets [.atom (.imm (.int 256))], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-local
example : verdict (ins "discard" ["local", "L2"] [.brackets [.atom (.ident "l")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-const
example : verdict (ins "discard" ["const", "L2"] [.brackets [.atom (.ident "c")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-register-u32
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "%r")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-no-brackets
example : verdict (ins "discard" ["global", "L2"] [.atom (.ident "g"), .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-guard
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))] (gd "%p"))
    = .accepted := by decide +kernel
-- discard-type
example : verdict (ins "discard" ["global", "L2", "u32"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- discard-three
example : verdict (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128)), .atom (.imm (.int 1))])
    = .invalid := by decide +kernel

/-! ### Kernels

The module has a `.global` array `g` of 256 bytes, aligned to 128, that holds the words
0x101, 0x202, ... of 64 bits, and an array `h` of 64 bytes behind it. The registers are
`%x`, `%y`, `%z` and `%d` (`.u64`), `%v` (`.u32`) and `%p` (`.pred`). -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u64 "%x", reg u64 "%y", reg u64 "%z", reg u64 "%d", reg u32 "%v", reg pred "%p"]

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 256⟩, some ⟨0x100100, 64⟩], funcVars := [[]],
    funcs := [0x80000000] }

def world (body : List Stmt) (threads : Nat := 1) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var { var .global b8 "g" [some 256] with
        align := some 128
        init := [.open] ++ (List.range 256).map (fun i =>
          val (.int (if i % 8 < 2 then i / 8 + 1 else 0))) ++ [.close] },
     .var (var .global b8 "h" [some 64]),
     kernel (regs ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {}, shared := [[]],
        frames := [List.replicate threads []] }).map (m, ·)

/-- An address: a variable, with an offset. -/
def at_ (name : String) (off : Nat := 0) : Operand :=
  .brackets [.atom (if off == 0 then .ident name else .sum name (.int off))]

def discard (name : String := "g") (off : Nat := 0) (g : Option Guard := none) : Stmt :=
  ins "discard" ["global", "L2"] [at_ name off, n 128] g
def ld (dst : String) (off : Nat := 0) (t : String := "u64") : Stmt :=
  ins "ld" ["global", t] [r dst, at_ "g" off]
def st (v : Nat) (off : Nat := 0) (t : String := "u64") : List Stmt :=
  [ins "mov" [t] [r (if t == "u64" then "%d" else "%v"), n v],
   ins "st" ["global", t] [at_ "g" off, r (if t == "u64" then "%d" else "%v")]]

/-- The run of a kernel by one thread as far as its `ret`, under an oracle: why it stopped; or the
registers `%x`, `%y` and `%z`, and how many answers of the oracle are left. -/
def run (body : List Stmt) (oracle : List Nat) :
    Option (Stop ⊕ (List (Option Nat) × Nat)) :=
  (world body).map fun (m, M) =>
    let steps := (body.filter fun st => match st with | .instr _ => true | _ => false).length
    match Run.exec PTX.Instructions.semantics m (List.replicate steps ⟨0, 0⟩) ⟨M, oracle⟩ with
    | .error e => .inl e
    | .ok s    =>
      .inr ((List.range 3).map (fun i => (s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨i, ⟨u64, 1⟩⟩).map BitVec.toNat), s.oracle.length)

/-! #### Bytes without a value

A load of bytes that `discard` took the value of asks the oracle, each time: "reads of
memory locations with unstable indeterminate values may return different bit patterns
each time until the memory is overwritten". -/

-- The first load is of the word `g` holds. After the `discard` two loads of the same
-- word get two answers of the oracle; the third answer is left.
example : run [ld "%x", discard, ld "%y", ld "%z"] [0xaaaa, 0xbbbb, 5]
    = some (.inr ([some 0x101, some 0xaaaa, some 0xbbbb], 1)) := by decide +kernel
-- With one answer there is no run for the second load.
example : run [ld "%x", discard, ld "%y", ld "%z"] [0xaaaa] = some (.inl .noAnswer) := by
  decide +kernel
-- `store after discard`: a store gives the bytes it writes a value again, and a load
-- of them asks nothing. The next word is still without one.
example : run ([discard] ++ st 7 ++ [ld "%x", ld "%y" 8]) [0xcc]
    = some (.inr ([some 7, some 0xcc, none], 0)) := by decide +kernel
-- A store of four bytes and a load of eight: the four that were written are read from
-- memory, the other four are what the oracle says.
example : run ([discard] ++ st 7 0 "u32" ++ [ld "%x"]) [0x1122334455667788]
    = some (.inr ([some 0x1122334400000007, none, none], 0)) := by decide +kernel
-- `beside a discard`: the bytes before and behind the 128 keep their value, and a load
-- of them asks nothing.
example : [run [discard, ld "%x" 128] [], run [discard "g" 128, ld "%x" 120, ld "%y"] []]
    = [some (.inr ([some 0x1111, none, none], 0)),
       some (.inr ([some 0x1010, some 0x101, none], 0))] := by decide +kernel
-- A load inside the 128 bytes asks.
example : run [discard, ld "%x" 120] [9] = some (.inr ([some 9, none, none], 0)) := by
  decide +kernel
-- Twice is as once.
example : run [discard, discard, ld "%x"] [3] = some (.inr ([some 3, none, none], 0)) := by
  decide +kernel
-- Through a register, with a generic address or with `.global`.
example : [run [ins "mov" ["u64"] [r "%d", n 0x100080],
      ins "discard" ["L2"] [.brackets [.atom (.ident "%d")], n 128], ld "%x" 128, ld "%y"] [4],
    run [ins "mov" ["u64"] [r "%d", n 0x100080],
      ins "discard" ["global", "L2"] [.brackets [.atom (.ident "%d")], n 128], ld "%x" 128, ld "%y"] [4]]
    = [some (.inr ([some 4, some 0x101, none], 0)), some (.inr ([some 4, some 0x101, none], 0))] := by
  decide +kernel

/-! #### The cases of `scripts/probes/discard.py`

Under the same names, on `g` instead of the buffer, with the `discard` at 128 and loads
inside `g`. -/

def gdiscard : Stmt := ins "discard" ["L2"] [at_ "g" 128, n 128]
def setFalse : List Stmt :=
  [ins "mov" ["u64"] [r "%d", n 0], ins "setp" ["ne", "u64"] [r "%p", r "%d", n 0]]
def setTrue : List Stmt :=
  [ins "mov" ["u64"] [r "%d", n 0], ins "setp" ["eq", "u64"] [r "%p", r "%d", n 0]]

-- generic, store after discard
example : run ([gdiscard] ++ st 7 128 ++ [ld "%x" 128, ld "%y" 120]) []
    = some (.inr ([some 7, some 0x1010, none], 0)) := by decide +kernel
-- generic, beside a discard
example : run [gdiscard, ld "%x" 120, ld "%y" 0] []
    = some (.inr ([some 0x1010, some 0x101, none], 0)) := by decide +kernel
-- another register: `%z` is `g` plus 64
example : run ([ins "mov" ["u64"] [r "%z", n 0x100040],
      ins "discard" ["L2"] [.brackets [.atom (.sum "%z" (.int 64))], n 128]] ++ st 7 128 ++
      [ld "%x" 128, ld "%y" 120]) []
    = some (.inr ([some 7, some 0x1010, some 0x100040], 0)) := by decide +kernel
-- guard false
example : run (setFalse ++ [discard "g" 128 (gd "%p"), ld "%x" 128, ld "%y" 248]) []
    = some (.inr ([some 0x1111, some 0x2020, none], 0)) := by decide +kernel
-- negated guard true
example : run (setTrue ++ [discard "g" 128 (gd "%p" true), ld "%x" 128, ld "%y" 248]) []
    = some (.inr ([some 0x1111, some 0x2020, none], 0)) := by decide +kernel
-- guard true
example : run (setTrue ++ [discard "g" 128 (gd "%p")] ++ st 7 128 ++ [ld "%x" 128, ld "%y" 120]) []
    = some (.inr ([some 7, some 0x1010, none], 0)) := by decide +kernel
-- Under a guard that holds, a load of the range asks.
example : run (setTrue ++ [discard "g" 128 (gd "%p"), ld "%x" 128]) [0xee]
    = some (.inr ([some 0xee, none, none], 0)) := by decide +kernel

/-! #### What has no meaning -/

-- An address that is not a multiple of 128; 128 bytes that are not in one region (`h`
-- has 64); and a generic address that is not in global memory (196608 is in the window
-- of shared memory).
example : [run [discard "g" 8] [], run [discard "h"] [],
    run [ins "mov" ["u64"] [r "%d", n 196608],
      ins "discard" ["L2"] [.brackets [.atom (.ident "%d")], n 128]] []]
    = [some (.inl (.failed (.undefined (.violated
         "discard: an address that is not a multiple of 128")))),
       some (.inl (.failed (.undefined (.fault .global (.unmapped 0x100100 128))))),
       some (.inl (.failed (.undefined (.violated
         "discard of an address that is not in global memory"))))] := by decide +kernel

/-! #### In the trace

A `discard` is a store of the thread to the 128 bytes: a load of another thread that is
not ordered with it is a conflict. -/

-- Thread 0 discards and thread 1 loads a word of the range, in either order.
example : ((world [ins "mov" ["u32"] [r "%v", sel "%tid" 0],
        ins "setp" ["eq", "u32"] [r "%p", r "%v", n 0], discard "g" 0 (gd "%p"),
        ins "ld" ["global", "u64"] [r "%x", at_ "g" 8] (gd "%p" true)] 2).map fun (m, M) =>
      let ids : List ThreadId := (List.replicate 4 ⟨0, 0⟩) ++ (List.replicate 4 ⟨0, 1⟩)
      let tr := Trace.ofRun PTX.Instructions.semantics m ids ⟨M, [5]⟩
      (Trace.synchronized tr, tr.filterMap fun e =>
        match e with
        | .op o => some (o.id.thread, o.write, o.addr, o.size)
        | _     => none))
    = some (false, [(0, true, 0x100000, 128), (1, false, 0x100008, 8)]) := by decide +kernel

end PTX.Tests.Instructions.Discard
