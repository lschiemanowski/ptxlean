module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `applypriority`

What the decoder of `PTXLean/Instructions/Applypriority.lean` says, with an example for
each probe of `scripts/probes/instructions.sh` under the same name; and kernels: that the
registers and the memory are as without the instruction, that the trace has no operation of
it, and what has no meaning.
-/

namespace PTX.Tests.Instructions.Applypriority

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The modifiers with `.global`, and without. -/
def gl : List String := ["global", "L2::evict_normal"]
def gen : List String := ["L2::evict_normal"]

def addr (a : Atom) : Operand := .brackets [.atom a]

/-! ### Forms -/

-- applypriority
example : verdict (ins "applypriority" gl [addr (.ident "g"), n 128]) = .accepted := by
  decide +kernel
-- applypriority-generic
example : verdict (ins "applypriority" gen [addr (.ident "%d"), n 128]) = .accepted := by
  decide +kernel
-- applypriority-generic-var
example : verdict (ins "applypriority" gen [addr (.ident "g"), n 128]) = .accepted := by
  decide +kernel
-- applypriority-register
example : verdict (ins "applypriority" gl [addr (.ident "%d"), n 128]) = .accepted := by
  decide +kernel
-- applypriority-offset
example : verdict (ins "applypriority" gl [addr (.sum "%d" (.int 128)), n 128]) = .accepted := by
  decide +kernel
-- applypriority-var-offset
example : verdict (ins "applypriority" gl [addr (.sum "g" (.int 128)), n 128]) = .accepted := by
  decide +kernel
-- applypriority-generic-offset
example : verdict (ins "applypriority" gen [addr (.sum "%d" (.int 128)), n 128]) = .accepted := by
  decide +kernel
-- applypriority-size-hex (0x80 is 128; the spelling does not reach the decoder)
example : verdict (ins "applypriority" gl [addr (.ident "g"), n 0x80]) = .accepted := by
  decide +kernel
-- applypriority-64
example : verdict (ins "applypriority" gl [addr (.ident "g"), n 64]) = .invalid := by
  decide +kernel
-- applypriority-256
example : verdict (ins "applypriority" gl [addr (.ident "g"), n 256]) = .invalid := by
  decide +kernel
-- applypriority-zero
example : verdict (ins "applypriority" gl [addr (.ident "g"), n 0]) = .invalid := by
  decide +kernel
-- applypriority-negative
example : verdict (ins "applypriority" gl [addr (.ident "%d"), neg 128]) = .invalid := by
  decide +kernel
-- applypriority-size-register
example : verdict (ins "applypriority" gl [addr (.ident "g"), r "%r"]) = .invalid := by
  decide +kernel
-- applypriority-no-size
example : verdict (ins "applypriority" gl [addr (.ident "g")]) = .invalid := by
  decide +kernel
-- applypriority-three
example : verdict (ins "applypriority" gl [addr (.ident "g"), n 128, n 1]) = .invalid := by
  decide +kernel
-- applypriority-no-priority
example : verdict (ins "applypriority" ["global"] [addr (.ident "g"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-bare
example : verdict (ins "applypriority" [] [addr (.ident "g"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-level-only
example : verdict (ins "applypriority" ["global", "L2"] [addr (.ident "g"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-evict-first
example : verdict (ins "applypriority" ["global", "L2::evict_first"] [addr (.ident "g"), n 128])
    = .invalid := by decide +kernel
-- applypriority-evict-last
example : verdict (ins "applypriority" ["global", "L2::evict_last"] [addr (.ident "g"), n 128])
    = .invalid := by decide +kernel
-- applypriority-evict-unchanged
example : verdict (ins "applypriority" ["global", "L2::evict_unchanged"] [addr (.ident "g"), n 128])
    = .invalid := by decide +kernel
-- applypriority-L1
example : verdict (ins "applypriority" ["global", "L1::evict_normal"] [addr (.ident "g"), n 128])
    = .invalid := by decide +kernel
-- applypriority-two-priorities
example : verdict (ins "applypriority" ["global", "L2::evict_normal", "L2::evict_normal"]
    [addr (.ident "g"), n 128]) = .invalid := by decide +kernel
-- applypriority-level-first: STRICTER: the syntax of the spec has the state space before
-- the level
example : verdict (ins "applypriority" ["L2::evict_normal", "global"] [addr (.ident "g"), n 128])
    = .invalid := by decide +kernel
-- applypriority-two-spaces
example : verdict (ins "applypriority" ["global", "global", "L2::evict_normal"]
    [addr (.ident "g"), n 128]) = .invalid := by decide +kernel
-- applypriority-shared
example : verdict (ins "applypriority" ["shared", "L2::evict_normal"] [addr (.ident "s"), n 128])
    = .invalid := by decide +kernel
-- applypriority-local
example : verdict (ins "applypriority" ["local", "L2::evict_normal"] [addr (.ident "l"), n 128])
    = .invalid := by decide +kernel
-- applypriority-const
example : verdict (ins "applypriority" ["const", "L2::evict_normal"] [addr (.ident "c"), n 128])
    = .invalid := by decide +kernel
-- applypriority-param
example : verdict (ins "applypriority" ["param", "L2::evict_normal"] [addr (.ident "pa"), n 128])
    = .invalid := by decide +kernel
-- applypriority-shared-var
example : verdict (ins "applypriority" gl [addr (.ident "s"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-local-var
example : verdict (ins "applypriority" gl [addr (.ident "l"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-param-var
example : verdict (ins "applypriority" gl [addr (.ident "pbuf"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-generic-shared: `ptxas` fails with an internal error
example : verdict (ins "applypriority" gen [addr (.ident "s"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-generic-local: PTX, and undefined when it runs (below)
example : verdict (ins "applypriority" gen [addr (.ident "l"), n 128]) = .accepted := by
  decide +kernel
-- applypriority-generic-const
example : verdict (ins "applypriority" gen [addr (.ident "c"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-generic-param
example : verdict (ins "applypriority" gen [addr (.ident "pa"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-register-u32
example : verdict (ins "applypriority" gl [addr (.ident "%r"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-register-f64
example : verdict (ins "applypriority" gl [addr (.ident "%fd"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-immediate
example : verdict (ins "applypriority" gl [addr (.imm (.int 0x1000)), n 128]) = .invalid := by
  decide +kernel
-- applypriority-no-brackets
example : verdict (ins "applypriority" gl [.atom (.ident "g"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-kernel
example : verdict (ins "applypriority" gl [addr (.ident "k"), n 128]) = .invalid := by
  decide +kernel
-- applypriority-guard
example : verdict (ins "applypriority" gl [addr (.ident "g"), n 128] (gd "%p")) = .accepted := by
  decide +kernel
-- applypriority-guard-negated
example : verdict (ins "applypriority" gen [addr (.ident "%d"), n 128] (gd "%p" true))
    = .accepted := by decide +kernel
-- applypriority-type
example : verdict (ins "applypriority" ["global", "L2::evict_normal", "u32"]
    [addr (.ident "g"), n 128]) = .invalid := by decide +kernel

/-! ### Kernels

The module has a `.global` array `g` of 256 bytes, aligned to 128, that holds the words
0x101, 0x202, ... of 64 bits, and an array `h` of 64 bytes behind it. The registers are `%x`, `%y`, `%z` and `%d` (`.u64`), `%v`
(`.u32`) and `%p` (`.pred`). -/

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

/-- An address: a variable or a register, with an offset. -/
def at_ (name : String) (off : Nat := 0) : Operand :=
  .brackets [.atom (if off == 0 then .ident name else .sum name (.int off))]

def ap (name : String := "g") (off : Nat := 0) (g : Option Guard := none)
    (mods : List String := gl) : Stmt :=
  ins "applypriority" mods [at_ name off, n 128] g
def ld (dst : String) (off : Nat := 0) : Stmt := ins "ld" ["global", "u64"] [r dst, at_ "g" off]
def movd (v : Nat) : Stmt := ins "mov" ["u64"] [r "%d", n v]

/-- The end of a run: the registers `%x`, `%y` and `%z`, and the words of `g` at 0, 8, 128
and 136. -/
structure Out where
  regs  : List (Option Nat)
  words : List (Option Nat)
deriving DecidableEq, Repr

/-- The run of a kernel by one thread as far as its `ret`, with an oracle that has no answer:
why it stopped, or how it ended. -/
def run (body : List Stmt) : Option (Stop ⊕ Out) :=
  (world body).map fun (m, M) =>
    let steps := (body.filter fun st => match st with | .instr _ => true | _ => false).length
    match Run.exec PTX.Instructions.semantics m (List.replicate steps ⟨0, 0⟩) ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    =>
      .inr ⟨(List.range 3).map (fun i => (s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨i, ⟨u64, 1⟩⟩).map BitVec.toNat),
        [0, 8, 128, 136].map (fun a => (s.machine.global.load (0x100000 + a) 8).toOption.map
          BitVec.toNat)⟩

/-- The words of `g` that `run` gives, as `g` holds them. -/
def gWords : List (Option Nat) := [some 0x101, some 0x202, some 0x1111, some 0x1212]

/-! #### Nothing changes

The registers and the memory are as without the instruction, and the oracle is not asked. -/

-- With `.global`: through the variable, with an offset, through a register, with an offset.
example : [run [ld "%x", ap, ld "%y"], run [ap "g" 128, ld "%x", ld "%y" 128],
    run [movd 0x100080, ap "%d", ld "%x"], run [movd 0x100000, ap "%d" 128, ld "%x" 128]]
    = [some (.inr ⟨[some 0x101, some 0x101, none], gWords⟩),
       some (.inr ⟨[some 0x101, some 0x1111, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[some 0x1111, none, none], gWords⟩)] := by decide +kernel
-- Without a state space: through the variable and through a register.
example : [run [ap "g" 0 none gen, ld "%x"], run [movd 0x100080, ap "%d" 0 none gen, ld "%x" 128]]
    = [some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[some 0x1111, none, none], gWords⟩)] := by decide +kernel
-- A run without it ends as the run with it.
example : run [ld "%x", ld "%y"] = run [ld "%x", ap, ld "%y", ap "g" 128] := by decide +kernel
-- 128 bytes that are not all memory of the program: `h` has 64, and nothing lies behind
-- it; an aligned address of global memory where the program has none. The section gives no
-- rule for them, and `applypriority` reads and writes nothing (`discard` there is undefined).
example : [run [ap "h"], run [movd 0x400000, ap "%d", ld "%x"],
    run [movd 0x400000, ap "%d" 0 none gen]]
    = [some (.inr ⟨[none, none, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[none, none, none], gWords⟩)] := by decide +kernel
-- Under a guard that holds and one that does not: alike.
example : [run [ins "mov" ["u32"] [r "%v", n 0], ins "setp" ["eq", "u32"] [r "%p", r "%v", n 0],
      ap "g" 0 (gd "%p"), ld "%x"],
    run [ins "mov" ["u32"] [r "%v", n 0], ins "setp" ["eq", "u32"] [r "%p", r "%v", n 0],
      ap "g" 0 (gd "%p" true), ld "%x"]]
    = [some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩)] := by decide +kernel

/-! #### What has no meaning -/

-- An address that is not a multiple of 128, with `.global` and without; a generic address
-- that is not in global memory (196608 is in the window of shared memory, 131072 in that of
-- local memory, where the address of a `.local` variable such as `[l]` is).
example : [run [ap "g" 8], run [movd 0x100008, ap "%d" 0 none gen],
    run [movd 196608, ap "%d" 0 none gen], run [movd 131072, ap "%d" 0 none gen]]
    = [some (.inl (.failed (.undefined (.violated
         "applypriority: an address that is not a multiple of 128")))),
       some (.inl (.failed (.undefined (.violated
         "applypriority: an address that is not a multiple of 128")))),
       some (.inl (.failed (.undefined (.violated
         "applypriority of an address that is not in global memory")))),
       some (.inl (.failed (.undefined (.violated
         "applypriority of an address that is not in global memory"))))] := by decide +kernel
-- With `.global` the same 196608 is an address of global memory, aligned: defined.
example : run [movd 196608, ap "%d"] = some (.inr ⟨[none, none, none], gWords⟩) := by
  decide +kernel

/-! #### In the trace

`applypriority` is no memory operation: of two threads, one applies the priority to the
128 bytes and the other loads a word of them, and the trace has the load only. -/

example : ((world [ins "mov" ["u32"] [r "%v", sel "%tid" 0],
        ins "setp" ["eq", "u32"] [r "%p", r "%v", n 0], ap "g" 0 (gd "%p"),
        ins "ld" ["global", "u64"] [r "%x", at_ "g" 8] (gd "%p" true)] 2).map fun (m, M) =>
      let ids : List ThreadId := (List.replicate 4 ⟨0, 0⟩) ++ (List.replicate 4 ⟨0, 1⟩)
      let tr := Trace.ofRun PTX.Instructions.semantics m ids ⟨M, []⟩
      (Trace.synchronized tr, tr.filterMap fun e =>
        match e with
        | .op o => some (o.id.thread, o.write, o.addr, o.size)
        | _     => none))
    = some (true, [(1, false, 0x100008, 8)]) := by decide +kernel

end PTX.Tests.Instructions.Applypriority
