module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `cp.async.bulk.prefetch`

What the decoder of `PTXLean/Instructions/BulkPrefetch.lean` says, with an example for each
probe of `scripts/probes/instructions.sh` under the same name; when the forms are available;
and kernels: that the registers and the memory are as without the instruction, that the
trace has no operation of it, and what has no meaning.
-/

namespace PTX.Tests.Instructions.BulkPrefetch

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The modifiers: the plain form, with `.L2::cache_hint`, with `.L2::evict_last`. -/
def pl : List String := ["async", "bulk", "prefetch", "L2", "global"]
def hint : List String := pl ++ ["L2::cache_hint"]
def last : List String := pl ++ ["L2::evict_last"]

def addr (a : Atom) : Operand := .brackets [.atom a]
def cp (mods : List String) (ops : List Operand) (g : Option Guard := none) : Stmt :=
  ins "cp" mods ops g

/-! ### Forms -/

-- bulk-prefetch
example : verdict (cp pl [addr (.ident "g"), n 16]) = .accepted := by decide +kernel
-- bulk-prefetch-register
example : verdict (cp pl [addr (.ident "%d"), n 16]) = .accepted := by decide +kernel
-- bulk-prefetch-offset
example : verdict (cp pl [addr (.sum "%d" (.int 16)), n 16]) = .accepted := by decide +kernel
-- bulk-prefetch-var-offset
example : verdict (cp pl [addr (.sum "g" (.int 16)), n 16]) = .accepted := by decide +kernel
-- bulk-prefetch-unaligned: PTX, and undefined when it runs (below)
example : verdict (cp pl [addr (.sum "g" (.int 8)), n 16]) = .accepted := by decide +kernel
-- bulk-prefetch-register-u32: extended with zeros
example : verdict (cp pl [addr (.ident "%r"), n 16]) = .accepted := by decide +kernel
-- bulk-prefetch-register-b64
example : verdict (cp pl [addr (.ident "%bd"), n 16]) = .accepted := by decide +kernel
-- bulk-prefetch-register-u16: DEVICE: D31
example : verdict (cp pl [addr (.ident "%h"), n 16]) = .undefined := by decide +kernel
-- bulk-prefetch-size-register
example : verdict (cp pl [addr (.ident "%d"), r "%r"]) = .accepted := by decide +kernel
-- bulk-prefetch-size-s32
example : verdict (cp pl [addr (.ident "%d"), r "%s"]) = .accepted := by decide +kernel
-- bulk-prefetch-size-b32
example : verdict (cp pl [addr (.ident "%d"), r "%br"]) = .accepted := by decide +kernel
-- bulk-prefetch-size-component
example : verdict (cp pl [addr (.ident "%d"), sel "%v" 1]) = .accepted := by decide +kernel
-- bulk-prefetch-zero
example : verdict (cp pl [addr (.ident "g"), n 0]) = .accepted := by decide +kernel
-- bulk-prefetch-largest
example : verdict (cp pl [addr (.ident "g"), n 1048560]) = .accepted := by decide +kernel
-- bulk-prefetch-size-hex (0x10 is 16; the spelling does not reach the decoder)
example : verdict (cp pl [addr (.ident "g"), n 0x10]) = .accepted := by decide +kernel
-- bulk-prefetch-guard
example : verdict (cp pl [addr (.ident "g"), n 16] (gd "%p")) = .accepted := by decide +kernel
-- bulk-prefetch-guard-negated
example : verdict (cp pl [addr (.ident "%d"), r "%r"] (gd "%p" true)) = .accepted := by
  decide +kernel
-- bulk-prefetch-evict-last: NEWER: in the spec from PTX 9.4 on `sm_107f`
example : verdict (cp last [addr (.ident "g"), n 16]) = .accepted := by decide +kernel
-- bulk-prefetch-cache-hint, -b64, -constant, -negative: DEVICE: D41
example : [verdict (cp hint [addr (.ident "g"), n 16, r "%d"]),
    verdict (cp hint [addr (.ident "%d"), r "%r", r "%bd"]),
    verdict (cp hint [addr (.ident "g"), n 16, n 5]),
    verdict (cp hint [addr (.ident "g"), n 16, neg 1])]
    = [.undefined, .undefined, .undefined, .undefined] := by decide +kernel
-- bulk-prefetch-17
example : verdict (cp pl [addr (.ident "g"), n 17]) = .invalid := by decide +kernel
-- bulk-prefetch-8
example : verdict (cp pl [addr (.ident "g"), n 8]) = .invalid := by decide +kernel
-- bulk-prefetch-negative
example : verdict (cp pl [addr (.ident "g"), neg 16]) = .invalid := by decide +kernel
-- bulk-prefetch-too-large
example : verdict (cp pl [addr (.ident "g"), n 1048576]) = .invalid := by decide +kernel
-- bulk-prefetch-size-u64
example : verdict (cp pl [addr (.ident "g"), r "%d"]) = .invalid := by decide +kernel
-- bulk-prefetch-size-u16
example : verdict (cp pl [addr (.ident "g"), r "%h"]) = .invalid := by decide +kernel
-- bulk-prefetch-size-u8
example : verdict (cp pl [addr (.ident "g"), r "%b"]) = .invalid := by decide +kernel
-- bulk-prefetch-size-f32
example : verdict (cp pl [addr (.ident "g"), r "%f"]) = .invalid := by decide +kernel
-- bulk-prefetch-size-pred
example : verdict (cp pl [addr (.ident "g"), r "%p"]) = .invalid := by decide +kernel
-- bulk-prefetch-size-var
example : verdict (cp pl [addr (.ident "g"), r "g"]) = .invalid := by decide +kernel
-- bulk-prefetch-no-size
example : verdict (cp pl [addr (.ident "g")]) = .invalid := by decide +kernel
-- bulk-prefetch-hint-no-policy: the syntax line has the qualifier as optional, `ptxas`
-- refuses it without a policy
example : verdict (cp hint [addr (.ident "g"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-policy-no-hint
example : verdict (cp pl [addr (.ident "g"), n 16, r "%d"]) = .invalid := by decide +kernel
-- bulk-prefetch-evict-last-policy
example : verdict (cp last [addr (.ident "g"), n 16, r "%d"]) = .invalid := by decide +kernel
-- bulk-prefetch-policy-u32
example : verdict (cp hint [addr (.ident "g"), n 16, r "%r"]) = .invalid := by decide +kernel
-- bulk-prefetch-policy-f64
example : verdict (cp hint [addr (.ident "g"), n 16, r "%fd"]) = .invalid := by decide +kernel
-- bulk-prefetch-policy-pred
example : verdict (cp hint [addr (.ident "g"), n 16, r "%p"]) = .invalid := by decide +kernel
-- bulk-prefetch-policy-var
example : verdict (cp hint [addr (.ident "g"), n 16, r "g"]) = .invalid := by decide +kernel
-- bulk-prefetch-policy-address
example : verdict (cp hint [addr (.ident "g"), n 16, addr (.ident "%d")]) = .invalid := by
  decide +kernel
-- bulk-prefetch-four
example : verdict (cp hint [addr (.ident "g"), n 16, r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- bulk-prefetch-evict-first
example : verdict (cp (pl ++ ["L2::evict_first"]) [addr (.ident "g"), n 16]) = .invalid := by
  decide +kernel
-- bulk-prefetch-evict-normal
example : verdict (cp (pl ++ ["L2::evict_normal"]) [addr (.ident "g"), n 16]) = .invalid := by
  decide +kernel
-- bulk-prefetch-evict-last-hint
example : verdict (cp (last ++ ["L2::cache_hint"]) [addr (.ident "g"), n 16, r "%d"])
    = .invalid := by decide +kernel
-- bulk-prefetch-two-hints
example : verdict (cp (hint ++ ["L2::cache_hint"]) [addr (.ident "g"), n 16, r "%d"])
    = .invalid := by decide +kernel
-- bulk-prefetch-256B
example : verdict (cp (pl ++ ["L2::256B"]) [addr (.ident "g"), n 16]) = .invalid := by
  decide +kernel
-- bulk-prefetch-L1
example : verdict (cp ["async", "bulk", "prefetch", "L1", "global"] [addr (.ident "g"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-no-level
example : verdict (cp ["async", "bulk", "prefetch", "global"] [addr (.ident "g"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-no-space
example : verdict (cp ["async", "bulk", "prefetch", "L2"] [addr (.ident "g"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-bare
example : verdict (cp ["async", "bulk", "prefetch"] [addr (.ident "g"), n 16]) = .invalid := by
  decide +kernel
-- bulk-prefetch-two-levels
example : verdict (cp ["async", "bulk", "prefetch", "L2", "L2", "global"] [addr (.ident "g"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-two-spaces
example : verdict (cp (pl ++ ["global"]) [addr (.ident "g"), n 16]) = .invalid := by
  decide +kernel
-- bulk-prefetch-space-first: STRICTER: the syntax of the spec has the level before the
-- state space
example : verdict (cp ["async", "bulk", "prefetch", "global", "L2"] [addr (.ident "g"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-hint-before-space: STRICTER: the syntax of the spec has the state space
-- before the cache hint
example : verdict (cp ["async", "bulk", "prefetch", "L2", "L2::cache_hint", "global"]
    [addr (.ident "g"), n 16, r "%d"]) = .invalid := by decide +kernel
-- bulk-prefetch-shared
example : verdict (cp ["async", "bulk", "prefetch", "L2", "shared"] [addr (.ident "s"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-shared-cta
example : verdict (cp ["async", "bulk", "prefetch", "L2", "shared::cta"] [addr (.ident "s"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-shared-var
example : verdict (cp pl [addr (.ident "s"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-local-var
example : verdict (cp pl [addr (.ident "l"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-const-var
example : verdict (cp pl [addr (.ident "c"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-param-var
example : verdict (cp pl [addr (.ident "pa"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-kernel
example : verdict (cp pl [addr (.ident "k"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-register-f64
example : verdict (cp pl [addr (.ident "%fd"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-immediate
example : verdict (cp pl [addr (.imm (.int 0x1000)), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-no-brackets
example : verdict (cp pl [.atom (.ident "g"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-type
example : verdict (cp (pl ++ ["b32"]) [addr (.ident "g"), n 16]) = .invalid := by decide +kernel
-- bulk-prefetch-tensor-late
example : verdict (cp (pl ++ ["tensor"]) [addr (.ident "g"), n 16]) = .invalid := by
  decide +kernel

-- bulk-prefetch-size-variable-offset: STRICTER: the size is a 32-bit operand; a name with
-- an offset is an address
example : verdict (cp pl [addr (.ident "g"), .atom (.sum "g" (.int 4))]) = .invalid := by
  decide +kernel
-- bulk-prefetch-misordered
example : verdict (cp ["async", "prefetch", "bulk", "L2", "global"] [addr (.ident "g"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-wide
example : verdict (cp ["async", "wide", "bulk", "prefetch", "L2", "global"] [addr (.ident "g"), n 16])
    = .invalid := by decide +kernel
-- bulk-prefetch-no-prefetch: PART: the decoder of `cp.async.bulk` (`CpAsync.lean`) decides
-- it, and says not defined
example : verdict (cp ["async", "bulk", "L2", "global"] [addr (.ident "g"), n 16]) = .undefined := by
  decide +kernel

/-! The tensor prefetch (9.7.10.28.5.5) is not this instruction: it stays with
`CpAsync.lean`, which does not define it. -/

example : verdict (cp ["async", "bulk", "prefetch", "tensor", "1d", "L2", "global"]
    [.brackets [.atom (.ident "g"), .atom (.ident "%r")]]) = .undefined := by decide +kernel

/-! ### When the forms are available

"Introduced in PTX ISA version 8.0", "Requires `sm_90` or higher"; `.L2::evict_last` from
PTX 9.4, "supported on ... `sm_107f` or higher in the same family", with the feature table
of the instruction set (`Instructions/Features.lean`). -/

def on (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    { modOf [kernel [reg u64 "%d", cp mods [addr (.ident "%d"), n 16], ret]]
        version with target := { arch } }).toOption.isSome

-- From PTX 8.0 on `sm_90`; with `ptxas` by hand: taken with PTX 8.0 on `sm_90` and
-- `sm_90a`, refused with PTX 7.8 and on `sm_89`.
example : (on ⟨8, 0⟩ ⟨90, .base⟩ pl, on ⟨8, 0⟩ ⟨90, .a⟩ pl, on ⟨9, 2⟩ ⟨120, .base⟩ pl,
    on ⟨7, 8⟩ ⟨90, .base⟩ pl, on ⟨8, 0⟩ ⟨89, .base⟩ pl)
    = (true, true, true, false, false) := by decide +kernel
-- `.L2::evict_last`: from PTX 9.4 on `sm_107f` and `sm_107a`; not before 9.4, not on
-- `sm_107`, `sm_100f`, `sm_120` or `sm_120f`.
example : (on ⟨9, 4⟩ ⟨107, .f⟩ last, on ⟨9, 5⟩ ⟨107, .a⟩ last,
    on ⟨9, 3⟩ ⟨107, .f⟩ last, on ⟨9, 4⟩ ⟨107, .base⟩ last, on ⟨9, 4⟩ ⟨100, .f⟩ last,
    on ⟨9, 4⟩ ⟨120, .base⟩ last, on ⟨9, 4⟩ ⟨120, .f⟩ last)
    = (true, true, false, false, false, false, false) := by decide +kernel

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

/-- An address: a variable or a register, with an offset. -/
def at_ (name : String) (off : Nat := 0) : Operand :=
  .brackets [.atom (if off == 0 then .ident name else .sum name (.int off))]

def pf (name : String := "g") (off : Nat := 0) (size : Operand := n 64)
    (g : Option Guard := none) (mods : List String := pl) : Stmt :=
  cp mods [at_ name off, size] g
def ld (dst : String) (off : Nat := 0) : Stmt := ins "ld" ["global", "u64"] [r dst, at_ "g" off]
def movd (v : Nat) : Stmt := ins "mov" ["u64"] [r "%d", n v]
def movv (v : Nat) : Stmt := ins "mov" ["u32"] [r "%v", n v]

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

-- Through the variable, with an offset, through a register, with an offset.
example : [run [ld "%x", pf, ld "%y"], run [pf "g" 16, ld "%x", ld "%y" 128],
    run [movd 0x100080, pf "%d", ld "%x"], run [movd 0x100000, pf "%d" 128, ld "%x" 128]]
    = [some (.inr ⟨[some 0x101, some 0x101, none], gWords⟩),
       some (.inr ⟨[some 0x101, some 0x1111, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[some 0x1111, none, none], gWords⟩)] := by decide +kernel
-- The sizes 0 and 1048560, a register that holds 48, and `.L2::evict_last`.
example : [run [pf "g" 0 (n 0), ld "%x"], run [pf "g" 0 (n 1048560), ld "%x"],
    run [movv 48, pf "g" 16 (r "%v"), ld "%x"], run [pf "g" 0 (n 16) none last, ld "%x"]]
    = [some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩)] := by decide +kernel
-- A run without it ends as the run with it.
example : run [ld "%x", ld "%y"] = run [ld "%x", pf, ld "%y", pf "g" 128 (n 128)] := by
  decide +kernel
-- An address register of 32 bits, extended with zeros: `0x100010` is aligned.
example : run [movv 0x100010, pf "%v", ld "%x"] = some (.inr ⟨[some 0x101, none, none], gWords⟩) := by
  decide +kernel
-- Bytes that are not all memory of the program: 64 bytes from `h`, which has 64, and
-- nothing lies behind it, and an aligned address of global memory where the program has
-- none. The section gives no rule for them, and the instruction reads and writes nothing.
example : [run [pf "h" 0 (n 1048560)], run [movd 0x400000, pf "%d", ld "%x"]]
    = [some (.inr ⟨[none, none, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩)] := by decide +kernel
-- Under a guard that holds and one that does not: alike.
example : [run [movv 0, ins "setp" ["eq", "u32"] [r "%p", r "%v", n 0],
      pf "g" 0 (n 64) (gd "%p"), ld "%x"],
    run [movv 0, ins "setp" ["eq", "u32"] [r "%p", r "%v", n 0],
      pf "g" 0 (n 64) (gd "%p" true), ld "%x"]]
    = [some (.inr ⟨[some 0x101, none, none], gWords⟩),
       some (.inr ⟨[some 0x101, none, none], gWords⟩)] := by decide +kernel

/-! #### What has no meaning -/

-- An address that is not a multiple of 16, through the variable, a register of 64 bits
-- and one of 32; a size in a register that is not a multiple of 16.
example : [run [pf "g" 8], run [movd 0x100004, pf "%d"], run [movv 0x100018, pf "%v"],
    run [movv 24, pf "g" 0 (r "%v")]]
    = [some (.inl (.failed (.undefined (.violated
         "cp.async.bulk.prefetch: an address that is not a multiple of 16")))),
       some (.inl (.failed (.undefined (.violated
         "cp.async.bulk.prefetch: an address that is not a multiple of 16")))),
       some (.inl (.failed (.undefined (.violated
         "cp.async.bulk.prefetch: an address that is not a multiple of 16")))),
       some (.inl (.failed (.undefined (.violated
         "cp.async.bulk.prefetch: a size that is not a multiple of 16"))))] := by decide +kernel

/-! #### In the trace

`cp.async.bulk.prefetch` is no memory operation of the model: of two threads, one
prefetches the bytes and the other stores to a word of them, and the trace has the store
only. -/

example : ((world [ins "mov" ["u32"] [r "%v", sel "%tid" 0],
        ins "setp" ["eq", "u32"] [r "%p", r "%v", n 0], movd 7, pf "g" 0 (n 64) (gd "%p"),
        ins "st" ["global", "u64"] [at_ "g" 8, r "%d"] (gd "%p" true)] 2).map fun (m, M) =>
      let ids : List ThreadId := (List.replicate 5 ⟨0, 0⟩) ++ (List.replicate 5 ⟨0, 1⟩)
      let tr := Trace.ofRun PTX.Instructions.semantics m ids ⟨M, []⟩
      (Trace.synchronized tr, tr.filterMap fun e =>
        match e with
        | .op o => some (o.id.thread, o.write, o.addr, o.size)
        | _     => none))
    = some (true, [(1, true, 0x100008, 8)]) := by decide +kernel

end PTX.Tests.Instructions.BulkPrefetch
