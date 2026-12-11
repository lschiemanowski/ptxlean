module

public import PTXLean.Core
public import PTXLean.Instructions
public import Harness.Print

/-!
# `lake exe sweepmodel`: what the model says of candidate instructions

The model's half of `scripts/sweep.py`, which compares the decoder of the instruction set
with `ptxas` on the forms the spec gives for an instruction and on forms near them. This
program knows nothing of the spec or of `ptxas`: it reads candidate instructions, puts
each alone into a fixed kernel, and prints what `Instructions.checkModule` says of that
module and the instruction as PTX text. The text is printed from the same syntax tree the
verdict is about (`Harness.Print`), so the two halves cannot disagree on what was asked.

```
lake exe sweepmodel [VERSION ARCH] < candidates     e.g. `lake exe sweepmodel 9.2 120`
lake exe sweepmodel --header [VERSION ARCH]         the kernel around a candidate, as PTX
```

**A candidate** is a line of three fields separated by tabs: the opcode, the modifiers
separated by commas, and the operands separated by spaces. An operand is one of

| | |
|---|---|
| `r:T` | the register of type `T` (`%r_T`) |
| `v:T:N` | `{%r_T, ...}`, `N` times |
| `i`, `f` | the constants `1` and `0f3F800000` |
| `m:T` | `[%r_T]`; `mo:T` is `[%r_T+4]` |
| `m:T:U` | `[%r_T, %r_U]`: an address of two items |
| `g:X` | `[X]` for the variable `X` (`g`, `s`, `pa`); `go:X` is `[X+4]` |
| `n:X` | the name `X` alone: a variable, the label `L`, the function `fn`, the kernel `k` |
| `a:X` | `X+4`: a name with an offset, not in brackets |
| `p:T` | `%r_T|%r_pred`: a pair of a register and a predicate register |
| `_` | the bit bucket |
| `!` | `!%r_pred` |

**The kernel.** A `.global` and a `.shared` array of 64 bytes (`g`, `s`), a device function
`fn`, and a kernel `k` with a parameter `pa`, one register of every type a register can
have, the candidate, and the label `L` before the `ret`.

**The answer** is a line of three fields separated by tabs: the verdict, a detail, the
text. The verdicts:

| | |
|---|---|
| `ok` | the module passes the check |
| `unavailable` | the instruction decodes, and a feature it names is not there under the version and target |
| `unsupported` | valid PTX that the instruction set does not define; the detail is its reason |
| `invalid` | the decoder says it is not PTX; the detail is its reason |
| `unknown` | no instruction has this opcode |
| `link` | the module does not link (a name used as what it is not) |
| `other` | another rejection; the detail says which |
-/

public section

namespace PTX.Harness.SweepModel

open PTX

/-- The types a register of the kernel has, by name. -/
def regTypes : List String :=
  ["pred", "b8", "b16", "b32", "b64", "b128", "u8", "u16", "u32", "u64",
   "s8", "s16", "s32", "s64", "f16", "f32", "f64"]

def regName (t : String) : String := "%r_" ++ t

def decl (space : StateSpace) (t : DataType) (name : String) (dims : List (Option Nat) := [])
    (align : Option Nat := none) : VarDecl :=
  { space, type := .data ⟨t, 1⟩, name, dims, align }

/-- The declarations of the kernel's registers. -/
def regs : List Stmt :=
  regTypes.filterMap fun t => (DataType.ofName? t).map fun d => .decl (decl .reg d (regName t))

/-- One operand of a candidate. -/
def operand? (tok : String) : Option Operand :=
  match tok.splitOn ":" with
  | ["r", t] => some (.atom (.ident (regName t)))
  | ["v", t, n] => n.toNat?.map fun k => .braces (List.replicate k (.ident (regName t)))
  | ["i"] => some (.atom (.imm (.int 1)))
  | ["i", n] => n.toNat?.map fun k => .atom (.imm (.int k))
  | ["f"] => some (.atom (.imm (.f32Bits 0x3F800000#32)))
  | ["m", t] => some (.brackets [.atom (.ident (regName t))])
  | ["m", t, u] => some (.brackets [.atom (.ident (regName t)), .atom (.ident (regName u))])
  | ["mo", t] => some (.brackets [.atom (.sum (regName t) (.int 4))])
  | ["g", x] => some (.brackets [.atom (.ident x)])
  | ["go", x] => some (.brackets [.atom (.sum x (.int 4))])
  | ["n", x] => some (.atom (.ident x))
  | ["a", x] => some (.atom (.sum x (.int 4)))
  | ["p", t] => some (.alt (.ident (regName t)) (.ident (regName "pred")))
  | ["_"] => some (.atom .bucket)
  | ["!"] => some (.atom (.not (regName "pred")))
  | _ => none

/-- A candidate line as an instruction. -/
def instr? (line : String) : Option Instr :=
  match line.splitOn "\t" with
  | [opcode, mods, ops] =>
    let mods := if mods.isEmpty then [] else mods.splitOn ","
    let toks := (ops.splitOn " ").filter (· != "")
    (toks.mapM operand?).map fun operands => { opcode, mods, operands }
  | _ => none

/-- The module around a candidate (or around nothing). -/
def moduleOf (version : Version) (arch : Arch) (i : Option Instr) : Module :=
  { version, target := { arch }, addressSize := some .a64,
    items :=
      [.var (decl .global DataType.b8 "g" [some 64] (some 16)),
       .var (decl .shared DataType.b8 "s" [some 64] (some 16)),
       .func { kind := .func, name := "fn", body := some [.instr { opcode := "ret" }] },
       .func { kind := .entry, linkage := .visible, name := "k",
               params := [decl .param DataType.u64 "pa"],
               body := some (regs ++ (i.map Stmt.instr).toList ++
                 [.label "L", .instr { opcode := "ret" }]) }] }

/-- The verdict and its detail. -/
def verdict (version : Version) (arch : Arch) (i : Instr) : String × String :=
  match Instructions.checkModule (moduleOf version arch (some i)) with
  | .ok _ => ("ok", "")
  | .error (.core (.link (.decode _ _ (.invalid r)))) => ("invalid", r)
  | .error (.core (.link (.decode _ _ (.unsupported r)))) => ("unsupported", r)
  | .error (.core (.link (.decode _ _ (.unknownOpcode o)))) => ("unknown", o)
  | .error (.core (.unavailable _ _ f)) => ("unavailable", reprStr f)
  | .error (.core (.unavailableType _ _ f)) => ("unavailable", reprStr f)
  | .error (.core (.link e)) => ("link", reprStr e)
  | .error e => ("other", reprStr e)

def clean (s : String) : String :=
  (s.replace "\t" " ").replace "\n" " "

def config (args : List String) : Version × Arch :=
  match args with
  | [v, a] =>
    match v.splitOn ".", a.toNat? with
    | [x, y], some n => (⟨x.toNat!, y.toNat!⟩, ⟨n, .base⟩)
    | _, _ => (⟨9, 2⟩, ⟨120, .base⟩)
  | _ => (⟨9, 2⟩, ⟨120, .base⟩)

end PTX.Harness.SweepModel

open PTX PTX.Harness.SweepModel in
def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  if args.head? == some "--header" then
    let (version, arch) := config args.tail
    out.putStr (Print.module (moduleOf version arch none))
    return 0
  let (version, arch) := config args
  -- The kernel without a candidate has to pass, or every verdict is about the kernel.
  match Instructions.checkModule (moduleOf version arch none) with
  | .error e =>
    IO.eprintln s!"the kernel of the sweep does not pass the check: {reprStr e}"
    return 2
  | .ok _ => pure ()
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := (line.splitOn "\n").headD ""
    if line.isEmpty then continue
    match instr? line with
    | none => out.putStrLn s!"other\tnot a candidate\t{clean line}"
    | some i =>
      let (v, d) := verdict version arch i
      out.putStrLn s!"{v}\t{clean d}\t{Print.instr i}"
  return 0
