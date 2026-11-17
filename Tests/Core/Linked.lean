module

import PTXLean.Core
import Tests.Core.Syntax

/-!
# Checked examples for `PTXLean.Core.Linked` and `PTXLean.Core.Check`

The module written out in `Tests/Core/Syntax.lean` is linked and checked here, with a toy
instruction set standing in for the real one: it accepts a fixed list of opcodes, decodes an
instruction to itself, and says that `mul.wide` needs a feature. This exercises everything
the core does around an instruction set without defining any instruction.
-/

namespace PTX.Tests.Linked

open PTX.Tests.Syntax

/-- A toy instruction set: known opcodes decode to the resolved instruction itself. -/
def toy : Decoder LInstr where
  decode _ i :=
    if ["ld", "st", "mov", "add", "mul", "setp", "bra", "call", "ret"].contains i.opcode then .ok i
    else .error (.unknownOpcode i.opcode)
  features i := if i.opcode == "mul" && i.mods.contains "wide" then [⟨"mul.wide"⟩] else []

/-- A feature table in which `mul.wide` exists from PTX 7.0 on every target. -/
def table : FeatureTable := fun f =>
  if f.name == "mul.wide" then some [{ since := ⟨7, 0⟩, rule := .all }] else none

/-- The linked sample module, or nothing if linking fails. -/
def linked : Option (LModule LInstr) := (link toy sample).toOption

/-- A function of the linked sample module. -/
def fn (name : String) : Option (LFunction LInstr) := linked.bind (·.func? name)

/-- The resolved operands of instruction `pc` of a function. -/
def ops (name : String) (pc : Nat) : Option (List LOperand) :=
  (fn name).bind fun f => ((f.body.getD [])[pc]?).map (·.instr.operands)

/-- The guard of instruction `pc` of a function. -/
def guardOf (name : String) (pc : Nat) : Option (Option (RegRef × Bool)) :=
  (fn name).bind fun f => ((f.body.getD [])[pc]?).map (·.guard)

open DataType

/-! ## The sample module links -/

example : linked.isSome = true := by decide +kernel
example : (linked.map fun m => m.funcs.map (·.name)) = some ["fact", "scale"] := by decide +kernel
example : (linked.map fun m => m.entries.map (·.name)) = some ["scale"] := by decide +kernel
example : (linked.map fun m => m.vars.map (·.name)) = some ["bias"] := by decide +kernel

/-! ## Registers and variables are numbered

`fact` declares `%p<3>` and `%r<4>`: seven registers, the predicates first. Its return value
and its parameter are in `.param` space, so they are variables, not registers. -/

example : (fn "fact").map (·.regs)
    = some [⟨pred, 1⟩, ⟨pred, 1⟩, ⟨pred, 1⟩, ⟨b32, 1⟩, ⟨b32, 1⟩, ⟨b32, 1⟩, ⟨b32, 1⟩] := by
  decide +kernel
example : (fn "fact").map (·.vars.map (·.name)) = some ["func_retval0", "n"] := by decide +kernel
example : (fn "fact").map (·.ret) = some [.var ⟨.function, 0, .param⟩] := by decide +kernel
example : (fn "fact").map (·.params) = some [.var ⟨.function, 1, .param⟩] := by decide +kernel

-- `ld.param.b32 %r2, [n]`: `%r2` is register 5, and `n` is variable 1.
example : ops "fact" 0
    = some [.atom (.reg ⟨5, ⟨b32, 1⟩⟩), .brackets [.atom (.var ⟨.function, 1, .param⟩)]] := by
  decide +kernel

-- `scale` has the two kernel parameters and, from the call block, `param0` and `retval0`.
example : (fn "scale").map (·.vars.map (·.name)) = some ["out", "n", "param0", "retval0"] := by
  decide +kernel
example : (fn "scale").map (·.regs.length) = some 7 := by decide +kernel

/-! ## Labels become positions

`fact` has eleven instructions; `$L_loop` is before the fifth and `$L_done` before the tenth. -/

example : (fn "fact").map (fun f => (f.body.getD []).length) = some 11 := by decide +kernel
-- `@%p1 bra $L_done`
example : ops "fact" 3 = some [.atom (.label 9)] := by decide +kernel
example : guardOf "fact" 3 = some (some (⟨1, ⟨pred, 1⟩⟩, false)) := by decide +kernel
-- `@%p2 bra $L_loop`
example : ops "fact" 8 = some [.atom (.label 4)] := by decide +kernel
example : guardOf "fact" 8 = some (some (⟨2, ⟨pred, 1⟩⟩, false)) := by decide +kernel
-- An instruction without a guard.
example : guardOf "fact" 0 = some none := by decide +kernel

/-! ## Other names -/

-- `call.uni (retval0), fact, (param0)`: `fact` is function 0.
example : ops "scale" 3
    = some [.parens [.var ⟨.function, 3, .param⟩], .atom (.func 0),
            .parens [.var ⟨.function, 2, .param⟩]] := by decide +kernel
-- `mov.u32 %r3, %tid.x`: a special register with a component.
example : ops "scale" 5 = some [.atom (.reg ⟨3, ⟨b32, 1⟩⟩), .atom (.sreg .tid (some 0))] := by
  decide +kernel
-- `add.s32 %r1, %r2, -1`: the constant is evaluated.
example : ops "fact" 4
    = some [.atom (.reg ⟨4, ⟨b32, 1⟩⟩), .atom (.reg ⟨5, ⟨b32, 1⟩⟩),
            .atom (.imm (.s64 0xFFFFFFFFFFFFFFFF))] := by decide +kernel
-- `st.global.v2.b32 [%rd1], {%r2, 0}`
example : ops "scale" 8
    = some [.brackets [.atom (.reg ⟨5, ⟨b64, 1⟩⟩)],
            .braces [.reg ⟨2, ⟨b32, 1⟩⟩, .imm (.s64 0)]] := by decide +kernel

/-! ## Special registers -/

example : SpecialReg.named.length = 89 := by decide +kernel
example : SpecialReg.ofName? "%tid" = some .tid := by decide +kernel
example : SpecialReg.ofName? "%envreg31" = some (.envreg 31) := by decide +kernel
example : SpecialReg.ofName? "%pm3_64" = some (.pm64 3) := by decide +kernel
example : SpecialReg.ofName? "%envreg32" = none := by decide +kernel
example : SpecialReg.tid.type = ⟨u32, 4⟩ := by decide +kernel
example : SpecialReg.gridid.type = ⟨u64, 1⟩ := by decide +kernel
example : SpecialReg.isExplicitCluster.type = ⟨pred, 1⟩ := by decide +kernel
example : SpecialReg.named.all (fun p => p.2.type.valid) = true := by decide +kernel

/-! ## Linking errors

Each example changes the body of a small function in one way. -/

/-- A module with one function `f` with the given body. -/
def one (body : List Stmt) : Module where
  version := ⟨9, 2⟩
  target := { arch := ⟨120, .base⟩ }
  items := [.func { kind := .func, name := "f", body := some body }]

/-- The error from linking `one body`, if any. -/
def linkError (body : List Stmt) : Option LinkError :=
  match link toy (one body) with
  | .ok _ => none
  | .error e => some e

def regB32 (name : String) : Stmt := .decl (decl .reg b32 name)

-- A well-formed body.
example : linkError [regB32 "%a", ins "mov" ["b32"] [r "%a", n 1], ins "ret" [] []] = none := by
  decide +kernel
-- A register that is not declared.
example : linkError [ins "mov" ["b32"] [r "%a", n 1]] = some (.unknownName "f" "%a") := by
  decide +kernel
-- The same name twice in one scope.
example : linkError [regB32 "%a", regB32 "%a"] = some (.duplicateName "f" "%a") := by
  decide +kernel
-- An inner block may reuse a name, and the name is gone when the block ends.
example : linkError [regB32 "%a", .blockOpen, regB32 "%a", .blockClose] = none := by
  decide +kernel
example : linkError [.blockOpen, regB32 "%a", .blockClose, ins "mov" ["b32"] [r "%a", n 1]]
    = some (.unknownName "f" "%a") := by decide +kernel
-- Blocks that do not match.
example : linkError [.blockOpen] = some (.unbalancedBlocks "f") := by decide +kernel
example : linkError [.blockClose] = some (.unbalancedBlocks "f") := by decide +kernel
-- Two labels with one name.
example : linkError [.label "L", ins "ret" [] [], .label "L"] = some (.duplicateName "f" "L") := by
  decide +kernel
-- A label may be used before it appears.
example : linkError [ins "bra" [] [r "L"], .label "L", ins "ret" [] []] = none := by
  decide +kernel
-- A guard must be a predicate register.
example : linkError [regB32 "%a", ins "ret" [] [] (guard := some { pred := "%a" })]
    = some (.badGuard "f" "%a") := by decide +kernel
-- A constant expression without a value.
example : linkError [regB32 "%a", ins "mov" ["b32"] [r "%a", .const (.bin .div (.int 1) (.int 0))]]
    = some (.badConstant "f") := by decide +kernel
-- A vector component of something that is not a register.
example : linkError [.label "L", ins "bra" [] [.atom (.ident "L" (some 0))]]
    = some (.badUse "f" "L") := by decide +kernel
-- An opcode the instruction set does not have; the report carries the position.
example : linkError [regB32 "%a", ins "mov" ["b32"] [r "%a", n 1], ins "frobnicate" [] []]
    = some (.decode "f" 1 (.unknownOpcode "frobnicate")) := by decide +kernel

-- A branch table: the label of `.branchtargets` resolves to the positions of its labels.
example : (link toy (one [.decl (decl .reg u32 "%i"), .label "ts", .branchTargets ["A", "B"],
      ins "bra" [] [r "%i", r "ts"], .label "A", ins "ret" [] [], .label "B", ins "ret" [] []])
    |>.toOption.bind fun m => (m.func? "f").bind fun f =>
      ((f.body.getD [])[0]?).map (·.instr.operands))
    = some [.atom (.reg ⟨0, ⟨u32, 1⟩⟩), .atom (.branchTargets [1, 2])] := by decide +kernel

/-! ## Validity -/

example : sample.Valid table toy := by decide +kernel

/-- The error from checking a module, if any. -/
def checkError (t : FeatureTable) (m : Module) : Option CheckError :=
  match check t toy m with
  | .ok _ => none
  | .error e => some e

example : checkError table sample = none := by decide +kernel

-- Gating: with a table in which `mul.wide` only exists from PTX 9.3, the kernel's
-- `mul.wide.u32` (its seventh instruction) makes the 9.2 module invalid.
def lateTable : FeatureTable := fun f =>
  if f.name == "mul.wide" then some [{ since := ⟨9, 3⟩, rule := .all }] else none

example : checkError lateTable sample = some (.unavailable "scale" 6 ⟨"mul.wide"⟩) := by
  decide +kernel
-- A feature the table does not list is available nowhere.
example : checkError (fun _ => none) sample = some (.unavailable "scale" 6 ⟨"mul.wide"⟩) := by
  decide +kernel

-- A target that does not exist in the module's version: `sm_110` appeared in PTX 9.0.
def earlyVersion : Module :=
  { sample with version := ⟨8, 8⟩, target := { arch := ⟨110, .base⟩ } }

example : checkError table earlyVersion = some (.badTarget ⟨110, .base⟩ ⟨8, 8⟩) := by
  decide +kernel
-- The same for a `.target` directive later in the module.
def laterTarget : Module :=
  { sample with items := sample.items ++ [Item.target { arch := ⟨107, .base⟩ }] }

example : checkError table laterTarget = some (.badTarget ⟨107, .base⟩ ⟨9, 2⟩) := by
  decide +kernel

-- Illegal declarations: a vector of four doubles, a predicate in memory, an alignment of 3.
example : checkError table (one [.decl { space := .reg, type := .data ⟨f64, 4⟩, name := "%v" }])
    = some (.badType "f" "register") := by decide +kernel
example : checkError table (one [.decl (decl .local pred "flag")])
    = some (.badType "f" "flag") := by decide +kernel
def badAlign : VarDecl := { decl .local b8 "buf" with align := some 3, dims := [some 16] }

example : checkError table (one [.decl badAlign]) = some (.badType "f" "buf") := by
  decide +kernel
-- A linking error is reported as such.
example : checkError table (one [.blockClose]) = some (.link (.unbalancedBlocks "f")) := by
  decide +kernel

end PTX.Tests.Linked
