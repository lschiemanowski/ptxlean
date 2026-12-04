module

public import PTXLean.Core.Trust
public import PTXLean.Instructions.Features

/-!
# A kernel of PTX meets its contract

`Instructions.Meets src m pre post` puts beside the form of the core (`Trust.Meets`,
`PTXLean/Core/Trust/Basic.lean`) what is checked of a module of this instruction set:
`m` is the module `src`, a syntax tree, checked (`checkModule`: it links, every instruction
decodes, every feature it uses is there under its version and target, and it keeps the
rules around calls). Linking alone asks nothing of versions and targets, so without this a
theorem could be about a module that is not PTX of its version. The check is not all of
what makes a module valid: the availability of some directives and the `debug` option of
`.target` are not checked (`TODO.md`), and that the tree is what a text says is the
printer's and the parser's matter.
-/

@[expose] public section

namespace PTX.Instructions

/-- **A kernel of this instruction set meets its contract**: its module is the checked
module `src`, and under the semantics of the instruction set it meets the contract
(`Trust.Meets`). -/
structure Meets (src : Module) (m : LModule Form) (pre : Launch → Start → Prop)
    (post : Launch → Start → Machine → Prop) : Prop where
  checked : checkModule src = .ok m
  meets   : Trust.Meets semantics m pre post

end PTX.Instructions
