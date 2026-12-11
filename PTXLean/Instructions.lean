module

public import PTXLean.Core
public import PTXLean.Instructions.Common
public import PTXLean.Instructions.Mov
public import PTXLean.Instructions.Add
public import PTXLean.Instructions.Addc
public import PTXLean.Instructions.Subc
public import PTXLean.Instructions.Madc
public import PTXLean.Instructions.Sub
public import PTXLean.Instructions.SubFloat
public import PTXLean.Instructions.IntArith
public import PTXLean.Instructions.MulInt
public import PTXLean.Instructions.MadInt
public import PTXLean.Instructions.Clmad
public import PTXLean.Instructions.Mul24
public import PTXLean.Instructions.Mad24
public import PTXLean.Instructions.MadFloat
public import PTXLean.Instructions.Sad
public import PTXLean.Instructions.DivInt
public import PTXLean.Instructions.RemInt
public import PTXLean.Instructions.AbsInt
public import PTXLean.Instructions.MinMax
public import PTXLean.Instructions.Neg
public import PTXLean.Instructions.MinInt
public import PTXLean.Instructions.MaxInt
public import PTXLean.Instructions.MinMaxFloat
public import PTXLean.Instructions.MinFloat
public import PTXLean.Instructions.MinHalf
public import PTXLean.Instructions.MaxFloat
public import PTXLean.Instructions.MaxHalf
public import PTXLean.Instructions.Popc
public import PTXLean.Instructions.Clz
public import PTXLean.Instructions.Bfind
public import PTXLean.Instructions.Brev
public import PTXLean.Instructions.Fns
public import PTXLean.Instructions.Bfe
public import PTXLean.Instructions.Bfi
public import PTXLean.Instructions.LogicShift
public import PTXLean.Instructions.And
public import PTXLean.Instructions.Or
public import PTXLean.Instructions.Xor
public import PTXLean.Instructions.Not
public import PTXLean.Instructions.Cnot
public import PTXLean.Instructions.Lop3
public import PTXLean.Instructions.Shf
public import PTXLean.Instructions.Shl
public import PTXLean.Instructions.Shr
public import PTXLean.Instructions.Cvt
public import PTXLean.Instructions.Cvta
public import PTXLean.Instructions.Isspacep
public import PTXLean.Instructions.CvtPack
public import PTXLean.Instructions.Szext
public import PTXLean.Instructions.Bmsk
public import PTXLean.Instructions.Dp4a
public import PTXLean.Instructions.Dp2a
public import PTXLean.Instructions.CopySign
public import PTXLean.Instructions.Bar
public import PTXLean.Instructions.Atom
public import PTXLean.Instructions.CpAsync
public import PTXLean.Instructions.Mbarrier
public import PTXLean.Instructions.Fence
public import PTXLean.Instructions.Trap
public import PTXLean.Instructions.Nanosleep
public import PTXLean.Instructions.Pmevent
public import PTXLean.Instructions.Exit
public import PTXLean.Instructions.TraceMark
public import PTXLean.Instructions.Discard
public import PTXLean.Instructions.Createpolicy
public import PTXLean.Instructions.Stack
public import PTXLean.Instructions.Vadd
public import PTXLean.Instructions.Activemask
public import PTXLean.Instructions.Griddepcontrol
public import PTXLean.Instructions.AddFloat
public import PTXLean.Instructions.Half
public import PTXLean.Instructions.Mixed
public import PTXLean.Instructions.AddHalf
public import PTXLean.Instructions.SubHalf
public import PTXLean.Instructions.AddMixed
public import PTXLean.Instructions.SubMixed
public import PTXLean.Instructions.Ret
public import PTXLean.Instructions.Address
public import PTXLean.Instructions.Ld
public import PTXLean.Instructions.St
public import PTXLean.Instructions.Bra
public import PTXLean.Instructions.SetCompare
public import PTXLean.Instructions.Setp
public import PTXLean.Instructions.SetpHalf
public import PTXLean.Instructions.SetHalf
public import PTXLean.Instructions.CompareSelect
public import PTXLean.Instructions.Selp
public import PTXLean.Instructions.Slct
public import PTXLean.Instructions.Call
public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.Fma
public import PTXLean.Instructions.DivFloat
public import PTXLean.Instructions.Rcp
public import PTXLean.Instructions.AbsFloat
public import PTXLean.Instructions.AbsHalf
public import PTXLean.Instructions.TanhHalf
public import PTXLean.Instructions.Sqrt
public import PTXLean.Instructions.Testp
public import PTXLean.Instructions.RcpApproxFtzF64
public import PTXLean.Instructions.Rsqrt
public import PTXLean.Instructions.RsqrtApproxFtzF64
public import PTXLean.Instructions.Sin
public import PTXLean.Instructions.Cos
public import PTXLean.Instructions.NegFloat
public import PTXLean.Instructions.NegHalf
public import PTXLean.Instructions.Enclosure
public import PTXLean.Instructions.Lg2
public import PTXLean.Instructions.Ex2
public import PTXLean.Instructions.Ex2Half
public import PTXLean.Instructions.Tanh
public import PTXLean.Instructions.Mul
public import PTXLean.Instructions.MulHalf
public import PTXLean.Instructions.MulMixed
public import PTXLean.Instructions.FmaHalf
public import PTXLean.Instructions.FmaMixed
public import PTXLean.Instructions.Shfl
public import PTXLean.Instructions.Prmt
public import PTXLean.Instructions.Vote
public import PTXLean.Instructions.Mma
public import PTXLean.Instructions.MmaFloat
public import PTXLean.Instructions.Set
public import PTXLean.Instructions.Calls
public import PTXLean.Instructions.Features
public import PTXLean.Instructions.Steps
public import PTXLean.Instructions.Orderly
public import PTXLean.Instructions.Trust

/-!
# PTXLean.Instructions

Instruction definitions, written against the interface in `PTXLean.Core`. See
`docs/design.md`, 8.3.

* One file for each instruction or family of instructions: `Instructions/Mov.lean`,
  `Add.lean`, `Sub.lean`, `MulInt.lean`, `MadInt.lean`, `Clmad.lean`, `Mul24.lean`, `Mad24.lean`, `Sad.lean`, `DivInt.lean`, `RemInt.lean`, `AbsInt.lean`, `Neg.lean`, `MinInt.lean`, `MaxInt.lean`, `MinFloat.lean`, `MaxFloat.lean`, `MinHalf.lean`, `MaxHalf.lean`, `Popc.lean`, `Clz.lean`, `Bfind.lean`, `Brev.lean`, `Fns.lean`, `Bfe.lean`, `Bfi.lean`, `And.lean`, `Or.lean`, `Xor.lean`, `Not.lean`, `Cnot.lean`, `Lop3.lean`, `Shf.lean`, `Shl.lean`, `Shr.lean`, `Addc.lean`, `Subc.lean`, `Madc.lean`, `Cvt.lean`, `Cvta.lean`, `CvtPack.lean`, `Isspacep.lean`, `Szext.lean`, `Bmsk.lean`, `Dp4a.lean` and `Dp2a.lean` (with `DotProduct.lean`), `CopySign.lean`, `Atom.lean`, `CpAsync.lean`, `Mbarrier.lean`, `Fence.lean`, `Trap.lean`, `Nanosleep.lean`, `Pmevent.lean`, `Exit.lean`, `TraceMark.lean`, `Discard.lean`, `Createpolicy.lean`, `Stack.lean`, `Vadd.lean` (with `Video.lean`), `Activemask.lean`, `Griddepcontrol.lean`, `Bar.lean`, `AddFloat.lean`, `SubFloat.lean`, `AddHalf.lean`, `SubHalf.lean`, `AddMixed.lean`, `SubMixed.lean`, `MulMixed.lean`, `Ld.lean`, `St.lean`, `Ret.lean`,
  `Bra.lean`, `SetCompare.lean` (`set`), `Setp.lean`, `SetpHalf.lean`, `SetHalf.lean`, `Selp.lean`, `Slct.lean`, `Call.lean`, `Fma.lean`, `MadFloat.lean`, `DivFloat.lean`, `Rcp.lean`, `RcpApproxFtzF64.lean`, `AbsFloat.lean`, `AbsHalf.lean`, `Sqrt.lean`, `Rsqrt.lean`, `RsqrtApproxFtzF64.lean`, `Sin.lean`, `Cos.lean`, `Lg2.lean`, `Ex2.lean`, `Ex2Half.lean`, `Tanh.lean`, `TanhHalf.lean`, `NegFloat.lean`, `NegHalf.lean`, `Testp.lean`, `Mul.lean`, `MulHalf.lean`, `FmaHalf.lean`, `FmaMixed.lean`,
  `Shfl.lean`, `Prmt.lean`, `Vote.lean`, `Mma.lean`, `MmaFloat.lean`. The header of each says which part of
  the instruction it defines and how it was checked. An instruction is one of the spec's:
  integer, floating-point, half-precision and mixed-precision `add` have one opcode and a
  file each, and so have integer, floating-point, half-precision and mixed-precision
  `mul`, and integer and
  floating-point `div`, `min` and `max`.
* `Instructions/Common.lean`: what the files share, and the parts each of them has.
* `Instructions/Address.lean`: what the memory instructions share: the address operand
  and the qualifiers of an access.
* `Instructions/Floats.lean`: what the floating-point instructions share: `.ftz`,
  `.sat`, a NaN result as a choice of the oracle, the results of a packed type written
  together, an approximate result as a choice among those within a bound, and
  multiply-add fusion.
* `Instructions/Enclosure.lean`: an enclosure of the exponential, `2^a` and `e^x` for a
  rational argument, as two rationals computed in integer arithmetic (`ex2`, and `tanh` to
  come), of `log2 a` (`lg2`), and of the sine and the cosine, in radians and in cycles
  (`sin` and `cos`); that it contains the real value is a proof owed to the library
  over the reals.
* `Instructions/Half.lean`: what the half-precision instructions (9.7.4) share: their
  types, the order of their modifiers, their operands, the refusals of a component of a
  vector register as destination, and the values of a packed type element by element.
* `Instructions/Mixed.lean`: what the mixed-precision instructions (9.7.5) share: the
  types of a form, a source widened exactly, the order of the modifiers, the refusal of a
  component of a vector register as destination, and the rows of the feature table.
* `Instructions/IntArith.lean`: what the integer arithmetic instructions (9.7.1) share:
  their types, the modes of `mul` and the part of a product each keeps, and the rule for
  their operands.
* `Instructions/MinMax.lean`: what integer `min` and `max` share: their types, their
  form, decoder and program, with the direction of the comparison as a parameter.
* `Instructions/MinMaxFloat.lean`: what floating-point `min` and `max` share: their form,
  decoder, value and program, with the direction as a parameter, and the canonical NaN of
  `.NaN`.
* `Instructions/LogicShift.lean`: what the logic and shift instructions (9.7.9) share:
  their types, the rule for their operands, and the form of an instruction with two
  sources of its type.
* `Instructions/CompareSelect.lean`: what the comparison and selection instructions
  (9.7.7, 9.7.8) share: their types, and the form of an instruction that selects one of
  two sources by a third.
* `Instructions/Set.lean`: the files put together into one instruction set.
* `Instructions/Calls.lean`: the rules of 7.1 around calls, which are about more than one
  instruction, and `Instructions.check`, the check of a module for this instruction set.
* `Instructions/Features.lean`: the feature table of the instruction set: when each
  feature of a form, a type or a special register is there, by PTX version and target.
* `Instructions/Steps.lean`: the laws of the instructions as steps of a thread in a call,
  for a proof that goes through a kernel step by step.
* `Instructions/Orderly.lean`: the instruction set is orderly (`Step.Orderly`): no program
  but those of the barriers performs an arrival at a barrier of a CTA or of the cluster,
  and those perform one, as their last effect. So in every state a run reaches, a barrier
  that is complete has a thread whose step completes it or reports the undefined
  behaviour of the barrier.

The instructions so far are pilots, each defined in part, but integer `sub`, `and` and
`or`, which are defined in whole. When each of their features is
there is in `Instructions/Features.lean`.

Files under `PTXLean/Instructions` may import only `PTXLean.Core.*`,
`PTXLean.Instructions.*` and Lean's own libraries; they must not import Mathlib.
* `Instructions/Trust.lean`: a kernel of this instruction set meets its contract
  (`Instructions.Meets`): its module is the checked module text, and it has the form of
  the core (`Trust.Meets`).
-/
