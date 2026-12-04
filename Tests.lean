module

import Tests.Core.Config
import Tests.Core.Bits
import Tests.Core.Types
import Tests.Core.Float
import Tests.Core.FloatGpu
import Tests.Core.Syntax
import Tests.Core.Linked
import Tests.Core.Variables
import Tests.Core.Memory
import Tests.Core.Thread
import Tests.Core.Machine
import Tests.Core.Prog
import Tests.Core.Effect
import Tests.Core.Interp
import Tests.Core.Step
import Tests.Core.Run
import Tests.Instructions.Common
import Tests.Instructions.Mov
import Tests.Instructions.Add
import Tests.Instructions.Addc
import Tests.Instructions.AddcLaw
import Tests.Instructions.Subc
import Tests.Instructions.Cvt
import Tests.Instructions.CpAsync
import Tests.Instructions.Mbarrier
import Tests.Instructions.Fence
import Tests.Instructions.Trap
import Tests.Instructions.Cluster
import Tests.Instructions.Activemask
import Tests.Instructions.Discard
import Tests.Instructions.Stack
import Tests.Instructions.Szext
import Tests.Instructions.Vote
import Tests.Instructions.Gating
import Tests.Instructions.SubcLaw
import Tests.Instructions.Bar
import Tests.Instructions.BarLaw
import Tests.Instructions.OrderlyLaw
import Tests.Instructions.Atom
import Tests.Instructions.AtomLaw
import Tests.Instructions.AddFloat
import Tests.Instructions.AddHalf
import Tests.Instructions.AddMixed
import Tests.Instructions.Rcp
import Tests.Instructions.Mul
import Tests.Instructions.MulHalf
import Tests.Instructions.MulHalfVectors
import Tests.Instructions.MulHalfGpu
import Tests.Instructions.Ld
import Tests.Instructions.St
import Tests.Instructions.Ret
import Tests.Instructions.Bra
import Tests.Instructions.Setp
import Tests.Instructions.Call
import Tests.Instructions.Fma
import Tests.Instructions.FmaVectors
import Tests.Instructions.FmaGpu
import Tests.Instructions.AddVectors
import Tests.Instructions.AddGpu
import Tests.Instructions.AddHalfVectors
import Tests.Instructions.AddHalfGpu
import Tests.Instructions.AddMixedVectors
import Tests.Instructions.AddMixedGpu
import Tests.Instructions.RcpVectors
import Tests.Instructions.RcpGpu
import Tests.Instructions.Laws
import Tests.Instructions.Run
import Tests.Instructions.Loop
import Tests.Instructions.Shfl
import Tests.Instructions.ShflLaw
import Tests.Instructions.Mma
import Tests.Instructions.MmaLaw
import Tests.Instructions.MmaFloat
import Tests.Instructions.MmaFloatLaw
import Tests.Instructions.Set
import Tests.Kernels.Dot
import Tests.Kernels.Counter
import Tests.Kernels.Exchange

/-!
# Tests

Checked examples for the libraries. They live outside `PTXLean/` so that they can keep growing
after the core is locked. Building this library runs them.
-/
