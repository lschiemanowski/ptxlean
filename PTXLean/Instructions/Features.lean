module

public import PTXLean.Instructions.Set
public import PTXLean.Instructions.Calls

/-!
# The feature table of the instruction set

When each feature is there: from which PTX version, and on which targets
(`docs/design.md`, 5.1). The core has the kinds of statement the spec makes
(`Availability`, `TargetRule`) and the check of a module against a table (`PTX.check`);
this is the table, for everything the instruction files, the types and the special
registers name.

A statement of the spec is of one of these shapes, and the table has it as it is written:

* "Introduced in PTX ISA version 7.6", "requires `sm_70` or higher": one clause
  (`szext`).
* A feature for families of targets: a clause for each (`add.sat.u32`: `sm_107f` and
  `sm_120f` "or higher in the same family").
* A feature that was removed: "`vote` is not supported on `sm_70` or higher starting PTX
  ISA version 6.4". Two clauses: as it was introduced, until 6.4; and from 6.4, on the
  targets from its first one to below `sm_70` (`TargetRule.between`). The deprecated
  `shfl` is the same, from PTX 3.0 and `sm_30`.

**Where a statement is.** Each instruction file names its features beside the form that
uses them and quotes the spec there. Here they are in one list, `named`, with the clause
for each. The features of the types (`DataType.feature?`, `.name`) and of the special
registers (`SpecialReg.feature`, the name of the register) are made from the lists of the
core.

**Types.** The fundamental types are as old as PTX, except `.b128` ("support for `.b128`
type introduced in PTX ISA version 8.3" and it "requires `sm_70` or higher", in the notes
of each instruction that has it; this is the least a form with the type asks, and a form
can ask more, as `atom` does with `sm_90`; `ptxas` says "Feature 'Type .b128' requires PTX ISA
.version 8.3 or later" also of a declaration) and `.f64`, which "requires `sm_13` or
higher" wherever an instruction has it. The other types (`.bf16`, the
packed and the alternate formats) "cannot be used as fundamental types" and are
"supported as source or destination formats by certain instructions" (5.2.3): the
instruction that takes one has a feature of its own, and the name of the type is gated by
nothing.

**What the table is exact for.** The versions in scope, 7.0 and later. A clause gives
the version a feature was introduced with where the spec states one, also when that is
before 7.0; but forms that are as old as PTX 1.x are gated by no version (a 32-bit
`add.cc` under PTX 1.1, `rcp.approx` before 1.4), and a module of such a version is not
what the check is for. Not confirmed from the text of the spec, and of no consequence
from 7.0 on: that the directed rounding of `add.f32` and `mul.f32` is as old as the
instruction, that a declaration of `.f64` needs `sm_13` and one of `.b128` PTX 8.3, and
that `.f16` and `.f16x2` can be declared from PTX 1.0.

**What is not here.** Target options: `.f64` on `sm_10` to `sm_12` with `map_f64_to_f32`.
The versions before 6.3 and the targets below `sm_75` are from the text of the spec
alone: the `ptxas` at hand takes no older target, and no older version with the targets it
takes (`scripts/probes/gating.py` says what was compared).
-/

@[expose] public section

namespace PTX

namespace Instructions

/-- "Introduced in PTX ISA version `major.minor`", on the targets of `rule`. -/
def since (major minor : Nat) (rule : TargetRule := .all) : Clause :=
  { since := ⟨major, minor⟩, rule }

/-- **The features the instruction files name**, each with when it is there. -/
def named : List (Feature × Availability) :=
  [-- integer arithmetic
   -- `dp4a`: "Introduced in PTX ISA version 5.0", "Requires sm_61 or higher" (9.7.1.24)
   (Dp4a.feature, [since 5 0 (.atLeast 61)]),
   -- `dp2a`: "Introduced in PTX ISA version 5.0", "Requires sm_61 or higher" (9.7.1.25)
   (Dp2a.feature, [since 5 0 (.atLeast 61)]),
   (Add.satU32Feature, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (Add.packedFeature .u16x2, [since 8 0 (.atLeast 90)]),
   (Add.packedFeature .s16x2, [since 8 0 (.atLeast 90)]),
   (Add.satPackedFeature .u16x2, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (Add.satPackedFeature .s16x2, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (Add.packedFeature .u8x4, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (Add.packedFeature .s8x4, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (Addc.wideFeature, [since 4 3 (.atLeast 20)]),
   (Subc.wideFeature, [since 4 3 (.atLeast 20)]),
   -- `mad.cc` and `madc`: 32-bit from PTX 3.0, 64-bit from PTX 4.3, "Requires target sm_20
   -- or higher" (9.7.2.5, 9.7.2.6)
   (Madc.feature, [since 3 0 (.atLeast 20)]),
   (Madc.wideFeature, [since 4 3 (.atLeast 20)]),
   (Sub.packedFeature .u8x4, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (Sub.packedFeature .s8x4, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (Neg.packedFeature, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (MinMax.packedFeature .min .u16x2, [since 8 0 (.atLeast 90)]),
   (MinMax.packedFeature .min .s16x2, [since 8 0 (.atLeast 90)]),
   (MinMax.reluFeature .min, [since 8 0 (.atLeast 90)]),
   (MinMax.packedFeature .min .u8x4, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (MinMax.packedFeature .min .s8x4, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (MinMax.packedFeature .max .u16x2, [since 8 0 (.atLeast 90)]),
   (MinMax.packedFeature .max .s16x2, [since 8 0 (.atLeast 90)]),
   (MinMax.reluFeature .max, [since 8 0 (.atLeast 90)]),
   (MinMax.packedFeature .max .u8x4, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   (MinMax.packedFeature .max .s8x4, [since 9 2 (.family 107), since 9 2 (.family 120)]),
   -- "Introduced in PTX ISA version 9.3", "requires sm_80 or higher" (9.7.1.5)
   (Clmad.feature, [since 9 3 (.atLeast 80)]),
   (Popc.feature, [since 2 0 (.atLeast 20)]),
   (Clz.feature, [since 2 0 (.atLeast 20)]),
   (Bfind.feature, [since 2 0 (.atLeast 20)]),
   (Brev.feature, [since 2 0 (.atLeast 20)]),
   (Fns.feature, [since 6 0 (.atLeast 30)]),
   (Bfe.feature, [since 2 0 (.atLeast 20)]),
   (Bfi.feature, [since 2 0 (.atLeast 20)]),
   (Szext.feature, [since 7 6 (.atLeast 70)]),
   (Bmsk.feature, [since 7 6 (.atLeast 70)]),
   -- comparison and selection: `set` of a packed type, "introduced in PTX ISA version 9.4",
   -- "supported on following family-specific architectures: sm_107f or higher in the same
   -- family" (9.7.7.1)
   (SetCompare.packedFeature .u16x2, [since 9 4 (.family 107)]),
   (SetCompare.packedFeature .s16x2, [since 9 4 (.family 107)]),
   (SetCompare.packedFeature .u8x4, [since 9 4 (.family 107)]),
   (SetCompare.packedFeature .s8x4, [since 9 4 (.family 107)]),
   -- logic and shift
   (Lop3.feature, [since 4 3 (.atLeast 50)]),
   (Lop3.boolOpFeature, [since 8 2 (.atLeast 70)]),
   (Shf.feature, [since 3 1 (.atLeast 32)]),
   -- floating point
   (CopySign.feature, [since 2 0 (.atLeast 20)]),
   (AddFloat.directedFeature, [since 1 0 (.atLeast 20)]),
   (AddFloat.pairFeature, [since 8 6 (.atLeast 100)]),
   (SubFloat.directedFeature, [since 1 0 (.atLeast 20)]),
   (SubFloat.pairFeature, [since 8 6 (.atLeast 100)]),
   (Mul.directedFeature, [since 1 0 (.atLeast 20)]),
   (Mul.pairFeature, [since 8 6 (.atLeast 100)]),
   (⟨"fma.f32"⟩, [since 2 0 (.atLeast 20)]),
   (⟨"fma.f64"⟩, [since 1 4 (.atLeast 13)]),
   (Fma.pairFeature, [since 8 6 (.atLeast 100)]),
   -- PTX 2.0: the version that has `sm_20` (and from which "a rounding modifier is required
   -- for `mad.f32` for `sm_20` and higher targets"); the section names no other.
   (MadFloat.roundedFeature, [since 2 0 (.atLeast 20)]),
   (DivFloat.roundedFeature, [since 1 4 (.atLeast 20)]),
   (DivFloat.directedFeature, [since 1 4 (.atLeast 20)]),
   (MinMaxFloat.nanFeature .min, [since 7 0 (.atLeast 80)]),
   (MinMaxFloat.xorsignFeature .min, [since 7 2 (.atLeast 86)]),
   (MinMaxFloat.threeFeature .min, [since 8 8 (.atLeast 100)]),
   (MinMaxFloat.nanFeature .max, [since 7 0 (.atLeast 80)]),
   (MinMaxFloat.xorsignFeature .max, [since 7 2 (.atLeast 86)]),
   (MinMaxFloat.threeFeature .max, [since 8 8 (.atLeast 100)]),
   (Rcp.roundedFeature, [since 2 0 (.atLeast 20)]),
   (Rcp.directedFeature, [since 2 0 (.atLeast 20)]),
   (RcpApproxFtzF64.feature, [since 2 1 (.atLeast 20)]),
   (RsqrtApproxFtzF64.feature, [since 4 0 (.atLeast 20)]),
   (Sqrt.roundedFeature, [since 2 0 (.atLeast 20)]),
   (Sqrt.directedFeature, [since 2 0 (.atLeast 20)]),
   (Sin.cyclesFeature, [since 9 5]),
   (Cos.cyclesFeature, [since 9 5]),
   (Tanh.feature, [since 7 0 (.atLeast 75)]),
   (Testp.feature, [since 2 0 (.atLeast 20)]),
   (halfFeature, [since 4 2 (.atLeast 53)]),
   (AddHalf.bf16Feature, [since 7 8 (.atLeast 90)]),
   (AddHalf.bf16x2Feature, [since 7 8 (.atLeast 90)]),
   (SubHalf.bf16Feature, [since 7 8 (.atLeast 90)]),
   (SubHalf.bf16x2Feature, [since 7 8 (.atLeast 90)]),
   (SetpHalf.bf16Feature, [since 7 8 (.atLeast 90)]),
   (SetpHalf.bf16x2Feature, [since 7 8 (.atLeast 90)]),
   (SetHalf.intFeature, [since 6 5 (.atLeast 53)]),
   (SetHalf.bf16Feature, [since 7 8 (.atLeast 90)]),
   (SetHalf.bf16x2Feature, [since 7 8 (.atLeast 90)]),
   (MulHalf.bf16Feature, [since 7 8 (.atLeast 90)]),
   (MulHalf.bf16x2Feature, [since 7 8 (.atLeast 90)]),
   (NegHalf.feature, [since 6 0 (.atLeast 53)]),
   (NegHalf.bf16Feature, [since 7 0 (.atLeast 80)]),
   (AbsHalf.f16Feature, [since 6 5 (.atLeast 53)]),
   (AbsHalf.bf16Feature, [since 7 0 (.atLeast 80)]),
   (AbsHalf.bf16x2Feature, [since 7 0 (.atLeast 80)]),
   (MinMaxHalf.f16Feature .min, [since 7 0 (.atLeast 80)]),
   (MinMaxHalf.bf16Feature .min, [since 7 0 (.atLeast 80)]),
   (MinMaxHalf.bf16x2Feature .min, [since 7 0 (.atLeast 80)]),
   (MinMaxHalf.f16Feature .max, [since 7 0 (.atLeast 80)]),
   (MinMaxHalf.bf16Feature .max, [since 7 0 (.atLeast 80)]),
   (MinMaxHalf.bf16x2Feature .max, [since 7 0 (.atLeast 80)]),
   (FmaHalf.reluFeature, [since 7 0 (.atLeast 80)]),
   (FmaHalf.bf16Feature, [since 7 0 (.atLeast 80)]),
   (FmaHalf.oobFeature, [since 8 1 (.atLeast 90)]),
   (TanhHalf.f16Feature, [since 7 0 (.atLeast 75)]),
   (TanhHalf.bf16Feature, [since 7 8 (.atLeast 90)]),
   (TanhHalf.bf16x2Feature, [since 7 8 (.atLeast 90)]),
   (Ex2Half.f16Feature, [since 7 0 (.atLeast 75)]),
   (Ex2Half.bf16Feature, [since 7 8 (.atLeast 90)]),
   (Ex2Half.bf16x2Feature, [since 7 8 (.atLeast 90)]),
   -- mixed-precision `add` (9.7.5.1): `Mixed.scalarSince`, `Mixed.packedSince`
   (AddMixed.feature .f16, Mixed.scalarSince),
   (AddMixed.feature .bf16, Mixed.scalarSince),
   (AddMixed.packedFeature, Mixed.packedSince),
   -- mixed-precision `sub` (9.7.5.2), in the same words
   (SubMixed.feature .f16, Mixed.scalarSince),
   (SubMixed.feature .bf16, Mixed.scalarSince),
   (SubMixed.packedFeature, Mixed.packedSince),
   -- mixed-precision `mul` (9.7.5.4): `Mixed.packedSince`
   (MulMixed.feature, Mixed.packedSince),
   -- mixed-precision `fma` (9.7.5.3): the packed forms are refused, their row is there
   (FmaMixed.feature .f16, Mixed.scalarSince),
   (FmaMixed.feature .bf16, Mixed.scalarSince),
   (FmaMixed.packedFeature, Mixed.packedSince),
   -- memory
   (weakFeature, [since 6 0 (.atLeast 70)]),
   (genericFeature, [since 2 0 (.atLeast 20)]),
   (Isspacep.feature, [since 2 0 (.atLeast 20)]),
   (Isspacep.constFeature, [since 3 1]),
   (Isspacep.paramFeature, [since 7 7 (.atLeast 70)]),
   (Cvta.feature, [since 2 0 (.atLeast 20)]),
   -- `prmt` (9.7.10.7): "Introduced in PTX ISA version 2.0", "requires `sm_20` or higher"
   (Prmt.feature, [since 2 0 (.atLeast 20)]),
   (Cvta.constFeature, [since 3 1]),
   (Cvta.paramFeature, [since 7 7 (.atLeast 70)]),
   -- the address of a kernel with `mov` (9.7.10.3)
   (Mov.kernelFeature, [since 3 1 (.atLeast 35)]),
   (⟨"::cta"⟩, [since 7 8 (.atLeast 30)]),
   (⟨"::cluster"⟩, [since 7 8 (.atLeast 90)]),
   (⟨"::entry"⟩, [since 8 3]),
   (⟨"::func"⟩, [since 8 3]),
   (Atom.feature, [since 1 1 (.atLeast 11)]),
   (Atom.wideFeature, [since 1 2 (.atLeast 12)]),
   (Atom.scopeFeature, [since 5 0 (.atLeast 60)]),
   (Atom.semFeature, [since 6 0 (.atLeast 70)]),
   (CpAsync.feature, [since 7 0 (.atLeast 80)]),
   (CpAsync.ctaFeature, [since 7 8 (.atLeast 80)]),
   (CpAsync.bulkFeature, [since 8 0 (.atLeast 90)]),
   (CpAsync.bulkCtaFeature, [since 8 6 (.atLeast 90)]),
   (Mbarrier.feature, [since 7 0 (.atLeast 80)]),
   (Mbarrier.sinkFeature, [since 7 1 (.atLeast 80)]),
   (Mbarrier.parityFeature, [since 7 1 (.atLeast 80)]),
   (Mbarrier.ctaFeature, [since 7 8 (.atLeast 80)]),
   (Mbarrier.countFeature, [since 7 8 (.atLeast 90)]),
   (Mbarrier.tryFeature, [since 7 8 (.atLeast 90)]),
   (Mbarrier.semFeature, [since 8 0 (.atLeast 80)]),
   (Mbarrier.relaxedFeature, [since 8 6 (.atLeast 90)]),
   (Mbarrier.txFeature, [since 8 0 (.atLeast 90)]),
   (Discard.feature, [since 7 4 (.atLeast 80)]),
   -- `createpolicy`: "Introduced in PTX ISA version 7.4", "Requires sm_80 or higher";
   -- "createpolicy.range.fabric introduced in PTX ISA version 9.4", "requires sm_100 or
   -- higher" (9.7.10.21; the form is refused, and the row is the section's)
   (Createpolicy.feature, [since 7 4 (.atLeast 80)]),
   (Createpolicy.fabricFeature, [since 9 4 (.atLeast 100)]),
   -- conversion
   (Cvt.bf16FromF32Feature, [since 7 0 (.atLeast 80)]),
   (Cvt.f32FromBf16Feature, [since 7 1 (.atLeast 80)]),
   (Cvt.bf16Feature, [since 7 8 (.atLeast 90)]),
   (Cvt.ftzBf16Feature, [since 7 8 (.atLeast 90)]),
   -- `cvt.pack`: "Introduced in PTX ISA version 6.5", "Requires sm_72 or higher", "Sub byte
   -- types (.u4/.s4 and .u2/.s2) requires sm_75 or higher" (9.7.10.25)
   (CvtPack.feature, [since 6 5 (.atLeast 72)]),
   (CvtPack.subByteFeature, [since 6 5 (.atLeast 75)]),
   (Stack.feature, [since 7 3 (.atLeast 52)]),
   -- the scalar video instructions: "Introduced in PTX ISA version 2.0", "vadd, vsub,
   -- vabsdiff, vmin, vmax require sm_20 or higher" (9.7.20.1.1)
   (Video.feature, [since 2 0 (.atLeast 20)]),
   (Activemask.feature, [since 6 2 (.atLeast 30)]),
   -- `nanosleep`: "introduced in PTX ISA 6.3", "requires sm_70 or higher" (9.7.21.2)
   (Nanosleep.feature, [since 6 3 (.atLeast 70)]),
   -- "Introduced in PTX ISA version 7.8", "Requires sm_90 or higher" (9.7.15.14)
   (Griddepcontrol.feature, [since 7 8 (.atLeast 90)]),
   (Fence.membarFeature, [since 1 4]),
   (Fence.membarSysFeature, [since 2 0 (.atLeast 20)]),
   (Fence.feature, [since 6 0 (.atLeast 70)]),
   (Fence.membarProxyFeature, [since 7 5 (.atLeast 60)]),
   (Fence.proxyFeature, [since 7 5 (.atLeast 70)]),
   (Fence.clusterFeature, [since 7 8 (.atLeast 90)]),
   (Fence.asyncFeature, [since 8 0 (.atLeast 90)]),
   (Fence.semFeature, [since 8 6 (.atLeast 90)]),
   -- control flow
   (Call.indirectFeature, [since 2 1 (.atLeast 20)]),
   -- threads together
   (Bar.feature, [since 1 0]),
   (Bar.countFeature, [since 2 0 (.atLeast 20)]),
   (Bar.barrierFeature, [since 6 0 (.atLeast 30)]),
   (Bar.ctaFeature, [since 7 8]),
   (Bar.clusterFeature, [since 7 8 (.atLeast 90)]),
   (Bar.clusterSemFeature, [since 8 0 (.atLeast 90)]),
   (Shfl.feature, [since 6 0 (.atLeast 30)]),
   (Shfl.removedFeature,
     [{ since := ⟨3, 0⟩, rule := .atLeast 30, «until» := some ⟨6, 4⟩ },
      since 6 4 (.between 30 70)]),
   (Vote.feature, [since 6 0 (.atLeast 30)]),
   (Vote.removedFeature,
     [{ since := ⟨1, 2⟩, rule := .atLeast 12, «until» := some ⟨6, 4⟩ },
      since 6 4 (.between 12 70)]),
   (Vote.ballotFeature, [since 1 2 (.atLeast 20)]),
   (Mma.feature, [since 7 0 (.atLeast 80)]),
   (MmaFloat.feature, [since 7 0 (.atLeast 80)]),
   -- miscellaneous: `pmevent` (9.7.21.3)
   (Pmevent.feature, [since 1 4]),
   (Pmevent.maskFeature, [since 3 0 (.atLeast 20)]),
   -- miscellaneous: `trace.mark`, "introduced in PTX ISA version 9.5", "supported on following
   -- family-specific architectures: sm_107f or higher in the same family" (9.7.21.6)
   (TraceMark.feature, [since 9 5 (.family 107)])]

/-- When a special register is there (chapter 10, the notes of each). -/
def sregAvailability : SpecialReg → Availability
  | .tid | .ntid | .ctaid | .nctaid | .gridid | .clock => [since 1 0]
  | .laneid | .warpid | .smid => [since 1 3]
  | .nwarpid | .nsmid | .clock64 => [since 2 0 (.atLeast 20)]
  | .lanemaskEq | .lanemaskLe | .lanemaskLt | .lanemaskGe | .lanemaskGt =>
    [since 2 0 (.atLeast 20)]
  | .clockHi => [since 5 0 (.atLeast 20)]
  | .isExplicitCluster | .clusterid | .nclusterid | .clusterCtaid | .clusterNctaid
  | .clusterCtarank | .clusterNctarank => [since 7 8 (.atLeast 90)]
  | .pm i => if i.val < 4 then [since 1 3] else [since 3 0 (.atLeast 20)]
  | .pm64 _ => [since 4 0 (.atLeast 50)]
  | .envreg _ => [since 2 1]
  | .globaltimer | .globaltimerLo | .globaltimerHi => [since 3 1 (.atLeast 30)]
  | .reservedSmemOffsetBegin | .reservedSmemOffsetEnd | .reservedSmemOffsetCap
  | .reservedSmemOffset _ => [since 7 6 (.atLeast 80)]
  | .totalSmemSize | .dynamicSmemSize => [since 4 1 (.atLeast 20)]
  | .aggrSmemSize => [since 8 1 (.atLeast 90)]
  | .currentGraphExec => [since 8 0 (.atLeast 50)]
  | .perctamemoryoffset | .perctamemorysize => [since 9 4 (.atLeast 80)]
  | .localityDomainId | .localityDomainSupplementalSm => [since 9 5 (.atLeast 100)]

/-- When the name of a type can be written. -/
def typeAvailability (name : String) : Availability :=
  if name == "b128" then [since 8 3 (.atLeast 70)]
  else if name == "f64" then [since 1 0 (.atLeast 13)]
  else [since 1 0]

/-- Every feature with its availability: those the instruction files name, the types, the
special registers, and the `mask()` operator of an initializer (5.4.4: PTX 7.1, and 7.3
on a constant). -/
def listed : List (Feature × Availability) :=
  named ++
    DataType.named.map (fun p => (⟨"." ++ p.1⟩, typeAvailability p.1)) ++
    SpecialReg.named.map (fun p => (p.2.feature, sregAvailability p.2)) ++
    [(Init.maskFeature, [since 7 1]), (Init.maskConstFeature, [since 7 3])]

/-- **The feature table of the instruction set.** A feature that is not listed is
available nowhere. -/
def table : FeatureTable := fun f => listed.lookup f

/-- The form of a `cvta` instruction. -/
def cvta? : Form → Option Cvta.Form
  | .cvta f => some f
  | _       => none

/-- The rules of instructions that need the module, not one instruction: a `cvta` that
breaks one is invalid where it stands (`Cvta.moduleError`). -/
def moduleRules (lm : LModule Form) : Except Rejected (LModule Form) :=
  match Cvta.moduleError cvta? lm with
  | some (fn, pc, why) => .error (.core (.link (.decode fn pc (.invalid why))))
  | none               => .ok lm

/-- The first `mov` of the module that takes the address of a kernel where the feature of
that is not there (`Mov.kernelFeature`): a form knows the index of a function, and only
the module whether it is a kernel. Reported as the core reports an unavailable feature. -/
def kernelAddressError (lm : LModule Form) : Option CheckError :=
  lm.funcs.findSome? fun f =>
    ((f.body.getD []).zipIdx).findSome? fun (s, pc) =>
      match s.form with
      | .mov g =>
        match g.src with
        | .func fn =>
          if (lm.funcs[fn]?).any (·.kind == .entry) && !table.available s.config Mov.kernelFeature
          then some (.unavailable f.name pc Mov.kernelFeature) else none
        | _ => none
      | _ => none

/-- **A module of this instruction set, checked**: it links, every instruction decodes,
every feature it uses is there under its version and target (also the address of a
kernel, which needs the module, `kernelAddressError`), it keeps the rules around calls,
and the rules of instructions that need the module (`moduleRules`). -/
def checkModule (m : Module) : Except Rejected (LModule Form) :=
  (check table m).bind fun lm =>
    match kernelAddressError lm with
    | some e => .error (.core e)
    | none   => moduleRules lm

/-- A module that passes the check is the module linked with the decoder. Linking alone
asks nothing of versions and targets: a kernel that is proved about should come with the
fact that its module passes this check (`Kernels`, `checked`). -/
theorem link_of_checkModule {m : Module} {lm : LModule Form} (h : checkModule m = .ok lm) :
    link decoder m = .ok lm := by
  unfold checkModule at h
  cases hc : check table m with
  | error e => rw [hc] at h; cases h
  | ok lm' =>
    rw [hc] at h
    simp only [Except.bind] at h
    split at h
    · cases h
    · simp only [moduleRules] at h
      split at h
      · cases h
      · cases h; exact link_of_check hc

end Instructions

end PTX
