module

public import PTXLean.Core.Types
public import PTXLean.Core.Linked.Names

/-!
# Special registers: definitions

The predefined, read-only registers of spec chapter 10, as a closed list with their names
and types. What each one holds is defined with the machine state (`PTXLean.Core.Machine`);
from which PTX version and on which targets it exists is a matter for the feature table.

Types are those of the PTX versions in scope (7.0 and later). `%tid`, `%ntid`, `%ctaid` and
`%nctaid` were 16-bit vectors before version 3.0, and `%gridid` was 16 and then 32 bits
wide. A `mov` may still read them with those types and gets the low bits
(`SpecialReg.legacy`).
-/

@[expose] public section

namespace PTX

/-- The special registers. -/
inductive SpecialReg where
  /-- thread index within the CTA, and CTA dimensions -/
  | tid | ntid
  | laneid | warpid | nwarpid
  /-- CTA index within the grid, and grid dimensions -/
  | ctaid | nctaid
  | smid | nsmid | gridid
  | isExplicitCluster | clusterid | nclusterid
  | clusterCtaid | clusterNctaid | clusterCtarank | clusterNctarank
  | lanemaskEq | lanemaskLe | lanemaskLt | lanemaskGe | lanemaskGt
  | clock | clockHi | clock64
  /-- `%pm0` to `%pm7` -/
  | pm (i : Fin 8)
  /-- `%pm0_64` to `%pm7_64` -/
  | pm64 (i : Fin 8)
  /-- `%envreg0` to `%envreg31` -/
  | envreg (i : Fin 32)
  | globaltimer | globaltimerLo | globaltimerHi
  | reservedSmemOffsetBegin | reservedSmemOffsetEnd | reservedSmemOffsetCap
  /-- `%reserved_smem_offset_0` and `%reserved_smem_offset_1` -/
  | reservedSmemOffset (i : Fin 2)
  | totalSmemSize | aggrSmemSize | dynamicSmemSize
  | currentGraphExec
  | perctamemoryoffset | perctamemorysize
  | localityDomainId | localityDomainSupplementalSm
deriving DecidableEq, Repr

namespace SpecialReg

/-- The special registers without an index, with their names. -/
def plain : List (String × SpecialReg) :=
  [("%tid", tid), ("%ntid", ntid), ("%laneid", laneid), ("%warpid", warpid),
   ("%nwarpid", nwarpid), ("%ctaid", ctaid), ("%nctaid", nctaid), ("%smid", smid),
   ("%nsmid", nsmid), ("%gridid", gridid), ("%is_explicit_cluster", isExplicitCluster),
   ("%clusterid", clusterid), ("%nclusterid", nclusterid), ("%cluster_ctaid", clusterCtaid),
   ("%cluster_nctaid", clusterNctaid), ("%cluster_ctarank", clusterCtarank),
   ("%cluster_nctarank", clusterNctarank), ("%lanemask_eq", lanemaskEq),
   ("%lanemask_le", lanemaskLe), ("%lanemask_lt", lanemaskLt), ("%lanemask_ge", lanemaskGe),
   ("%lanemask_gt", lanemaskGt), ("%clock", clock), ("%clock_hi", clockHi),
   ("%clock64", clock64), ("%globaltimer", globaltimer), ("%globaltimer_lo", globaltimerLo),
   ("%globaltimer_hi", globaltimerHi),
   ("%reserved_smem_offset_begin", reservedSmemOffsetBegin),
   ("%reserved_smem_offset_end", reservedSmemOffsetEnd),
   ("%reserved_smem_offset_cap", reservedSmemOffsetCap),
   ("%total_smem_size", totalSmemSize), ("%aggr_smem_size", aggrSmemSize),
   ("%dynamic_smem_size", dynamicSmemSize), ("%current_graph_exec", currentGraphExec),
   ("%perctamemoryoffset", perctamemoryoffset), ("%perctamemorysize", perctamemorysize),
   ("%locality_domain_id", localityDomainId),
   ("%locality_domain_supplemental_sm", localityDomainSupplementalSm)]

/-- Every special register with its name. -/
def named : List (String × SpecialReg) :=
  plain
    ++ (List.finRange 8).map (fun i => ("%pm" ++ decimal i.val, pm i))
    ++ (List.finRange 8).map (fun i => ("%pm" ++ decimal i.val ++ "_64", pm64 i))
    ++ (List.finRange 32).map (fun i => ("%envreg" ++ decimal i.val, envreg i))
    ++ (List.finRange 2).map (fun i => ("%reserved_smem_offset_" ++ decimal i.val, reservedSmemOffset i))

/-- The special register with the given name, if there is one. -/
def ofName? (name : String) : Option SpecialReg := named.lookup name

/-- The declared type of a special register. -/
def type : SpecialReg → VarType
  | tid | ntid | ctaid | nctaid => ⟨.u32, 4⟩
  | clusterid | nclusterid | clusterCtaid | clusterNctaid => ⟨.u32, 4⟩
  | isExplicitCluster => ⟨.pred, 1⟩
  | gridid | clock64 | globaltimer | currentGraphExec | perctamemoryoffset => ⟨.u64, 1⟩
  | pm64 _ => ⟨.u64, 1⟩
  | envreg _ => ⟨.b32, 1⟩
  | reservedSmemOffsetBegin | reservedSmemOffsetEnd | reservedSmemOffsetCap => ⟨.b32, 1⟩
  | reservedSmemOffset _ => ⟨.b32, 1⟩
  | _ => ⟨.u32, 1⟩

/-- The types a special register had in early versions of PTX. For old code a `mov` may
read the register, or a component of it, with one of these types, and gets the low bits
(10.1 to 10.4 and 10.10). No other special register has such a rule; `ptxas` agrees, and
an RTX 5090 gives the low bits (`scripts/probes/operands.sh`, `operands.ptx`). -/
def legacy : SpecialReg → List DataType
  | tid | ntid | ctaid | nctaid => [.u16]
  | gridid => [.u16, .u32]
  | _ => []

end SpecialReg

end PTX
