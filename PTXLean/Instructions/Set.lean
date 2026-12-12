module

public import PTXLean.Instructions.Mov
public import PTXLean.Instructions.Add
public import PTXLean.Instructions.Addc
public import PTXLean.Instructions.Subc
public import PTXLean.Instructions.Madc
public import PTXLean.Instructions.Sub
public import PTXLean.Instructions.SubFloat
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
public import PTXLean.Instructions.Neg
public import PTXLean.Instructions.NegFloat
public import PTXLean.Instructions.NegHalf
public import PTXLean.Instructions.MinInt
public import PTXLean.Instructions.MaxInt
public import PTXLean.Instructions.MinFloat
public import PTXLean.Instructions.MinHalf
public import PTXLean.Instructions.MaxFloat
public import PTXLean.Instructions.MaxHalf
public import PTXLean.Instructions.CopySign
public import PTXLean.Instructions.Popc
public import PTXLean.Instructions.Clz
public import PTXLean.Instructions.Bfind
public import PTXLean.Instructions.Brev
public import PTXLean.Instructions.Fns
public import PTXLean.Instructions.Bfe
public import PTXLean.Instructions.Bfi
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
public import PTXLean.Instructions.Stack
public import PTXLean.Instructions.Vadd
public import PTXLean.Instructions.Vmad
public import PTXLean.Instructions.Activemask
public import PTXLean.Instructions.Griddepcontrol
public import PTXLean.Instructions.AddFloat
public import PTXLean.Instructions.AddHalf
public import PTXLean.Instructions.SubHalf
public import PTXLean.Instructions.AddMixed
public import PTXLean.Instructions.SubMixed
public import PTXLean.Instructions.Ret
public import PTXLean.Instructions.Ld
public import PTXLean.Instructions.St
public import PTXLean.Instructions.Bra
public import PTXLean.Instructions.SetCompare
public import PTXLean.Instructions.Setp
public import PTXLean.Instructions.SetpHalf
public import PTXLean.Instructions.SetHalf
public import PTXLean.Instructions.Selp
public import PTXLean.Instructions.Slct
public import PTXLean.Instructions.Call
public import PTXLean.Instructions.Fma
public import PTXLean.Instructions.FmaHalf
public import PTXLean.Instructions.FmaMixed
public import PTXLean.Instructions.DivFloat
public import PTXLean.Instructions.Rcp
public import PTXLean.Instructions.RcpApproxFtzF64
public import PTXLean.Instructions.AbsFloat
public import PTXLean.Instructions.AbsHalf
public import PTXLean.Instructions.Sqrt
public import PTXLean.Instructions.Testp
public import PTXLean.Instructions.Rsqrt
public import PTXLean.Instructions.RsqrtApproxFtzF64
public import PTXLean.Instructions.Sin
public import PTXLean.Instructions.Cos
public import PTXLean.Instructions.Lg2
public import PTXLean.Instructions.Ex2
public import PTXLean.Instructions.Ex2Half
public import PTXLean.Instructions.Tanh
public import PTXLean.Instructions.TanhHalf
public import PTXLean.Instructions.Mul
public import PTXLean.Instructions.MulHalf
public import PTXLean.Instructions.MulMixed
public import PTXLean.Instructions.Shfl
public import PTXLean.Instructions.Prmt
public import PTXLean.Instructions.Vote
public import PTXLean.Instructions.Mma
public import PTXLean.Instructions.MmaFloat

/-!
# The instruction set

The instructions that are defined, put together: a decoded instruction is a form of one
of them, the decoder goes by the opcode, and the program of a form is the one its file
gives. This is what the core is given as its instruction set (`InstrSet`).

Integer `sub` (9.7.1.2), integer `mul` (9.7.1.3), integer `mad` (9.7.1.4), `clmad` (9.7.1.5, from the spec only), `mul24` (9.7.1.6), `mad24` (9.7.1.7), integer `div` (9.7.1.9), integer `rem` (9.7.1.10), integer `abs` (9.7.1.11), integer `neg` (9.7.1.12), integer `min` (9.7.1.13), integer `max` (9.7.1.14), `clz` (9.7.1.16), `fns` (9.7.1.18), `bfind` (9.7.1.17), `brev` (9.7.1.19), `bfe` (9.7.1.20), `bfi` (9.7.1.21), `bmsk` (9.7.1.23), `dp4a` (9.7.1.24), `dp2a` (9.7.1.25), `mad.cc` (9.7.2.5, `Madc.lean`), `testp` (9.7.3.1), `copysign` (9.7.3.2), floating-point `add` (9.7.3.3), floating-point `sub` (9.7.3.4), floating-point `mul` (9.7.3.5), `fma` (9.7.3.6), floating-point `mad` (9.7.3.7), floating-point `div` (9.7.3.8), floating-point `abs` (9.7.3.9), floating-point `neg` (9.7.3.10), half-precision `neg` (9.7.4.5), floating-point `min` (9.7.3.11), floating-point `max` (9.7.3.12), half-precision `min` (9.7.4.7), half-precision `max` (9.7.4.8), `rcp.approx.ftz.f64` (9.7.3.14, `RcpApproxFtzF64.lean`), `sqrt` (9.7.3.15), `rsqrt` (9.7.3.16), `rsqrt.approx.ftz.f64` (9.7.3.17, `RsqrtApproxFtzF64.lean`), `sin` (9.7.3.18), `cos` (9.7.3.19), `lg2` (9.7.3.20), `ex2` (9.7.3.21), `tanh` (9.7.3.22), half-precision `abs` (9.7.4.6), half-precision `tanh` (9.7.4.9), half-precision `ex2` (9.7.4.10), `set` (9.7.7.1, `SetCompare.lean`; its packed types from the spec only), half-precision `set` (9.7.8.1), half-precision `setp` (9.7.8.2), `selp` (9.7.7.3), `slct` (9.7.7.4), `and` (9.7.9.1), `or` (9.7.9.2), `xor` (9.7.9.3), `not` (9.7.9.4), `cnot` (9.7.9.5), `lop3` (9.7.9.6), `shf` (9.7.9.7), `shl` (9.7.9.8), `shr` (9.7.9.9), `prmt` (9.7.10.7), `isspacep` (9.7.10.22), `cvta` (9.7.10.23), `cvt.pack` (9.7.10.25), `vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax` (9.7.20.1.1, `Vadd.lean`, without the operand selectors, which are outside this version), `vmad` (9.7.20.1.3, without the negated operands and the operand selectors, which are outside this version), `nanosleep` (9.7.21.2) and `pmevent` (9.7.21.3) are defined in whole. The others so far are
pilots, defined in part: `mov`, integer `add`,
`add.cc` with `addc`, `sub.cc` with `subc`, `atom`, `bar.sync`, `ld`,
`st`, `ret`, `bra`, `setp`, `call`, `rcp`, `shfl.sync`, `mma.sync` with integer
and with half-precision elements (a file each), half-precision `mul`, mixed-precision `mul`
(9.7.5.4, from the spec only: one form of four),
and half-precision and mixed-precision `add`, which have the opcode of the integer one and
a file each, as floating-point `add` and `mul` have (two lines of the table each: `.f32x2`
is a form of its own, `addFloatPair` and `mulPair`; so has `fma`, whose `.f32x2` is `fmaPair` and whose half-precision types are `fmaHalf`, 9.7.4.4, defined but for `.oob`, and whose mixed-precision types are `fmaMixed`, 9.7.5.3, defined but for the packed types); floating-point `sub` has
the same two (`subFloat`, `subFloatPair`). Mixed-precision
`mul` (9.7.5.4, `MulMixed.lean`) claims a `mul` with three types or more, unless all of them
are alternate formats (9.7.6.3, not defined yet). A `mad` with `.cc` is `mad.cc`
(`Madc.claims`), unless it has
floating-point types and neither a mode nor an integer type. A `mad` with a
floating-point type and neither a mode nor an integer type is floating-point `mad`, which
has a file of its own (`MadFloat.claims`; `MadInt.claims` leaves it), and whose decoder
asks the version and the target: without a rounding modifier its forms are of `sm_1x` and
of PTX before 1.4. A `div` with a floating-point type and no integer type is
floating-point `div`, which has a file of its own. A
vector load and a vector
store are forms of their own (`ldVec`, `stVec`).
Another opcode of PTX (`Instructions.opcodes`, the reserved instruction keywords of the
spec) decodes as `unsupported`, and a word that is no opcode as `unknownOpcode`.

`shfl.sync` is executed by the threads its mask names together, and `mma.sync` by the
whole warp (`collective`); every other form by one thread.

A form names the type of its instruction as a feature, so the check of a module tests the
instruction against the target in force, and not only the registers it uses: `mov.f64`
between two `.b64` registers needs `.f64` to be available.

To add an instruction: a file of its own with `Form`, `decode`, `exec` and
`typed_of_decode` (`Instructions/Common.lean`), one line in the table of the decoder
(`entries`), and one case in each function of a form here.
-/

@[expose] public section

namespace PTX

namespace Instructions

/-- A decoded instruction. -/
inductive Form where
  | mov (f : Mov.Form)
  | add (f : Add.Form)
  | addFloat (f : AddFloat.Form)
  /-- `add.f32x2`: floating-point `add` of the packed type. -/
  | addFloatPair (f : AddFloat.Pair)
  | addHalf (f : AddHalf.Form)
  | addMixed (f : AddMixed.Form)
  | addMixedPacked (f : AddMixed.Packed)
  | addc (f : Addc.Form)
  | subc (f : Subc.Form)
  /-- `mad.cc` (9.7.2.5); `madc` (9.7.2.6) has the same form. -/
  | madc (f : Madc.Form)
  | subFloat (f : SubFloat.Form)
  /-- `sub.f32x2`: floating-point `sub` of the packed type. -/
  | subFloatPair (f : SubFloat.Pair)
  /-- Half-precision `sub` (9.7.4.2). -/
  | subHalf (f : SubHalf.Form)
  | subMixed (f : SubMixed.Form)
  | subMixedPacked (f : SubMixed.Packed)
  | sub (f : Sub.Form)
  | mulInt (f : MulInt.Form)
  | madInt (f : MadInt.Form)
  | clmad (f : Clmad.Form)
  | mul24 (f : Mul24.Form)
  | mad24 (f : Mad24.Form)
  | madFloat (f : MadFloat.Form)
  | sad (f : Sad.Form)
  | divInt (f : DivInt.Form)
  | remInt (f : RemInt.Form)
  | absInt (f : AbsInt.Form)
  | neg (f : Neg.Form)
  /-- Floating-point `neg` (9.7.3.10), which has the opcode of the integer one. -/
  | negFloat (f : NegFloat.Form)
  /-- Half-precision `neg` (9.7.4.5), which has the opcode too. -/
  | negHalf (f : NegHalf.Form)
  | minInt (f : MinInt.Form)
  | maxInt (f : MaxInt.Form)
  | minFloat (f : MinFloat.Form)
  | maxFloat (f : MaxFloat.Form)
  | minHalf (f : MinHalf.Form)
  | maxHalf (f : MaxHalf.Form)
  | popc (f : Popc.Form)
  | clz (f : Clz.Form)
  | bfind (f : Bfind.Form)
  | brev (f : Brev.Form)
  | fns (f : Fns.Form)
  | bfe (f : Bfe.Form)
  | bfi (f : Bfi.Form)
  | cvt (f : Cvt.Form)
  | isspacep (f : Isspacep.Form)
  | cvta (f : Cvta.Form)
  /-- `cvt` with a floating-point type (`.bf16`, `.f16`, `.f32`, `.f64`) among its two. -/
  | cvtFloat (f : Cvt.FloatForm)
  /-- `cvt.pack` (9.7.10.25): a file of its own. -/
  | cvtPack (f : CvtPack.Form)
  | szext (f : Szext.Form)
  | bmsk (f : Bmsk.Form)
  | dp4a (f : Dp4a.Form)
  | dp2a (f : Dp2a.Form)
  | copysign (f : CopySign.Form)
  | bar (f : Bar.Form)
  | barMore (f : Bar.More)
  | cp (f : CpAsync.Form)
  | mbar (f : Mbarrier.Form)
  | fence (f : Fence.Form)
  | trap (f : Trap.Form)
  | nanosleep (f : Nanosleep.Form)
  | pmevent (f : Pmevent.Form)
  /-- `exit` (9.7.14.7): moved out of `Trap.lean` by the unit of `trap`. -/
  | exit (f : Exit.Form)
  /-- `trace.mark` (9.7.21.6). -/
  | traceMark (f : TraceMark.Form)
  | discard (f : Discard.Form)
  | stack (f : Stack.Form)
  /-- `vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax` (9.7.20.1.1). -/
  | vadd (f : Vadd.Form)
  /-- `vmad` (9.7.20.1.3). -/
  | vmad (f : Vmad.Form)
  | activemask (f : Activemask.Form)
  | griddepcontrol (f : Griddepcontrol.Form)
  | atom (f : Atom.Form)
  | ld (f : Ld.Form)
  | ldVec (f : Ld.VecForm)
  /-- `ld.shared::cluster`: a scalar load from the shared memory of the cluster. -/
  | ldCluster (f : Ld.Form)
  | st (f : St.Form)
  | stVec (f : St.VecForm)
  /-- `st.shared::cluster`: a scalar store to the shared memory of the cluster. -/
  | stCluster (f : St.Form)
  | ret (f : Ret.Form)
  | bra (f : Bra.Form)
  /-- `set` (9.7.7.1), whose file is `SetCompare.lean`. -/
  | setCmp (f : SetCompare.Form)
  /-- `set` of a packed type (`.u16x2`, `.s16x2`, `.u8x4`, `.s8x4`). -/
  | setPacked (f : SetCompare.Packed)
  /-- Half-precision `set` (9.7.8.1). -/
  | setHalf (f : SetHalf.Form)
  | setp (f : Setp.Form)
  | setpHalf (f : SetpHalf.Form)
  | selp (f : Selp.Form)
  | slct (f : Slct.Form)
  | and (f : And.Form)
  | or (f : Or.Form)
  | xor (f : Xor.Form)
  | not (f : Not.Form)
  | cnot (f : Cnot.Form)
  | lop3 (f : Lop3.Form)
  | shf (f : Shf.Form)
  | shl (f : Shl.Form)
  | shr (f : Shr.Form)
  | call (f : Call.Form)
  | fma (f : Fma.Form)
  /-- `fma.f32x2`: `fma` of the packed type. -/
  | fmaPair (f : Fma.Pair)
  /-- `fma` of a half-precision type (9.7.4.4). -/
  | fmaHalf (f : FmaHalf.Form)
  /-- `fma` of mixed precision (9.7.5.3). -/
  | fmaMixed (f : FmaMixed.Form)
  | divFloat (f : DivFloat.Form)
  | rcp (f : Rcp.Form)
  /-- `rcp.approx.ftz.f64` (9.7.3.14), a section of its own. -/
  | rcpApproxF64 (f : RcpApproxFtzF64.Form)
  | absFloat (f : AbsFloat.Form)
  | absHalf (f : AbsHalf.Form)
  | sqrt (f : Sqrt.Form)
  | testp (f : Testp.Form)
  | rsqrt (f : Rsqrt.Form)
  /-- `rsqrt.approx.ftz.f64` (9.7.3.17), a section of its own. -/
  | rsqrtApproxF64 (f : RsqrtApproxFtzF64.Form)
  | sin (f : Sin.Form)
  | cos (f : Cos.Form)
  | lg2 (f : Lg2.Form)
  | ex2 (f : Ex2.Form)
  | ex2Half (f : Ex2Half.Form)
  | tanh (f : Tanh.Form)
  | tanhHalf (f : TanhHalf.Form)
  | mul (f : Mul.Form)
  | mulPair (f : Mul.Pair)
  | mulHalf (f : MulHalf.Form)
  | mulMixed (f : MulMixed.Form)
  | shfl (f : Shfl.Form)
  | shflOld (f : Shfl.Legacy)
  | prmt (f : Prmt.Form)
  | vote (f : Vote.Form)
  | mma (f : Mma.Form)
  | mmaFloat (f : MmaFloat.Form)
deriving DecidableEq, Repr

/-- The operands of a form can be read and written with its type. -/
def Form.typed : Form → Bool
  | .mov f => f.typed
  | .add f => f.typed
  | .addFloat f => f.typed
  | .addFloatPair f => f.typed
  | .addHalf f => f.typed
  | .addMixed f => f.typed
  | .addMixedPacked f => f.typed
  | .addc f => f.typed
  | .subc f => f.typed
  | .madc f => f.typed
  | .subFloat f => f.typed
  | .subFloatPair f => f.typed
  | .subHalf f => f.typed
  | .subMixed f => f.typed
  | .subMixedPacked f => f.typed
  | .sub f => f.typed
  | .mulInt f => f.typed
  | .madInt f => f.typed
  | .clmad f => f.typed
  | .mul24 f => f.typed
  | .mad24 f => f.typed
  | .madFloat f => f.typed
  | .sad f => f.typed
  | .divInt f => f.typed
  | .remInt f => f.typed
  | .absInt f => AbsInt.Form.typed f
  | .neg f => f.typed
  | .negFloat f => f.typed
  | .negHalf f => f.typed
  | .minInt f => f.typed
  | .maxInt f => f.typed
  | .minFloat f => f.typed
  | .maxFloat f => f.typed
  | .minHalf f => f.typed
  | .maxHalf f => f.typed
  | .popc f => f.typed
  | .clz f => f.typed
  | .bfind f => f.typed
  | .brev f => Brev.Form.typed f
  | .fns f => f.typed
  | .bfe f => f.typed
  | .bfi f => f.typed
  | .cvt f => f.typed
  | .isspacep f => f.typed
  | .cvta f => f.typed
  | .cvtFloat f => f.typed
  | .cvtPack f => f.typed
  | .szext f => f.typed
  | .bmsk f => f.typed
  | .dp4a f => f.typed
  | .dp2a f => f.typed
  | .copysign f => f.typed
  | .bar f => f.typed
  | .barMore f => f.typed
  | .cp f => f.typed
  | .mbar f => f.typed
  | .fence f => f.typed
  | .trap f => f.typed
  | .nanosleep f => f.typed
  | .pmevent f => f.typed
  | .exit f => f.typed
  | .traceMark f => f.typed
  | .discard f => f.typed
  | .stack f => f.typed
  | .vadd f => f.typed
  | .vmad f => f.typed
  | .activemask f => f.typed
  | .griddepcontrol f => f.typed
  | .atom f => f.typed
  | .ld f  => f.typed
  | .ldVec f => f.typed
  | .ldCluster f => f.typed
  | .st f  => f.typed
  | .stVec f => f.typed
  | .stCluster f => f.typed
  | .ret _ => true
  | .bra _ => true
  | .setCmp f => f.typed
  | .setPacked f => f.typed
  | .setHalf f => f.typed
  | .setp f => f.typed
  | .setpHalf f => f.typed
  | .selp f => f.typed
  | .slct f => f.typed
  | .and f => f.typed
  | .or f => f.typed
  | .xor f => f.typed
  | .not f => f.typed
  | .cnot f => f.typed
  | .lop3 f => f.typed
  | .shf f => f.typed
  | .shl f => f.typed
  | .shr f => f.typed
  | .call _ => true
  | .fma f => f.typed
  | .fmaPair f => f.typed
  | .fmaHalf f => f.typed
  | .fmaMixed f => f.typed
  | .divFloat f => f.typed
  | .rcp f => f.typed
  | .rcpApproxF64 f => f.typed
  | .absFloat f => f.typed
  | .absHalf f => f.typed
  | .sqrt f => f.typed
  | .testp f => f.typed
  | .rsqrt f => f.typed
  | .rsqrtApproxF64 f => f.typed
  | .sin f => f.typed
  | .cos f => f.typed
  | .lg2 f => f.typed
  | .ex2 f => f.typed
  | .ex2Half f => f.typed
  | .tanh f => f.typed
  | .tanhHalf f => f.typed
  | .mul f => f.typed
  | .mulPair f => f.typed
  | .mulHalf f => f.typed
  | .mulMixed f => f.typed
  | .shfl f => f.typed
  | .shflOld f => f.typed
  | .prmt f => f.typed
  | .vote f => f.typed
  | .mma f => f.typed
  | .mmaFloat f => f.typed

/-- One line of the decoder: which instructions it takes, how it decodes them, and that
what it accepts is well typed. An instruction file gives the last as its own
`typed_of_decode`, so the theorem about the whole decoder (`typed_of_decode` below) has no
case for an instruction and does not grow with the table. -/
structure Entry where
  claims : LInstr → Bool
  decode : Config → LInstr → Except DecodeError Form
  typed  : ∀ cfg i f, decode cfg i = .ok f → f.typed = true

namespace Entry

/-- The line of an instruction whose decoder asks for the configuration. -/
def ofCfg {α : Type} (claims : LInstr → Bool)
    (dec : Config → LInstr → Except DecodeError α) (ctor : α → Form)
    (h : ∀ {cfg : Config} {i : LInstr} {g : α}, dec cfg i = .ok g → (ctor g).typed = true) :
    Entry where
  claims := claims
  decode := fun cfg i => (dec cfg i).map ctor
  typed := by
    intro cfg i f hf
    cases hd : dec cfg i with
    | error e => rw [hd] at hf; cases hf
    | ok g => rw [hd] at hf; cases hf; exact h hd

/-- The line of an instruction whose decoder does not. -/
def of {α : Type} (claims : LInstr → Bool) (dec : LInstr → Except DecodeError α)
    (ctor : α → Form)
    (h : ∀ {i : LInstr} {g : α}, dec i = .ok g → (ctor g).typed = true) : Entry :=
  ofCfg claims (fun _ => dec) ctor h

end Entry

/-- `ld`: a scalar load, one from the shared memory of the cluster, or a vector load. -/
def decodeLd (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (Ld.decode cfg i).map fun
    | .inl f => if clusters i then .ldCluster f else .ld f
    | .inr f => .ldVec f

/-- `st`: the same three for a store. -/
def decodeSt (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (St.decode cfg i).map fun
    | .inl f => if clusters i then .stCluster f else .st f
    | .inr f => .stVec f

theorem typed_of_decodeLd {cfg : Config} {i : LInstr} {f : Form} (h : decodeLd cfg i = .ok f) :
    f.typed = true := by
  unfold decodeLd at h
  cases hl : Ld.decode cfg i with
  | error e => rw [hl] at h; cases h
  | ok g =>
    rw [hl] at h
    cases g with
    | inl g => cases h; split <;> exact Ld.typed_of_decode hl
    | inr g => cases h; exact Ld.typed_of_decode_vec hl

theorem typed_of_decodeSt {cfg : Config} {i : LInstr} {f : Form} (h : decodeSt cfg i = .ok f) :
    f.typed = true := by
  unfold decodeSt at h
  cases hs : St.decode cfg i with
  | error e => rw [hs] at h; cases h
  | ok g =>
    rw [hs] at h
    cases g with
    | inl g => cases h; split <;> exact St.typed_of_decode hs
    | inr g => cases h; exact St.typed_of_decode_vec hs

/-- **The table of the decoder**: one line for each instruction that is defined. The
decoder takes the first line that claims an instruction, so where two lines can claim the
same one, the narrower stands first: `add` with a floating-point type, and `add.cc`,
before integer `add`; `cvt.pack` (9.7.10.25, every `cvt` with `.pack`, `CvtPack.claims`)
before the other lines of `cvt`, though its section comes after theirs, and `cvt` with a
floating-point type of the first two lines of its syntax (`Cvt.claimsFloat`) before the other
`cvt`; `sub` with a floating-point type, and `sub.cc`, before integer `sub`; `fma.f32x2`, `fma` of a half-precision type (`FmaHalf.claims`) and `fma` of mixed precision (`FmaMixed.claims`) before the other `fma`; `rcp.approx.ftz.f64`, the instruction of 9.7.3.14, written with exactly the modifiers of its syntax (`RcpApproxFtzF64.claims`), before the other `rcp`; `rsqrt.approx.ftz.f64`, the instruction of 9.7.3.17, likewise (`RsqrtApproxFtzF64.claims`), before the other `rsqrt`; `set` that names a half-precision type (`SetHalf.claims`, 9.7.8.1) before the other `set`, and `setp` that names one (`SetpHalf.claims`, 9.7.8.2) before the other `setp`, though their sections come after those of 9.7.7. Integer `mul` claims no `mul` that
floating-point or half-precision `mul` claims (`MulInt.claims`), so its line can stand in
the place of its section, before theirs; integer `mad` and floating-point `mad` claim no
`mad` in common (`MadInt.claims`, `MadFloat.claims`), and stand in that order. Integer `div` claims no `div` that names a
floating-point type and no integer type (`DivInt.claims`), which is floating-point `div`;
the line of that claims exactly the others (`DivFloat.claims`). Integer `abs` claims no `abs` that names a floating-point type and
no integer type (`AbsInt.claims`); of those, floating-point `abs` claims the ones that name
`.f32` or `.f64` (`AbsFloat.claims`), and half-precision `abs` the others (`AbsHalf.claims`). Integer `neg` claims no `neg` that names a floating-point
type and no integer type (`Neg.claims`); floating-point `neg` claims those of them that name
`.f32` or `.f64` (`NegFloat.claims`), and half-precision `neg` those of the rest that name a
half-precision type (`NegHalf.claims`). `ex2` of 9.7.3.21 claims every `ex2` that names `.f32` or no half-precision type (`Ex2.claims`), and half-precision `ex2` the others (`Ex2Half.claims`). Integer `rem` claims every `rem` (`RemInt.claims`): chapter 9.7 has
no other.

The lines stand in the order of the sections of the spec, and the lines of one opcode
together. To add an instruction, add its line in the place its section has, and its case
in the functions below. -/
def entries : List Entry :=
  [ -- 9.7.1 to 9.7.6: arithmetic. With the opcode `add`: the floating-point ones and
    -- `add.cc` before integer `add`; with `sub`: the floating-point ones and `sub.cc` before
    -- integer `sub`. Integer `mul` leaves to the floating-point ones what they claim. With
    -- `min` and `max`: the integer one claims none that names a floating-point type and no
    -- integer one, and the floating-point one (`.f32`, `.f64`) none that names an integer type.
    .of (fun i => i.opcode == "add" && AddFloat.claims i) AddFloat.decode .addFloat
      (fun h => AddFloat.typed_of_decode h),
    .of (fun i => i.opcode == "add" && AddFloat.claimsPair i) AddFloat.decodePair .addFloatPair
      (fun h => AddFloat.typed_of_decodePair h),
    .of (fun i => i.opcode == "add" && AddHalf.claims i) AddHalf.decode .addHalf
      (fun h => AddHalf.typed_of_decode h),
    .of (fun i => i.opcode == "add" && AddMixed.claims i) AddMixed.decode .addMixed
      (fun h => AddMixed.typed_of_decode h),
    .of (fun i => i.opcode == "add" && AddMixed.claimsPacked i) AddMixed.decodePacked
      .addMixedPacked (fun h => AddMixed.typed_of_decodePacked h),
    .of (fun i => i.opcode == "add" && Addc.claims i) Addc.decode .addc
      (fun h => Addc.typed_of_decode h),
    .of (·.opcode == "add") Add.decode .add (fun h => Add.typed_of_decode h),
    .of (fun i => i.opcode == "sub" && SubFloat.claims i) SubFloat.decode .subFloat
      (fun h => SubFloat.typed_of_decode h),
    .of (fun i => i.opcode == "sub" && SubFloat.claimsPair i) SubFloat.decodePair .subFloatPair
      (fun h => SubFloat.typed_of_decodePair h),
    .of (fun i => i.opcode == "sub" && SubHalf.claims i) SubHalf.decode .subHalf
      (fun h => SubHalf.typed_of_decode h),
    .of (fun i => i.opcode == "sub" && SubMixed.claims i) SubMixed.decode .subMixed
      (fun h => SubMixed.typed_of_decode h),
    .of (fun i => i.opcode == "sub" && SubMixed.claimsPacked i) SubMixed.decodePacked
      .subMixedPacked (fun h => SubMixed.typed_of_decodePacked h),
    .of Subc.claims Subc.decode .subc (fun h => Subc.typed_of_decode h),
    .of Sub.claims Sub.decode .sub (fun h => Sub.typed_of_decode h),
    .of MulInt.claims MulInt.decode .mulInt (fun h => MulInt.typed_of_decode h),
    .of MadInt.claims MadInt.decode .madInt (fun h => MadInt.typed_of_decode h),
    .ofCfg MadFloat.claims MadFloat.decode .madFloat (fun h => MadFloat.typed_of_decode h),
    .of (·.opcode == "clmad") Clmad.decode .clmad (fun h => Clmad.typed_of_decode h),
    .of (·.opcode == "mul24") Mul24.decode .mul24 (fun h => Mul24.typed_of_decode h),
    .of (·.opcode == "mad24") Mad24.decode .mad24 (fun h => Mad24.typed_of_decode h),
    .of (·.opcode == "sad") Sad.decode .sad (fun h => Sad.typed_of_decode h),
    .of DivInt.claims DivInt.decode .divInt (fun h => DivInt.typed_of_decode h),
    .of RemInt.claims RemInt.decode .remInt (fun h => RemInt.typed_of_decode h),
    .of AbsInt.claims AbsInt.decode .absInt (fun h => AbsInt.typed_of_decode h),
    .of Neg.claims Neg.decode .neg (fun h => Neg.typed_of_decode h),
    .of NegFloat.claims NegFloat.decode .negFloat (fun h => NegFloat.typed_of_decode h),
    .of NegHalf.claims NegHalf.decode .negHalf (fun h => NegHalf.typed_of_decode h),
    .of MinInt.claims MinInt.decode .minInt (fun h => MinInt.typed_of_decode h),
    .of MaxInt.claims MaxInt.decode .maxInt (fun h => MaxInt.typed_of_decode h),
    .of MinFloat.claims MinFloat.decode .minFloat (fun h => MinFloat.typed_of_decode h),
    .of MaxFloat.claims MaxFloat.decode .maxFloat (fun h => MaxFloat.typed_of_decode h),
    .of MinHalf.claims MinHalf.decode .minHalf (fun h => MinHalf.typed_of_decode h),
    .of MaxHalf.claims MaxHalf.decode .maxHalf (fun h => MaxHalf.typed_of_decode h),
    .of (·.opcode == "popc") Popc.decode .popc (fun h => Popc.typed_of_decode h),
    .of (·.opcode == "clz") Clz.decode .clz (fun h => Clz.typed_of_decode h),
    .of (·.opcode == "bfind") Bfind.decode .bfind (fun h => Bfind.typed_of_decode h),
    .of (·.opcode == "brev") Brev.decode .brev (fun h => Brev.typed_of_decode h),
    .of (·.opcode == "fns") Fns.decode .fns (fun h => Fns.typed_of_decode h),
    .of (·.opcode == "bfe") Bfe.decode .bfe (fun h => Bfe.typed_of_decode h),
    .of (·.opcode == "bfi") Bfi.decode .bfi (fun h => Bfi.typed_of_decode h),
    .of (·.opcode == "szext") Szext.decode .szext (fun h => Szext.typed_of_decode h),
    .of (·.opcode == "bmsk") Bmsk.decode .bmsk (fun h => Bmsk.typed_of_decode h),
    .of (·.opcode == "dp4a") Dp4a.decode .dp4a (fun h => Dp4a.typed_of_decode h),
    .of (·.opcode == "dp2a") Dp2a.decode .dp2a (fun h => Dp2a.typed_of_decode h),
    .of (·.opcode == "addc") Addc.decode .addc (fun h => Addc.typed_of_decode h),
    .of Madc.claims Madc.decode .madc (fun h => Madc.typed_of_decode h),
    .of (·.opcode == "testp") Testp.decode .testp (fun h => Testp.typed_of_decode h),
    .of CopySign.claims CopySign.decode .copysign (fun h => CopySign.typed_of_decode h),
    .of (fun i => i.opcode == "mul" && Mul.claimsScalar i) Mul.decode .mul
      (fun h => Mul.typed_of_decode h),
    .of (fun i => i.opcode == "mul" && Mul.claimsPair i) Mul.decodePair .mulPair
      (fun h => Mul.typed_of_decodePair h),
    .of (fun i => i.opcode == "mul" && MulHalf.claims i) MulHalf.decode .mulHalf
      (fun h => MulHalf.typed_of_decode h),
    .of MulMixed.claims MulMixed.decode .mulMixed (fun h => MulMixed.typed_of_decode h),
    .of (fun i => i.opcode == "fma" && Fma.claimsPair i) Fma.decodePair .fmaPair
      (fun h => Fma.typed_of_decodePair h),
    .of (fun i => i.opcode == "fma" && FmaHalf.claims i) FmaHalf.decode .fmaHalf
      (fun h => FmaHalf.typed_of_decode h),
    .of (fun i => i.opcode == "fma" && FmaMixed.claims i) FmaMixed.decode .fmaMixed
      (fun h => FmaMixed.typed_of_decode h),
    .of (·.opcode == "fma") Fma.decode .fma (fun h => Fma.typed_of_decode h),
    .of DivFloat.claims DivFloat.decode .divFloat (fun h => DivFloat.typed_of_decode h),
    .of AbsFloat.claims AbsFloat.decode .absFloat (fun h => AbsFloat.typed_of_decode h),
    .of AbsHalf.claims AbsHalf.decode .absHalf (fun h => AbsHalf.typed_of_decode h),
    -- With `rcp`: the spelling of 9.7.3.14, `rcp.approx.ftz.f64`, before the others.
    .of RcpApproxFtzF64.claims RcpApproxFtzF64.decode .rcpApproxF64
      (fun h => RcpApproxFtzF64.typed_of_decode h),
    .of (·.opcode == "rcp") Rcp.decode .rcp (fun h => Rcp.typed_of_decode h),
    .of (·.opcode == "sqrt") Sqrt.decode .sqrt (fun h => Sqrt.typed_of_decode h),
    -- With `rsqrt`: the spelling of 9.7.3.17, `rsqrt.approx.ftz.f64`, before the others.
    .of RsqrtApproxFtzF64.claims RsqrtApproxFtzF64.decode .rsqrtApproxF64
      (fun h => RsqrtApproxFtzF64.typed_of_decode h),
    .of (·.opcode == "rsqrt") Rsqrt.decode .rsqrt (fun h => Rsqrt.typed_of_decode h),
    .of (·.opcode == "sin") Sin.decode .sin (fun h => Sin.typed_of_decode h),
    .of (·.opcode == "cos") Cos.decode .cos (fun h => Cos.typed_of_decode h),
    .of (·.opcode == "lg2") Lg2.decode .lg2 (fun h => Lg2.typed_of_decode h),
    .of Ex2.claims Ex2.decode .ex2 (fun h => Ex2.typed_of_decode h),
    .of Ex2Half.claims Ex2Half.decode .ex2Half (fun h => Ex2Half.typed_of_decode h),
    .of Tanh.claims Tanh.decode .tanh (fun h => Tanh.typed_of_decode h),
    .of TanhHalf.claims TanhHalf.decode .tanhHalf (fun h => TanhHalf.typed_of_decode h),
    -- 9.7.7 and 9.7.8: comparison and selection. With `set`: the packed types, then the
    -- half-precision types (9.7.8.1), before the others; with `setp`: the half-precision types (9.7.8.2) before the others.
    .of SetCompare.claimsPacked SetCompare.decodePacked .setPacked
      (fun h => SetCompare.typed_of_decodePacked h),
    .of SetHalf.claims SetHalf.decode .setHalf (fun h => SetHalf.typed_of_decode h),
    .of (·.opcode == "set") SetCompare.decode .setCmp (fun h => SetCompare.typed_of_decode h),
    .of SetpHalf.claims SetpHalf.decode .setpHalf (fun h => SetpHalf.typed_of_decode h),
    .of (·.opcode == "setp") Setp.decode .setp (fun h => Setp.typed_of_decode h),
    .of (·.opcode == "selp") Selp.decode .selp (fun h => Selp.typed_of_decode h),
    .of (·.opcode == "slct") Slct.decode .slct (fun h => Slct.typed_of_decode h),
    -- 9.7.9: logic and shift.
    .of (·.opcode == "and") And.decode .and (fun h => And.typed_of_decode h),
    .of (·.opcode == "or") Or.decode .or (fun h => Or.typed_of_decode h),
    .of (·.opcode == "xor") Xor.decode .xor (fun h => Xor.typed_of_decode h),
    .of (·.opcode == "not") Not.decode .not (fun h => Not.typed_of_decode h),
    .of (·.opcode == "cnot") Cnot.decode .cnot (fun h => Cnot.typed_of_decode h),
    .of (·.opcode == "lop3") Lop3.decode .lop3 (fun h => Lop3.typed_of_decode h),
    .of (·.opcode == "shf") Shf.decode .shf (fun h => Shf.typed_of_decode h),
    .of (·.opcode == "shl") Shl.decode .shl (fun h => Shl.typed_of_decode h),
    .of (·.opcode == "shr") Shr.decode .shr (fun h => Shr.typed_of_decode h),
    -- 9.7.10: data movement and conversion.
    .ofCfg (·.opcode == "mov") Mov.decode .mov (fun h => Mov.typed_of_decode h),
    .of Shfl.claimsLegacy Shfl.decodeLegacy .shflOld (fun h => Shfl.typed_of_decodeLegacy h),
    .of (·.opcode == "shfl") Shfl.decode .shfl (fun h => Shfl.typed_of_decode h),
    .of (·.opcode == "prmt") Prmt.decode .prmt (fun h => Prmt.typed_of_decode h),
    ⟨(·.opcode == "ld"), decodeLd, fun _ _ _ h => typed_of_decodeLd h⟩,
    ⟨(·.opcode == "st"), decodeSt, fun _ _ _ h => typed_of_decodeSt h⟩,
    .ofCfg (·.opcode == "discard") Discard.decode .discard
      (fun h => Discard.typed_of_decode h),
    .ofCfg (·.opcode == "isspacep") Isspacep.decode .isspacep
      (fun h => Isspacep.typed_of_decode h),
    .ofCfg (·.opcode == "cvta") Cvta.decode .cvta (fun h => Cvta.typed_of_decode h),
    .of CvtPack.claims CvtPack.decode .cvtPack (fun h => CvtPack.typed_of_decode h),
    .of (fun i => i.opcode == "cvt" && Cvt.claimsFloat i) Cvt.decodeFloat .cvtFloat
      (fun h => Cvt.typed_of_decodeFloat h),
    .of (·.opcode == "cvt") Cvt.decode .cvt (fun h => Cvt.typed_of_decode h),
    .ofCfg CpAsync.claims CpAsync.decode .cp (fun h => CpAsync.typed_of_decode h),
    -- 9.7.14: control flow.
    .of (·.opcode == "bra") Bra.decode .bra (fun _ => rfl),
    .of (·.opcode == "call") Call.decode .call (fun _ => rfl),
    .of (·.opcode == "ret") Ret.decode .ret (fun _ => rfl),
    .of Exit.claims Exit.decode .exit (fun _ => rfl),
    -- 9.7.15: synchronization and communication.
    .ofCfg (fun i => Bar.claims i && !Bar.more i) Bar.decode .bar
      (fun h => Bar.typed_of_decode h),
    .ofCfg Bar.more Bar.decodeMore .barMore (fun h => Bar.typed_of_decodeMore h),
    .of Fence.claims Fence.decode .fence (fun h => Fence.typed_of_decode h),
    .ofCfg (·.opcode == "atom") Atom.decode .atom (fun h => Atom.typed_of_decode h),
    .of (·.opcode == "vote") Vote.decode .vote (fun h => Vote.typed_of_decode h),
    .of (·.opcode == "activemask") Activemask.decode .activemask
      (fun h => Activemask.typed_of_decode h),
    .of (·.opcode == "griddepcontrol") Griddepcontrol.decode .griddepcontrol
      (fun h => Griddepcontrol.typed_of_decode h),
    .ofCfg Mbarrier.claims Mbarrier.decode .mbar (fun h => Mbarrier.typed_of_decode h),
    -- 9.7.16: matrix multiply-accumulate.
    .of (fun i => i.opcode == "mma" && MmaFloat.claims i) MmaFloat.decode .mmaFloat
      (fun h => MmaFloat.typed_of_decode h),
    .of (·.opcode == "mma") Mma.decode .mma (fun h => Mma.typed_of_decode h),
    -- 9.7.19, 9.7.20 and 9.7.21: the stack, the video instructions, `nanosleep`, `pmevent`,
    -- `trap` and `trace.mark`.
    .ofCfg Stack.claims Stack.decode .stack (fun h => Stack.typed_of_decode h),
    .of Vadd.claims Vadd.decode .vadd (fun h => Vadd.typed_of_decode h),
    .of Vmad.claims Vmad.decode .vmad (fun h => Vmad.typed_of_decode h),
    .of (·.opcode == "nanosleep") Nanosleep.decode .nanosleep
      (fun h => Nanosleep.typed_of_decode h),
    .of (·.opcode == "pmevent") Pmevent.decode .pmevent (fun h => Pmevent.typed_of_decode h),
    .of Trap.claims Trap.decode .trap (fun _ => rfl),
    .of TraceMark.claims TraceMark.decode .traceMark (fun h => TraceMark.typed_of_decode h) ]

/-- The decoder: the first line of the table that claims the instruction decodes it.
An instruction no line claims is valid PTX that is not defined yet if its opcode is one
of PTX, and otherwise not an instruction. -/
def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  match entries.find? (·.claims i) with
  | some e => e.decode cfg i
  | none =>
    if opcodes.contains i.opcode then unsupported (i.opcode ++ ": not defined yet")
    else .error (.unknownOpcode i.opcode)

/-- What the decoder accepts is well typed: the program of a decoded form does not stop
because an operand does not fit (`Sem.read_ne_unsupported`, `Sem.write_ne_unsupported`).
Each line of the table brings its own proof. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true := by
  unfold decode at h
  split at h
  · next e _ => exact e.typed cfg i f h
  · split at h <;> cases h

/-- What a form needs to be available. -/
def features : Form → List Feature
  | .mov f => Mov.features f
  | .add f => Add.features f
  | .addFloat f => AddFloat.features f
  | .addFloatPair f => AddFloat.pairFeatures f
  | .addHalf f => AddHalf.features f
  | .addMixed f => AddMixed.features f
  | .addMixedPacked f => AddMixed.packedFeatures f
  | .addc f => Addc.features f
  | .subc f => Subc.features f
  | .madc f => Madc.features f
  | .subFloat f => SubFloat.features f
  | .subFloatPair f => SubFloat.pairFeatures f
  | .subHalf f => SubHalf.features f
  | .subMixed f => SubMixed.features f
  | .subMixedPacked f => SubMixed.packedFeatures f
  | .sub f => Sub.features f
  | .mulInt f => MulInt.features f
  | .madInt f => MadInt.features f
  | .clmad f => Clmad.features f
  | .mul24 f => Mul24.features f
  | .mad24 f => Mad24.features f
  | .sad f => Sad.features f
  | .madFloat f => MadFloat.features f
  | .divInt f => DivInt.features f
  | .remInt f => RemInt.features f
  | .absInt f => AbsInt.features f
  | .neg f => Neg.features f
  | .negFloat f => NegFloat.features f
  | .negHalf f => NegHalf.features f
  | .minInt f => MinInt.features f
  | .maxInt f => MaxInt.features f
  | .minFloat f => MinFloat.features f
  | .maxFloat f => MaxFloat.features f
  | .minHalf f => MinHalf.features f
  | .maxHalf f => MaxHalf.features f
  | .popc f => Popc.features f
  | .clz f => Clz.features f
  | .bfind f => Bfind.features f
  | .brev f => Brev.features f
  | .fns f => Fns.features f
  | .bfe f => Bfe.features f
  | .bfi f => Bfi.features f
  | .cvt f => Cvt.features f
  | .isspacep f => Isspacep.features f
  | .cvta f => Cvta.features f
  | .cvtFloat f => Cvt.featuresFloat f
  | .cvtPack f => CvtPack.features f
  | .szext f => Szext.features f
  | .bmsk f => Bmsk.features f
  | .dp4a f => Dp4a.features f
  | .dp2a f => Dp2a.features f
  | .copysign f => CopySign.features f
  | .bar f => Bar.features f
  | .barMore f => Bar.featuresMore f
  | .cp f => CpAsync.features f
  | .mbar f => Mbarrier.features f
  | .fence f => Fence.features f
  | .trap f => Trap.features f
  | .nanosleep f => Nanosleep.features f
  | .pmevent f => Pmevent.features f
  | .exit f => Exit.features f
  | .traceMark f => TraceMark.features f
  | .discard f => Discard.features f
  | .stack f => Stack.features f
  | .vadd f => Vadd.features f
  | .vmad f => Vmad.features f
  | .activemask f => Activemask.features f
  | .griddepcontrol f => Griddepcontrol.features f
  | .atom f => Atom.features f
  | .ld f  => Ld.features f
  | .ldVec f => Ld.featuresVec f
  | .ldCluster f => Ld.features f
  | .st f  => St.features f
  | .stVec f => St.featuresVec f
  | .stCluster f => St.features f
  | .ret f => Ret.features f
  | .bra f => Bra.features f
  | .setCmp f => SetCompare.features f
  | .setPacked f => SetCompare.packedFeatures f
  | .setHalf f => SetHalf.features f
  | .setp f => Setp.features f
  | .setpHalf f => SetpHalf.features f
  | .selp f => Selp.features f
  | .slct f => Slct.features f
  | .and f => And.features f
  | .or f => Or.features f
  | .xor f => Xor.features f
  | .not f => Not.features f
  | .cnot f => Cnot.features f
  | .lop3 f => Lop3.features f
  | .shf f => Shf.features f
  | .shl f => Shl.features f
  | .shr f => Shr.features f
  | .call f => Call.features f
  | .fma f => Fma.features f
  | .fmaPair f => Fma.pairFeatures f
  | .fmaHalf f => FmaHalf.features f
  | .fmaMixed f => FmaMixed.features f
  | .divFloat f => DivFloat.features f
  | .rcp f => Rcp.features f
  | .rcpApproxF64 f => RcpApproxFtzF64.features f
  | .absFloat f => AbsFloat.features f
  | .absHalf f => AbsHalf.features f
  | .sqrt f => Sqrt.features f
  | .testp f => Testp.features f
  | .rsqrt f => Rsqrt.features f
  | .rsqrtApproxF64 f => RsqrtApproxFtzF64.features f
  | .sin f => Sin.features f
  | .cos f => Cos.features f
  | .lg2 f => Lg2.features f
  | .ex2 f => Ex2.features f
  | .ex2Half f => Ex2Half.features f
  | .tanh f => Tanh.features f
  | .tanhHalf f => TanhHalf.features f
  | .mul f => Mul.features f
  | .mulPair f => Mul.pairFeatures f
  | .mulHalf f => MulHalf.features f
  | .mulMixed f => MulMixed.features f
  | .shfl f => Shfl.features f
  | .shflOld f => Shfl.featuresLegacy f
  | .prmt f => Prmt.features f
  | .vote f => Vote.features f
  | .mma f => Mma.features f
  | .mmaFloat f => MmaFloat.features f

/-- The static half. -/
def decoder : Decoder Form := { decode, features }

def exec : Form → Prog Eff Control
  | .mov f => Mov.exec f
  | .add f => Add.exec f
  | .addFloat f => AddFloat.exec f
  | .addFloatPair f => AddFloat.execPair f
  | .addHalf f => AddHalf.exec f
  | .addMixed f => AddMixed.exec f
  | .addMixedPacked f => AddMixed.execPacked f
  | .addc f => Addc.exec f
  | .subc f => Subc.exec f
  | .madc f => Madc.exec f
  | .subFloat f => SubFloat.exec f
  | .subFloatPair f => SubFloat.execPair f
  | .subHalf f => SubHalf.exec f
  | .subMixed f => SubMixed.exec f
  | .subMixedPacked f => SubMixed.execPacked f
  | .sub f => Sub.exec f
  | .mulInt f => MulInt.exec f
  | .madInt f => MadInt.exec f
  | .clmad f => Clmad.exec f
  | .mul24 f => Mul24.exec f
  | .mad24 f => Mad24.exec f
  | .sad f => Sad.exec f
  | .madFloat f => MadFloat.exec f
  | .divInt f => DivInt.exec f
  | .remInt f => RemInt.exec f
  | .absInt f => AbsInt.exec f
  | .neg f => Neg.exec f
  | .negFloat f => NegFloat.exec f
  | .negHalf f => NegHalf.exec f
  | .minInt f => MinInt.exec f
  | .maxInt f => MaxInt.exec f
  | .minFloat f => MinFloat.exec f
  | .maxFloat f => MaxFloat.exec f
  | .minHalf f => MinHalf.exec f
  | .maxHalf f => MaxHalf.exec f
  | .popc f => Popc.exec f
  | .clz f => Clz.exec f
  | .bfind f => Bfind.exec f
  | .brev f => Brev.exec f
  | .fns f => Fns.exec f
  | .bfe f => Bfe.exec f
  | .bfi f => Bfi.exec f
  | .cvt f => Cvt.exec f
  | .isspacep f => Isspacep.exec f
  | .cvta f => Cvta.exec f
  | .cvtFloat f => Cvt.execFloat f
  | .cvtPack f => CvtPack.exec f
  | .szext f => Szext.exec f
  | .bmsk f => Bmsk.exec f
  | .dp4a f => Dp4a.exec f
  | .dp2a f => Dp2a.exec f
  | .copysign f => CopySign.exec f
  | .bar f => Bar.exec f
  | .barMore f => Bar.execMore f
  | .cp f => CpAsync.exec f
  | .mbar f => Mbarrier.exec f
  | .fence f => Fence.exec f
  | .trap f => Trap.exec f
  | .nanosleep f => Nanosleep.exec f
  | .pmevent f => Pmevent.exec f
  | .exit f => Exit.exec f
  | .traceMark f => TraceMark.exec f
  | .discard f => Discard.exec f
  | .stack f => Stack.exec f
  | .vadd f => Vadd.exec f
  | .vmad f => Vmad.exec f
  | .activemask f => Activemask.exec f
  | .griddepcontrol f => Griddepcontrol.exec f
  | .atom f => Atom.exec f
  | .ld f  => Ld.exec f
  | .ldVec f => Ld.execVec f
  | .ldCluster f => Ld.execCluster f
  | .st f  => St.exec f
  | .stVec f => St.execVec f
  | .stCluster f => St.execCluster f
  | .ret f => Ret.exec f
  | .bra f => Bra.exec f
  | .setCmp f => SetCompare.exec f
  | .setPacked f => SetCompare.execPacked f
  | .setHalf f => SetHalf.exec f
  | .setp f => Setp.exec f
  | .setpHalf f => SetpHalf.exec f
  | .selp f => Selp.exec f
  | .slct f => Slct.exec f
  | .and f => And.exec f
  | .or f => Or.exec f
  | .xor f => Xor.exec f
  | .not f => Not.exec f
  | .cnot f => Cnot.exec f
  | .lop3 f => Lop3.exec f
  | .shf f => Shf.exec f
  | .shl f => Shl.exec f
  | .shr f => Shr.exec f
  | .call f => Call.exec f
  | .fma f => Fma.exec f
  | .fmaPair f => Fma.execPair f
  | .fmaHalf f => FmaHalf.exec f
  | .fmaMixed f => FmaMixed.exec f
  | .divFloat f => DivFloat.exec f
  | .rcp f => Rcp.exec f
  | .rcpApproxF64 f => RcpApproxFtzF64.exec f
  | .absFloat f => AbsFloat.exec f
  | .absHalf f => AbsHalf.exec f
  | .sqrt f => Sqrt.exec f
  | .testp f => Testp.exec f
  | .rsqrt f => Rsqrt.exec f
  | .rsqrtApproxF64 f => RsqrtApproxFtzF64.exec f
  | .sin f => Sin.exec f
  | .cos f => Cos.exec f
  | .lg2 f => Lg2.exec f
  | .ex2 f => Ex2.exec f
  | .ex2Half f => Ex2Half.exec f
  | .tanh f => Tanh.exec f
  | .tanhHalf f => TanhHalf.exec f
  | .mul f => Mul.exec f
  | .mulPair f => Mul.execPair f
  | .mulHalf f => MulHalf.exec f
  | .mulMixed f => MulMixed.exec f
  | .shfl f => Shfl.exec f
  | .shflOld f => Shfl.execLegacy f
  | .prmt f => Prmt.exec f
  | .vote f => Vote.exec f
  | .mma f => Mma.exec f
  | .mmaFloat f => MmaFloat.exec f

/-- The forms that threads execute together, with what each thread offers and does
(`Semantics.collective`): `shfl.sync` by the threads its mask names, `mma.sync` by the
whole warp at one place. -/
def collective : Form → Option Collective
  | .shfl f => some (Shfl.collective f)
  | .vote f => Vote.collective? f
  | .mma f  => some (Mma.collective f)
  | .mmaFloat f => some (MmaFloat.collective f)
  | _       => none

/-- The forms a thread waits at (`Semantics.waits`): the barriers. -/
def waits : Form → Bool
  | .bar _     => true
  | .barMore f => f.waits
  | _          => false

/-- The forms that record an arrival at a barrier of a CTA (`Step.Orderly`): `bar.sync`,
`bar.arrive` and `bar.red`. -/
def arrives : Form → Bool
  | .bar _     => true
  | .barMore f => f.arrives
  | _          => false

def semantics : Semantics Form := { exec, collective, waits }

/-- The instruction set. -/
def set : InstrSet Form := { decoder, semantics }

/-- The form has a part in multiply-add fusion: a `mul` without a rounding modifier,
floating-point or half-precision, which leaves its exact product for a later addition, or
an `add` or a `sub` without one, which may use such a product (`Instructions/Floats.lean`). -/
def Form.unrounded : Form → Bool
  | .mul f      => !f.rounded && !f.sat
  | .mulPair f  => !f.rounded
  | .mulHalf f  => !f.rounded && !f.sat
  | .addFloat f => !f.rounded
  | .addFloatPair f => !f.rounded
  | .subFloat f => !f.rounded
  | .subFloatPair f => !f.rounded
  | .addHalf f  => !f.rounded
  | .subHalf f  => !f.rounded
  | .addMixed f => !f.rounded
  | .addMixedPacked f => !f.rounded
  | .subMixed f => !f.rounded
  | .subMixedPacked f => !f.rounded
  | _           => false

/-- **Every floating-point instruction of the module names its rounding mode.** In such a
module nothing is fused: no instruction leaves an exact product and none asks for the
assembler's choice, so the launch's choices do not matter. This is what `nvcc --fmad=false`
emits, and what a program written with `.rn` everywhere is. -/
def explicitRounding (m : LModule Form) : Bool :=
  m.funcs.all fun f => (f.body.getD []).all fun st => !st.form.unrounded

end Instructions

end PTX
