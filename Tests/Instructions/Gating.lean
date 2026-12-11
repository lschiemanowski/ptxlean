module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Gating: which instruction is there under which version and target

The check of a module with the feature table of the instruction library
(`Instructions.checkModule`, `PTXLean/Instructions/Features.lean`), on kernels of one
instruction, under twelve PTX versions and six targets. It is a part of the grid on which
the check was compared with `ptxas` (`scripts/probes/gating.py`, under the same names:
eighteen versions and nine targets, 23814 cases, all in agreement but the four noted
there; `gating.py --model` repeats the comparison on all of them).

Each example gives, for the versions 6.3, 6.4, 7.0, 7.5, 7.6, 7.8, 8.0, 8.1, 8.3, 8.6, 8.8
and 9.2 in this order, a number whose six binary digits say whether the module is valid
for the targets `sm_75`, `sm_80`, `sm_90`, `sm_100`, `sm_120` and `sm_120f`, the first
digit for `sm_75`.

The versions before 7.0 are outside what the model is for; they are here because `vote`
and `shfl` without `.sync` were removed with 6.4, and the only way to see the forms
accepted by the assembler at hand is with 6.3.
-/

namespace PTX.Tests.Instructions.Gating

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

def regs : List Stmt :=
  [reg u32 "%r", reg u32 "%r2", reg s32 "%s", reg u64 "%d", reg b16 "%bh", reg b32 "%br",
   reg f16 "%fh", reg f32 "%f", reg pred "%p", reg pred "%p2", reg b64 "%bd"]

/-- The kernel of the probes around one instruction, for a version and a target; with `q`
it also has a `.b128` register `%q`. -/
def moduleAt (version : Version) (arch : Arch) (i : Stmt) (q : Bool) : Module :=
  { version, target := { arch }, addressSize := some .a64,
    items := [.var { var .global b8 "g" [some 64] with align := some 16 },
              .var { var .shared b8 "s" [some 64] with align := some 16 },
              .func { kind := .entry, name := "k", params := [par u32 "n"],
                      body := some (regs ++ (if q then [reg b128 "%q"] else []) ++ [i, ret]) }] }

/-- The module is valid: it links, decodes, and every feature it uses is there. -/
def validAt (version : Version) (arch : Arch) (i : Stmt) (q : Bool := false) : Bool :=
  (PTX.Instructions.checkModule (moduleAt version arch i q)).toOption.isSome

def versions : List Version :=
  [⟨6, 3⟩, ⟨6, 4⟩, ⟨7, 0⟩, ⟨7, 5⟩, ⟨7, 6⟩, ⟨7, 8⟩, ⟨8, 0⟩, ⟨8, 1⟩, ⟨8, 3⟩, ⟨8, 6⟩, ⟨8, 8⟩, ⟨9, 2⟩]

def targets : List Arch :=
  [⟨75, .base⟩, ⟨80, .base⟩, ⟨90, .base⟩, ⟨100, .base⟩, ⟨120, .base⟩, ⟨120, .f⟩]

/-- For each version, the targets the module is valid for, as a number in binary. -/
def rows (i : Stmt) (q : Bool := false) : List Nat :=
  versions.map fun v => targets.foldl (fun n a => 2 * n + (validAt v a i q).toNat) 0

/-! ### The feature table lists what the instruction files name -/

open PTX.Instructions in
example : ([Szext.feature, Shf.feature, Vote.feature, Vote.removedFeature, Vote.ballotFeature, Shfl.feature,
      Shfl.removedFeature,
      Bar.feature, Bar.countFeature, Bar.barrierFeature, Bar.ctaFeature, CpAsync.feature,
      CpAsync.ctaFeature, Atom.feature, Atom.wideFeature, Atom.scopeFeature, Atom.semFeature,
      Add.satU32Feature, Addc.wideFeature, Subc.wideFeature, Madc.feature, Madc.wideFeature, AddFloat.directedFeature,
      AddFloat.pairFeature, SubFloat.directedFeature, SubFloat.pairFeature, Fma.pairFeature,
      MadFloat.roundedFeature,
      MinMaxFloat.nanFeature .min, MinMaxFloat.xorsignFeature .min, MinMaxFloat.threeFeature .min,
      MinMaxFloat.nanFeature .max, MinMaxFloat.xorsignFeature .max, MinMaxFloat.threeFeature .max, Tanh.feature, Dp4a.feature, Video.feature, Dp2a.feature,
      Mul.directedFeature, Mul.pairFeature, Rcp.roundedFeature, Rcp.directedFeature, RcpApproxFtzF64.feature, RsqrtApproxFtzF64.feature, Sqrt.roundedFeature,
      Sqrt.directedFeature, halfFeature, Cvt.bf16FromF32Feature, Cvt.f32FromBf16Feature,
      Cvt.bf16Feature, Cvt.ftzBf16Feature, CvtPack.feature, CvtPack.subByteFeature,
      AddHalf.bf16Feature, AddHalf.bf16x2Feature, SubHalf.bf16Feature, SubHalf.bf16x2Feature,
      SetpHalf.bf16Feature, SetpHalf.bf16x2Feature,
      MulHalf.bf16Feature, MulHalf.bf16x2Feature,
      AbsHalf.f16Feature, AbsHalf.bf16Feature, AbsHalf.bf16x2Feature,
      MinMaxHalf.f16Feature .min, MinMaxHalf.bf16Feature .min, MinMaxHalf.bf16x2Feature .min,
      MinMaxHalf.f16Feature .max, MinMaxHalf.bf16Feature .max, MinMaxHalf.bf16x2Feature .max,
      TanhHalf.f16Feature, TanhHalf.bf16Feature, TanhHalf.bf16x2Feature,
      Ex2Half.f16Feature, Ex2Half.bf16Feature, Ex2Half.bf16x2Feature,
      AddMixed.feature f16, AddMixed.feature bf16, weakFeature, genericFeature,
      Call.indirectFeature, Mma.feature, MmaFloat.feature, ⟨"fma.f32"⟩, ⟨"fma.f64"⟩, ⟨"::cta"⟩,
      ⟨"::cluster"⟩, ⟨"::entry"⟩, ⟨"::func"⟩, Mov.kernelFeature].all fun f => (PTX.Instructions.table f).isSome) = true := by
  decide +kernel
-- Every type and every special register is listed, and a name that is none is not.
example : ((DataType.named.all fun p => (PTX.Instructions.table ⟨"." ++ p.1⟩).isSome) &&
    (SpecialReg.named.all fun p => (PTX.Instructions.table p.2.feature).isSome),
    (PTX.Instructions.table ⟨"no such feature"⟩).isSome) = (true, false) := by decide +kernel

/-! ### Features that were removed, and a type of some targets

`vote` without `.sync`: there from PTX 1.2 until 6.4 on `sm_12` and higher, and from 6.4
on the targets from `sm_12` and below `sm_70`. `shfl` without `.sync`: the same from PTX
3.0 and `sm_30`. Most of these cases are from the text of the spec alone: the assembler at
hand has no target below `sm_75`. -/

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

example : ([(⟨6, 3⟩, ⟨75, .base⟩), (⟨6, 4⟩, ⟨75, .base⟩), (⟨7, 0⟩, ⟨80, .base⟩),
      (⟨7, 0⟩, ⟨60, .base⟩), (⟨9, 2⟩, ⟨53, .base⟩), (⟨9, 2⟩, ⟨70, .base⟩),
      (⟨1, 1⟩, ⟨11, .base⟩), (⟨7, 0⟩, ⟨11, .base⟩), (⟨7, 0⟩, ⟨12, .base⟩),
      (⟨1, 2⟩, ⟨12, .base⟩), (⟨1, 2⟩, ⟨11, .base⟩)].map
        (there PTX.Instructions.Vote.removedFeature))
    = [true, false, false, true, true, false, false, false, true, true, false] := by
  decide +kernel
example : ([(⟨6, 3⟩, ⟨75, .base⟩), (⟨6, 4⟩, ⟨75, .base⟩), (⟨7, 0⟩, ⟨60, .base⟩),
      (⟨7, 0⟩, ⟨20, .base⟩), (⟨7, 0⟩, ⟨30, .base⟩), (⟨2, 0⟩, ⟨30, .base⟩),
      (⟨3, 0⟩, ⟨30, .base⟩), (⟨9, 2⟩, ⟨70, .base⟩)].map
        (there PTX.Instructions.Shfl.removedFeature))
    = [true, false, true, false, true, false, true, false] := by decide +kernel
-- `.b128`: from PTX 8.3, on `sm_70` and higher.
example : ([(⟨8, 3⟩, ⟨60, .base⟩), (⟨8, 3⟩, ⟨70, .base⟩), (⟨8, 2⟩, ⟨80, .base⟩),
      (⟨9, 2⟩, ⟨120, .base⟩)].map (there ⟨".b128"⟩))
    = [false, true, false, true] := by decide +kernel
-- A module with it for a target below `sm_70` is valid PTX at 7.0, and has no semantics:
-- such a target is below the floor of the model.
example : (validAt ⟨7, 0⟩ ⟨60, .base⟩ (ins "vote" ["all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2")]),
    validAt ⟨7, 0⟩ ⟨80, .base⟩ (ins "vote" ["all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2")]),
    (moduleAt ⟨7, 0⟩ ⟨60, .base⟩ ret false).config.hasSemantics)
    = (true, false, false) := by decide +kernel

-- The address of a kernel: from PTX 3.1, on `sm_35` and higher (9.7.10.3), from the text
-- only. The check of the module asks for it where a `mov` names a kernel, and not where it
-- names a device function.
example : ([(⟨3, 0⟩, ⟨35, .base⟩), (⟨3, 1⟩, ⟨30, .base⟩), (⟨3, 1⟩, ⟨35, .base⟩),
      (⟨9, 2⟩, ⟨120, .base⟩)].map (there PTX.Instructions.Mov.kernelFeature))
    = [false, false, true, true] := by decide +kernel
/-- `mov.u64 %d, k`, the address of the kernel, and `mov.u64 %d, fn`, that of a device
function, in a module with the device function `fn` and the kernel. -/
def addressOf (version : Version) (arch : Arch) (name : String) : Bool :=
  (PTX.Instructions.checkModule
    { moduleAt version arch (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident name)]) false
      with items := func "fn" (body := some [ret]) ::
        (moduleAt version arch (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident name)]) false).items }).toOption.isSome
-- (`sm_35` itself is a target from PTX 3.1 on, so PTX 3.0 is tried with `sm_30`.)
example : ([(⟨3, 0⟩, ⟨30, .base⟩), (⟨3, 1⟩, ⟨30, .base⟩), (⟨3, 1⟩, ⟨35, .base⟩)].map
      fun (v, a) => (addressOf v a "k", addressOf v a "fn"))
    = [(false, true), (false, true), (true, true)] := by decide +kernel

/-! ### The grid -/

-- add: `add.s32 %s, %s, %s;`
example : rows (ins "add" ["s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- add-f32x2: `add.rn.f32x2 %bd, %bd, %bd;`, from PTX 8.6 on `sm_100` and higher; 8.6 has
-- no target above `sm_100`.
example : rows (ins "add" ["rn", "f32x2"] [.atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000100, 0b000111, 0b000111] := by decide +kernel
-- sub-f32x2: `sub.rn.f32x2 %bd, %bd, %bd;`, the same as `add.f32x2`.
example : rows (ins "sub" ["rn", "f32x2"] [.atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000100, 0b000111, 0b000111] := by decide +kernel
-- fma-f32x2: `fma.rn.f32x2 %bd, %bd, %bd, %bd;`, as `add.f32x2`: from PTX 8.6 on `sm_100` and
-- higher.
example : rows (ins "fma" ["rn", "f32x2"] [.atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000100, 0b000111, 0b000111] := by decide +kernel
-- min-nan: `min.NaN.f32 %f, %f, %f;`, from PTX 7.0 on `sm_80` and higher.
example : rows (ins "min" ["NaN", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b010000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- min-xorsign: `min.xorsign.abs.f32 %f, %f, %f;`, from PTX 7.2 on `sm_86` and higher.
example : rows (ins "min" ["xorsign", "abs", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- min-three: `min.f32 %f, %f, %f, %f;`, from PTX 8.8 on `sm_100` and higher.
example : rows (ins "min" ["f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000111, 0b000111] := by decide +kernel
-- max-nan: `max.NaN.f32 %f, %f, %f;`, from PTX 7.0 on `sm_80` and higher.
example : rows (ins "max" ["NaN", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b010000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- max-xorsign: `max.xorsign.abs.f32 %f, %f, %f;`, from PTX 7.2 on `sm_86` and higher.
example : rows (ins "max" ["xorsign", "abs", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- max-three: `max.f32 %f, %f, %f, %f;`, from PTX 8.8 on `sm_100` and higher.
example : rows (ins "max" ["f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000111, 0b000111] := by decide +kernel
-- tanh: `tanh.approx.f32 %f, %f;`, from PTX 7.0 on `sm_75` and higher.
example : rows (ins "tanh" ["approx", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- tanh-f16: `tanh.approx.f16 %fh, %fh;`, from PTX 7.0 on `sm_75` and higher.
example : rows (ins "tanh" ["approx", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh")])
    = [0b000000, 0b000000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- tanh-bf16x2: `tanh.approx.bf16x2 %br, %br;`, from PTX 7.8 on `sm_90` and higher.
example : rows (ins "tanh" ["approx", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- cvt: `cvt.u64.u32 %d, %r;`
example : rows (ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- cvt-pack: `cvt.pack.sat.s16.s32 %r, %s, %s;`, from PTX 6.5 (`sm_72`, below the targets here).
example : rows (ins "cvt" ["pack", "sat", "s16", "s32"] [.atom (.ident "%r"), .atom (.ident "%s"), .atom (.ident "%s")])
    = [0b000000, 0b000000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- cvt-pack-u4: `cvt.pack.sat.u4.s32.b32 %r, %s, %s, %br;`, from PTX 6.5 (`sm_75`).
example : rows (ins "cvt" ["pack", "sat", "u4", "s32", "b32"] [.atom (.ident "%r"), .atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%br")])
    = [0b000000, 0b000000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- szext: `szext.clamp.u32 %r, %r, %r2;`
example : rows (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- bmsk: `bmsk.clamp.b32 %r, %r, %r2;`
example : rows (ins "bmsk" ["clamp", "b32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- bmsk-wrap: `bmsk.wrap.b32 %br, 1, 2;`
example : rows (ins "bmsk" ["wrap", "b32"] [.atom (.ident "%br"), .atom (.imm (.int 1)), .atom (.imm (.int 2))])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- vote: `vote.all.pred %p, %p2;`
example : rows (ins "vote" ["all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2")])
    = [0b100000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000] := by decide +kernel
-- vote-ballot: `vote.ballot.b32 %br, %p;`
example : rows (ins "vote" ["ballot", "b32"] [.atom (.ident "%br"), .atom (.ident "%p")])
    = [0b100000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000] := by decide +kernel
-- vote-sync: `vote.sync.all.pred %p, %p2, 0xffffffff;`
example : rows (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.imm (.int 4294967295))])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- shfl: `shfl.up.b32 %br, %br, %br, %br;`
example : rows (ins "shfl" ["up", "b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")])
    = [0b100000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000] := by decide +kernel
-- mbarrier-init: `mbarrier.init.shared.b64 [s], 1;`
example : rows (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = [0b000000, 0b000000, 0b010000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- mbarrier-init-cta: `mbarrier.init.shared::cta.b64 [s], 1;`
example : rows (ins "mbarrier" ["init", "shared::cta", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- mbarrier-arrive-sink: `mbarrier.arrive.shared.b64 _, [s];`
example : rows (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.bucket), .brackets [.atom (.ident "s")]])
    = [0b000000, 0b000000, 0b000000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- mbarrier-arrive-count: `mbarrier.arrive.shared.b64 %d, [s], 2;`
example : rows (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%d"), .brackets [.atom (.ident "s")], .atom (.imm (.int 2))])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- mbarrier-arrive-release: `mbarrier.arrive.release.cta.shared.b64 %d, [s];`
example : rows (ins "mbarrier" ["arrive", "release", "cta", "shared", "b64"] [.atom (.ident "%d"), .brackets [.atom (.ident "s")]])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- mbarrier-test-parity: `mbarrier.test_wait.parity.shared.b64 %p, [s], %r;`
example : rows (ins "mbarrier" ["test_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = [0b000000, 0b000000, 0b000000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- mbarrier-test-relaxed: `mbarrier.test_wait.relaxed.cta.shared.b64 %p, [s], %d;`
example : rows (ins "mbarrier" ["test_wait", "relaxed", "cta", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%d")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- mbarrier-try-wait: `mbarrier.try_wait.shared.b64 %p, [s], %d;`
example : rows (ins "mbarrier" ["try_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%d")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- mbarrier-expect-tx: `mbarrier.expect_tx.shared.b64 [s], 16;`
example : rows (ins "mbarrier" ["expect_tx", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- cp-async-bulk: `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+48];`
example : rows (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- membar: `membar.gl;`
example : rows (ins "membar" ["gl"] [])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- membar-proxy-alias: `membar.proxy.alias;`
example : rows (ins "membar" ["proxy", "alias"] [])
    = [0b000000, 0b000000, 0b000000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- fence: `fence.sc.cta;`
example : rows (ins "fence" ["sc", "cta"] [])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- fence-cluster: `fence.acq_rel.cluster;`
example : rows (ins "fence" ["acq_rel", "cluster"] [])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- fence-acquire: `fence.acquire.gpu;`
example : rows (ins "fence" ["acquire", "gpu"] [])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- fence-proxy-alias: `fence.proxy.alias;`
example : rows (ins "fence" ["proxy", "alias"] [])
    = [0b000000, 0b000000, 0b000000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- fence-proxy-async: `fence.proxy.async.shared::cta;`
example : rows (ins "fence" ["proxy", "async", "shared::cta"] [])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- discard: `discard.global.L2 [g], 128;`
example : rows (ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))])
    = [0b000000, 0b000000, 0b000000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- bar-red: `bar.red.popc.u32 %r, 0, %p;`
example : rows (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- barrier-arrive: `barrier.arrive 0, 32;`
example : rows (ins "barrier" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- trap: `trap;`
example : rows (ins "trap" [] [])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- exit: `exit;`
example : rows (ins "exit" [] [])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- alloca: `alloca.u64 %d, 16;`
example : rows (ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16))])
    = [0b000000, 0b000000, 0b000000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- stacksave: `stacksave.u64 %d;`
example : rows (ins "stacksave" ["u64"] [.atom (.ident "%d")])
    = [0b000000, 0b000000, 0b000000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- shfl-sync: `shfl.sync.up.b32 %br, %br, %br, %br, 0xffffffff;`
example : rows (ins "shfl" ["sync", "up", "b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.imm (.int 4294967295))])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- bar-sync: `bar.sync 0;`
example : rows (ins "bar" ["sync"] [.atom (.imm (.int 0))])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- barrier-sync: `barrier.sync 0;`
example : rows (ins "barrier" ["sync"] [.atom (.imm (.int 0))])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- barrier-cta: `barrier.cta.sync 0;`
example : rows (ins "barrier" ["cta", "sync"] [.atom (.imm (.int 0))])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- barrier-cluster-arrive: `barrier.cluster.arrive;`
example : rows (ins "barrier" ["cluster", "arrive"] [])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- barrier-cluster-wait: `barrier.cluster.wait.aligned;`
example : rows (ins "barrier" ["cluster", "wait", "aligned"] [])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- barrier-cluster-release: `barrier.cluster.arrive.release;`
example : rows (ins "barrier" ["cluster", "arrive", "release"] [])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- barrier-cluster-acquire: `barrier.cluster.wait.acquire;`
example : rows (ins "barrier" ["cluster", "wait", "acquire"] [])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- activemask: `activemask.b32 %br;`
example : rows (ins "activemask" ["b32"] [.atom (.ident "%br")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- cp-async-mbarrier-arrive: `cp.async.mbarrier.arrive.shared.b64 [s];`
example : rows (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = [0b000000, 0b000000, 0b010000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- cp-async-mbarrier-arrive-cta: `cp.async.mbarrier.arrive.noinc.shared::cta.b64 [s];`
example : rows (ins "cp" ["async", "mbarrier", "arrive", "noinc", "shared::cta", "b64"] [.brackets [.atom (.ident "s")]])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- ld-cluster: `ld.shared::cluster.u32 %r, [%d];`
example : rows (ins "ld" ["shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")]])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- st-cluster: `st.shared::cluster.u32 [%d], %r;`
example : rows (ins "st" ["shared::cluster", "u32"] [.brackets [.atom (.ident "%d")], .atom (.ident "%r")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- atom: `atom.global.add.u32 %r, [g], %r2;`
example : rows (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%r2")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- st-weak: `st.weak.global.u32 [g], %r;`
example : rows (ins "st" ["weak", "global", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- cp-async: `cp.async.ca.shared.global [s], [g], 4;`
example : rows (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = [0b000000, 0b000000, 0b010000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- cp-async-cta: `cp.async.ca.shared::cta.global [s], [g], 4;`
-- (`ptxas` takes it from PTX 7.0 on `sm_80`; the spec has `::cta` from 7.8.)
example : rows (ins "cp" ["async", "ca", "shared::cta", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- ld-shared-cta: `ld.shared::cta.u32 %r, [s];`
example : rows (ins "ld" ["shared::cta", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- ld-param-entry: `ld.param::entry.u32 %r, [n];`
example : rows (ins "ld" ["param::entry", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "n")]])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- ld-b128: `ld.global.b128 %q, [g];`
example : rows (ins "ld" ["global", "b128"] [.atom (.ident "%q"), .brackets [.atom (.ident "g")]]) true
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- add-f16: `add.f16 %fh, %fh, %fh;`
example : rows (ins "add" ["f16"] [.atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- add-bf16: `add.bf16 %bh, %bh, %bh;`
example : rows (ins "add" ["bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%bh")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- add-f32-f16: `add.rn.f32.f16 %f, %fh, %f;`
example : rows (ins "add" ["rn", "f32", "f16"] [.atom (.ident "%f"), .atom (.ident "%fh"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000100, 0b000111, 0b000111] := by decide +kernel
-- add-sat-u32: `add.sat.u32 %r, %r, %r2;`
example : rows (ins "add" ["sat", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000001] := by decide +kernel
-- mma-s8: `mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};`
example : rows (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = [0b000000, 0b000000, 0b010000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- laneid: `mov.u32 %r, %laneid;`
example : rows (ins "mov" ["u32"] [.atom (.ident "%r"), .atom (.ident "%laneid")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- cluster-ctarank: `mov.u32 %r, %cluster_ctarank;`
example : rows (ins "mov" ["u32"] [.atom (.ident "%r"), .atom (.ident "%cluster_ctarank")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- is-explicit-cluster: `mov.pred %p, %is_explicit_cluster;`
example : rows (ins "mov" ["pred"] [.atom (.ident "%p"), .atom (.ident "%is_explicit_cluster")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- reserved-smem: `mov.b32 %br, %reserved_smem_offset_begin;`
example : rows (ins "mov" ["b32"] [.atom (.ident "%br"), .atom (.ident "%reserved_smem_offset_begin")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- aggr-smem-size: `mov.u32 %r, %aggr_smem_size;`
example : rows (ins "mov" ["u32"] [.atom (.ident "%r"), .atom (.ident "%aggr_smem_size")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- current-graph-exec: `mov.u64 %d, %current_graph_exec;`
example : rows (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "%current_graph_exec")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- cvt-bf16-f32: `cvt.rn.bf16.f32 %bh, %f;`, from PTX 7.0 on `sm_80` and higher.
example : rows (ins "cvt" ["rn", "bf16", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f")])
    = [0b000000, 0b000000, 0b010000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- cvt-f32-bf16: `cvt.f32.bf16 %f, %bh;`, from PTX 7.1 on `sm_80` and higher.
example : rows (ins "cvt" ["f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%bh")])
    = [0b000000, 0b000000, 0b000000, 0b010000, 0b010000, 0b011000, 0b011000, 0b011000, 0b011000, 0b011100, 0b011111, 0b011111] := by decide +kernel
-- cvt-ftz-f32-bf16: `cvt.ftz.f32.bf16 %f, %bh;`, from PTX 7.8 on `sm_90` and higher.
example : rows (ins "cvt" ["ftz", "f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%bh")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- cvt-bf16-f16: `cvt.rn.bf16.f16 %bh, %fh;`, from PTX 7.8 on `sm_90` and higher.
example : rows (ins "cvt" ["rn", "bf16", "f16"] [.atom (.ident "%bh"), .atom (.ident "%fh")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- cvt-s32-bf16: `cvt.rzi.s32.bf16 %s, %bh;`, from PTX 7.8 on `sm_90` and higher.
example : rows (ins "cvt" ["rzi", "s32", "bf16"] [.atom (.ident "%s"), .atom (.ident "%bh")])
    = [0b000000, 0b000000, 0b000000, 0b000000, 0b000000, 0b001000, 0b001000, 0b001000, 0b001000, 0b001100, 0b001111, 0b001111] := by decide +kernel
-- cvt-f32-s32: `cvt.rn.f32.s32 %f, %s;`, on every target.
example : rows (ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel
-- kernel-address: `mov.u64 %d, k;`, the address of the kernel (from PTX 3.1 and `sm_35`)
example : rows (ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "k")])
    = [0b100000, 0b100000, 0b110000, 0b110000, 0b110000, 0b111000, 0b111000, 0b111000, 0b111000, 0b111100, 0b111111, 0b111111] := by decide +kernel

end PTX.Tests.Instructions.Gating
