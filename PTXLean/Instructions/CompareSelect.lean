module

public import PTXLean.Instructions.LogicShift

/-!
# What the comparison and selection instructions share (9.7.7, 9.7.8)

The group "Comparison and Selection Instructions" of the spec: `set` (9.7.7.1), `setp`
(9.7.7.2), `selp` (9.7.7.3), `slct` (9.7.7.4), and the half-precision `set` and `setp`
(9.7.8). Each has a file of its own; here is what more than one of them has, so that it is
written once. It was written with `selp` (9.7.7.3, `Instructions/Selp.lean`), the first
unit of the group; `setp` was a pilot before the group had a file, and keeps its own
lists. What is said below of `ptxas` and of the device was observed for `selp` only, with
its own probes; a file that uses a part of this for another instruction checks it for its
own.

* `types`: `.b16`, `.b32`, `.b64`, `.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64`, `.f32`,
  `.f64`. It is the `.type` of `selp` and of `setp`, the `.dtype` of `slct` and the
  `.stype` of `set`.
* `Select`: an instruction `op.t d, a, b, c` whose destination and first two sources have
  the type `t` of the instruction, and whose third source `c`, read with a type `ct` of its
  own, chooses which of the two is written. That is the shape of `selp` (`c` a predicate,
  `ct` = `.pred`) and of `slct` (`c` of the type `.s32` or `.f32` that the second type
  modifier names): its form, the check of its operands, and its program for a function of
  the two sources and of `c`. `slct` says more of its operands than `selp`: "d, a, and b
  are treated as a bitsize type of the same width as the first instruction type", and
  `.ftz` changes how `c` is read. Whether `slct` gives `make` its type or the bit-size type
  of that width, and how it carries `.ftz`, is for its unit to decide; nothing here was
  checked for `slct`.

**The operands** (`Select.make`). `d`, `a` and `b` by the rule of the logic and shift
instructions (`LogicShift.operands`): a register or a component of one, of a type
compatible with `t` (5.2.1: with a bit-size type every fundamental type of its size, with an
integer type the integer types of its size and the bit-size one, with a floating-point type
the bit-size one; not `.f16x2` with `.f32`, which 5.2.1 read literally would allow and
`ptxas` refuses, `DataType.compatible`), and as a source also a constant that has a value of `t`
(`Const.toBits?`). `c` is a register or a component of one of a type compatible with `ct`,
or a constant that has a value of `ct`. Not the complement of a predicate register
(`!p`): `Sem.read` takes it for `.pred`, but the syntax of `selp` has no `{!}` before
`c`, which the spec writes where a complement is an operand (`{!}c` of `setp`, 9.7.7.2,
and of `set`, 9.7.7.1). The operands are checked before the guard, so that a form that is
not PTX is invalid under a guard too.

**Where this follows `ptxas`, which is narrower than the text** (seen for `selp`): the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'selp'").
A special register is not a source ("Special register argument not allowed for instruction
'selp'"), which the spec says itself: special registers are "accessed through mov or cvt
instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more** (seen for `selp`): `!p` as `c`; an
`.f16x2` register as `d`, `a` or `b` with a 32-bit integer type (`Types.compatible`); the
address of a variable with an offset (`g+4`) or the name of a device function or of the
kernel as `a` or `b`, which the spec gives to `mov` (6.4.1, 9.7.10.3); and a single
constant (`0f...`) where `.f64` is expected, which the core does not take
(`Const.toBits?`).

**What is refused**: under a guard, a component of a vector register as destination
(`Sem.guardSafe`; `docs/deviations.md`, D1).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace CompareSelect

/-- The types of the group that compare or select a value: `.type = { .b16, .b32, .b64,
.u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64 }`. -/
def types : List DataType := [.b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64]

/-- `op.t dst, a, b, c`: a destination and two sources of the type `t`, and a third source
`c`, read with the type `ct`, that chooses between them. -/
structure Select where
  t   : DataType
  ct  : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

namespace Select

/-- The operands of the form can be read and written: `dst`, `a` and `b` with its type,
`c` with the type `ct`. -/
def typed (f : Select) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b && Sem.canRead f.ct f.c

/-- The form of an instruction `opcode` of type `t`, whose third source is read with `ct`,
from its operands, checked: `dst`, `a` and `b` by `LogicShift.operands`; `c` a register or
a component of one, of a type compatible with `ct`, or a constant that has a value of `ct`
(`what` says what it is, for the message); and then the guard (`LogicShift.guardedDst`). -/
def make (opcode : String) (t ct : DataType) (guarded : Bool) (dst a b c : LAtom)
    (what : String) : Except DecodeError Select :=
  (LogicShift.operands opcode t false dst [a, b]).bind fun _ =>
    if !(isValue c && Sem.canRead ct c) then invalid (opcode ++ ": " ++ what)
    else (LogicShift.guardedDst opcode guarded dst).bind fun _ => .ok ⟨t, ct, dst, a, b, c⟩

/-- What the form needs to be available: its type. -/
def features (f : Select) : List Feature := f.t.feature?.toList

/-- The program of a form whose result for the sources `x` and `y` and the third source `v`
is `value`: the three sources are read, and the result is written to the destination. -/
def exec (value : (t ct : DataType) → BitVec t.width → BitVec t.width → BitVec ct.width →
    BitVec t.width) (f : Select) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  let v ← Sem.read f.ct f.c
  Sem.write f.t f.dst (value f.t f.ct x y v)
  pure .next

/-- **What the program does.** If the sources read as `x` and `y`, the third source as `v`,
and the destination can be written, the program has one behaviour: the destination is set
to `value f.t f.ct x y v`, nothing else changes, and control goes on to the next
instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec}
    (value : (t ct : DataType) → BitVec t.width → BitVec t.width → BitVec ct.width →
      BitVec t.width) (f : Select)
    {x y : BitVec f.t.width} {v : BitVec f.ct.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.ct f.c s v) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec value f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t f.ct x y v) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.read f.ct f.c).bind fun v =>
      (Sem.write f.t f.dst (value f.t f.ct x y v)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Select

end CompareSelect

end Instructions

end PTX
