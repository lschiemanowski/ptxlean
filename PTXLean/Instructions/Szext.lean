module

public import PTXLean.Instructions.Common

/-!
# `szext` (9.7.1.22)

**Status: pilot, defined.** The pilot for an instruction that is younger than the oldest
version in scope: "introduced in PTX ISA version 7.6", and it "requires `sm_70` or
higher". The form names the feature `szext`, and the feature table of the library says
when it is there (`Instructions/Features.lean`).

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `szext.mode.type d, a, b` with the modes `.clamp` and `.wrap` and the types `.u32` and `.s32` | under a guard, a component of a vector register as destination (D1) |

"Sign-extends or zero-extends an N-bit value from operand `a` where N is specified in
operand `b`." "For the `.s32` instruction type, the value in `a` is treated as an N-bit
signed value and the most significant bit of this N-bit value is replicated up to bit 31.
For the `.u32` instruction type, the value in `a` is treated as an N-bit unsigned number
and is zero-extended to 32 bits. Operand `b` is an unsigned 32-bit value. If the value of
N is 0, then the result of `szext` is 0. If the value of N is 32 or higher, then the
result of `szext` depends upon the value of the `.mode` qualifier": with `.clamp` it "is
the same as the source operand `a`", with `.wrap` it "is computed using the wrapped value
of N". `value` is the semantics the spec gives in code:

```
b1        = b & 0x1f;
too_large = (b >= 32 && .mode == .clamp) ? true : false;
mask      = too_large ? 0 : (~0) << b1;
sign_pos  = (b1 - 1) & 0x1f;
if (b1 == 0 || too_large || .type != .s32) { sign_bit = false; }
else { sign_bit = (a >> sign_pos) & 1; }
d = (a & ~mask) | (sign_bit ? mask : 0);
```

Follows `ptxas` where it is narrower than the text of the spec: the bit bucket is not a
destination, and a special register is not a source.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Szext.lean`); the program against an RTX 5090 on
random programs (`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Szext

/-- `szext.mode.t dst, a, b`; `clamp` is the mode `.clamp`, otherwise `.wrap`. -/
structure Form where
  clamp : Bool
  t     : DataType
  dst   : LAtom
  a     : LAtom
  b     : LAtom
deriving DecidableEq, Repr

def types : List DataType := [.u32, .s32]

/-- The operands of the form can be read and written: `a` and the destination with its
type, `b` as an unsigned number of 32 bits. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead .u32 f.b

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands.mapM atom? with
  | [mode, name], some [dst, a, b] =>
    if !(mode == "clamp" || mode == "wrap") then invalid "szext: the mode is .clamp or .wrap"
    else
      match DataType.ofName? name with
      | none   => invalid "szext: not a type"
      | some t =>
        if !types.contains t then invalid "szext: the type is .u32 or .s32"
        else if !(isRegister dst && isValue a && isValue b && Sem.canWrite t dst &&
            Sem.canRead t a && Sem.canRead .u32 b) then
          invalid "szext: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "szext: a guarded write to a component of a vector register"
        else .ok ⟨mode == "clamp", t, dst, a, b⟩
  | _, _ => invalid "szext: a mode, a type and three operands, each a register or a value, \
              are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Introduced in PTX ISA version 7.6", "requires `sm_70` or higher". -/
def feature : Feature := ⟨"szext"⟩

def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- **The result**, as the spec gives it: the low `b mod 32` bits of `a`, with the bits
above them filled with the top one of those for a signed type and with zeros otherwise;
with `.clamp` and `b` of 32 or more, `a` itself. -/
def value (clamp signed : Bool) (a b : BitVec 32) : BitVec 32 :=
  let b1 := b.toNat % 32
  let tooLarge := decide (32 ≤ b.toNat) && clamp
  let mask : BitVec 32 := if tooLarge then 0 else (~~~0 : BitVec 32) <<< b1
  let signBit := !(b1 == 0 || tooLarge || !signed) && a.getLsbD ((b1 + 31) % 32)
  (a &&& ~~~mask) ||| (if signBit then mask else 0)

/-- The result for the operands as the form reads them. -/
def valueOf (f : Form) (x : BitVec f.t.width) (y : BitVec DataType.u32.width) :
    BitVec f.t.width :=
  (value f.clamp f.t.elem.isSignedInt (x.setWidth 32) (y.setWidth 32)).setWidth _

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read .u32 f.b
  Sem.write f.t f.dst (valueOf f x y)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `szext` does.** If the sources read as `x` and `y` and the destination can be
written, the program has one behaviour: the destination is set to `valueOf f x y`, nothing
else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    {y : BitVec DataType.u32.width} (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id .u32 f.b s y) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (valueOf f x y) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read .u32 f.b).bind fun y =>
    (Sem.write f.t f.dst (valueOf f x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- With no bits, the result is 0. -/
theorem value_zero (clamp signed : Bool) (a : BitVec 32) : value clamp signed a 0 = 0 := by
  simp [value]

/-- With `.clamp` and 32 bits or more, the result is the source. -/
theorem value_clamp (signed : Bool) (a b : BitVec 32) (h : 32 ≤ b.toNat) :
    value true signed a b = a := by
  simp only [value, h, decide_true, Bool.and_self, ↓reduceIte, Bool.true_or, Bool.or_true,
    Bool.not_true, Bool.false_and, Bool.false_eq_true]
  have e : (~~~(0 : BitVec 32)) = BitVec.allOnes 32 := by decide
  rw [e, BitVec.and_allOnes]
  exact BitVec.or_zero

end Szext

end Instructions

end PTX
