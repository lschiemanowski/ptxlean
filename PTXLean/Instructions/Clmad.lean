module

public import PTXLean.Instructions.IntArith

/-!
# `clmad` (9.7.1.5)

```
clmad.mode.u64 d, a, b, c;

.mode = { .hi, .lo };
```

"Performs a carryless multiplication of a and b, followed by a carryless addition of c, and
writes the result into destination register d. All operands of clmad are unsigned 64-bit
values." `.lo` "produces lower 64 bits of the product, with addition of c", `.hi` "higher 64
bits of the product, with addition of c":

```
tmp[127:0] = 0;  // 128-bit result of carryless multiplication.

for (i = 0; i < 64; i++) {
    if ((a & (1 << i)) != 0) {
        tmp ^= b << i;
    }
}

// Select upper or lower 64 bits depending on the value of .mode.
if (.mode == .lo) {
    d = tmp[63..0];
} else {
    d = tmp[127..64];
}

d ^= c;  // carryless accumulation.
```

**From the spec only.** `clmad` is "introduced in PTX ISA version 9.3" and "requires sm_80
or higher". The `ptxas` at hand (CUDA 13.2) takes `.version 9.2` at most: under 9.2 it says
of both forms "Not a name of any known instruction: 'clmad.lo'" (and `'clmad.hi'`), and a
module of `.version 9.3` it refuses ("Unsupported .version 9.3; current version is '9.2'",
the case `clmad-version-9-3`). So nothing of this file was assembled or run on the device:
there is no generator in the fuzzer and no probe, and the manifest says `device = none`.
The cases of `scripts/probes/instructions.sh` for `clmad` record that this `ptxas` refuses
every one of them; the sweep's disagreements on the forms the decoder accepts are marked
`NEWER`. The results the tests assert are checked against the block of the section read in
Python by `scripts/probes/clmad-reference.py`, a reference computation that needs no device.

| Form | | Checked |
|---|---|---|
| `clmad.lo.u64`, `clmad.hi.u64` | defined: the carryless product of `a` and `b`, 128 bits, as the block of the section computes it; of it the bits `63..0` (`.lo`) or `127..64` (`.hi`), and that exclusive-or `c` | the spec only: examples of the result in `Tests/Instructions/Clmad.lean`, computed from the definition and checked against the block read in Python (`scripts/probes/clmad-reference.py`) |
| either, under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for integer `mad` and the other instructions of the group: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Not seen for `clmad`, which this device cannot be given | |
| another mode, another type, no mode, the type before the mode, a modifier twice, `.sat`, `.wide`, `.cc`, a rounding mode | invalid: the syntax has `.mode` and then `.u64`, once each | the spec only |

**The product.** In the block, `tmp` has 128 bits and `b << i` is added into it, so the
shift is read in the 128 bits of `tmp`: the bits of `b` that go above bit 63 are kept, and
they are what `.hi` returns ("higher 64 bits of the product"). Read in the 64 bits of `b`,
the high half would always be zero. `product` is the block as it is written, a fold over
the 64 positions of `a` (`List.range 64`, no well-founded recursion, so that the kernel
evaluates it); bit `k` of it is the exclusive-or of `a[i] & b[k - i]` over the `i` that
have both. Two examples: `a = b = 2^63` gives `2^126`, so `.hi` is `2^62` and `.lo` is 0;
`a = b = 2^64 - 1` gives the 128-bit value whose bit `k` is the parity of the number of
pairs, `0x5555...5555` in both halves.

**The sum** is carryless, an exclusive-or, of `c` and the 64 bits the mode selects, as the
last line of the block says: no carry from the low half reaches the high half, and none out
of the destination.

**The operands** (`IntArith.operands`, the rule of the group, with `.u64` for every
operand): the destination is a register of a 64-bit integer or bit-size type (`.u64`,
`.s64`, `.b64`, 5.2.1), or a component of a vector register of such a type; `a`, `b` and
`c` are such registers or components, or integer constants, read with the low 64 bits of
their value ("converted to the appropriate size", 4.5.1). A floating-point register, one of
another size, a predicate, a special register, the address of a variable and the bit
bucket are none of them, as for integer `mad`; for the last three that rule follows `ptxas`
on `mad`, which cannot be asked of `clmad` here.

**Versions and targets.** "Introduced in PTX ISA version 9.3", "requires `sm_80` or higher":
the form names `clmad` (`feature`), whose row in the feature table says so.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Clmad

/-- `clmad.mode.u64 dst, a, b, c`, with `hi` for `.hi` and not for `.lo`. -/
structure Form where
  hi  : Bool
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The type of every operand: "all operands of clmad are unsigned 64-bit values". -/
def type : DataType := .u64

/-- The operands of the form can be read and written with `.u64`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite type f.dst && Sem.canRead type f.a && Sem.canRead type f.b &&
    Sem.canRead type f.c

/-- The mode, from its name: `.hi` is `true`, `.lo` `false`. -/
def mode? : String → Option Bool
  | "hi" => some true
  | "lo" => some false
  | _    => none

/-- Which form an instruction is: `.hi` or `.lo` and then `.u64`, and four operands, a
destination and three values of the type (`IntArith.operands`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b, c] =>
    match i.mods with
    | [m, "u64"] =>
      match mode? m with
      | some hi =>
        (IntArith.operands "clmad" type type i.guarded dst [a, b, c]).bind fun _ =>
          .ok ⟨hi, dst, a, b, c⟩
      | none => invalid "clmad: the mode is .hi or .lo"
    | _ => invalid "clmad: a mode, .hi or .lo, and then .u64 are expected"
  | _ => invalid "clmad: four operands, a register and three values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Introduced in PTX ISA version 9.3", "requires sm_80 or higher". -/
def feature : Feature := ⟨"clmad"⟩

/-- What the form needs to be available: its type, and `clmad`. -/
def features (_ : Form) : List Feature := type.feature?.toList ++ [feature]

/-- **The carryless product** of `a` and `b`, 128 bits: the loop of the section, as it is
written, with `b << i` shifted in the 128 bits of `tmp`. -/
def product (a b : BitVec 64) : BitVec 128 :=
  (List.range 64).foldl
    (fun tmp i => if a.getLsbD i then tmp ^^^ (b.setWidth 128 <<< i) else tmp) 0#128

/-- The result: the half of the product the mode selects, `tmp[127..64]` for `.hi` and
`tmp[63..0]` for `.lo`, exclusive-or `c`. -/
def result (hi : Bool) (a b c : BitVec 64) : BitVec 64 :=
  let p := product a b
  (if hi then (p >>> 64).setWidth 64 else p.setWidth 64) ^^^ c

/-- `result`, for values of the type of the instruction (whose width is 64). -/
def value (hi : Bool) (a b c : BitVec type.width) : BitVec type.width := result hi a b c

/-- The product with `a = 0` is zero. -/
theorem product_zero_left (b : BitVec 64) : product 0#64 b = 0#128 := by
  unfold product
  suffices h : ∀ (l : List Nat),
      l.foldl (fun tmp i => if (0#64).getLsbD i then tmp ^^^ (b.setWidth 128 <<< i) else tmp)
        0#128 = 0#128 from h _
  intro l
  induction l with
  | nil => rfl
  | cons x l ih => simpa using ih

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read type f.a
  let y ← Sem.read type f.b
  let z ← Sem.read type f.c
  Sem.write type f.dst (value f.hi x y z)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `clmad` does.** If the sources read as `x`, `y` and `z` and the destination can be
written with `.u64`, the program has one behaviour: the destination is set to the half of the
carryless product of `x` and `y` the mode selects, exclusive-or `z`, nothing else changes,
and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y z : BitVec type.width}
    (ha : Interp.Reads d id type f.a s x) (hb : Interp.Reads d id type f.b s y)
    (hc : Interp.Reads d id type f.c s z) (hw : Interp.Writes d id type f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id type f.dst (value f.hi x y z) s)) := by
  show Interp.Behaves d id ((Sem.read type f.a).bind fun x => (Sem.read type f.b).bind fun y =>
    (Sem.read type f.c).bind fun z =>
    (Sem.write type f.dst (value f.hi x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Clmad

end Instructions

end PTX
