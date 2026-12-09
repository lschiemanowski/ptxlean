module

public import PTXLean.Instructions.IntArith

/-!
# `bfi` (9.7.1.21)

```
bfi.type  f, a, b, c, d;      .type = { .b32, .b64 }
```

"Align and insert a bit field from a into b, and place the result in f. Source c gives the
starting bit position for the insertion, and source d gives the bit field length in bits.
Operands a, b, and f have the same type as the instruction type. Operands c and d are type
.u32, but are restricted to the 8-bit value range 0..255. If the bit field length is zero,
the result is b. If the start position is beyond the msb of the input, the result is b."
The semantics block:

```
msb = (.type==.b32) ? 31 : 63;
pos = c & 0xff;  // pos restricted to 0..255 range
len = d & 0xff;  // len restricted to 0..255 range

f = b;
for (i=0; i<len && pos+i<=msb; i++) {
    f[pos+i] = a[i];
}
```

| Form | | Checked |
|---|---|---|
| `bfi.b32` | defined: the semantics block, the loop as it is written (`value`), with `c` a register, the first component of a vector register, or a constant, and `d` a register, any component, or a constant | the device: random programs, and the probe: every start and every length from 0 to 70, `c` and `d` in registers with three pairs of `a` and `b` (all ones into all zeros, all zeros into all ones, and a value into another) and as constants with one; the starts and lengths 100, 127, 128, 200, 254 and 255 with those from 0 to 70; walking bits; random operands; registers above 255 as `c` and `d`, of which the low 8 bits are read |
| `bfi.b64` | defined: the same, where `c` and `d` are in 0..255, which a constant always is; `c` and `d` registers or components of any of them | the device: random programs (a register `c` or `d` kept in 0..255), and the probe with the same grid, `c` and `d` in registers and components of any of them |
| `bfi.b64` where `c` or `d`, read as `.u32`, is above 255 | **no meaning in the model**: the program stops as `unsupported` (`outside`, `behaves_exec_outside`). The device reads `c` and `d` as unsigned 32-bit numbers, all of their bits, where the semantics keeps their low 8 bits (`c & 0xff`): `bfi.b64` of `a` = `0xdeadbeefcafef00d` into `b` = `0x0123456789abcdef` at `0x100` with length 8 gives `b`, where the section inserts at 0 and gives `0x0123456789abcd0d`; at 0 with length `0x100` it gives `a`, where the section has the length 0 and gives `b` (`docs/deviations.md`, D25). Only a register can hold such a value; the check is at run time, on the 32 bits each operand is read as, and the decoder accepts the form. The rule is a value above 255 and nothing more, as for `bfe` (D18), so the program also stops where the device happens to give the section's result | the probe: 300 cases with a register value above 255 as `c`, as `d` or as both, of which 179 differ from the section; each of the 300 is checked against the block without its two masks too (`nomask`), and the device gives that for each |
| `bfi.b32` with `c` in a component of a vector register other than the first (`.y`, `.z`, `.w`) | **refused** (`unsupported`, by the decoder): the device gives `b` there, whatever `c` and `d` are: `bfi.b32` of `0xcafef00d` into `0x89abcdef` at 0 (in `.y`) with length 32 gives `0x89abcdef`, where the section gives `0xcafef00d` (`docs/deviations.md`, D26). `c` in the first component, and `d` in any component, are read as the section says, and with `.b64` `c` in any component | the probe: `c` and `d` in each component of a `.v2` and a `.v4` register of `.u32`, `.s32` and `.b32`, with four starts and lengths, and `c` and `d` in two components of one register: with `.b32` and `c` in `.y`, `.z` or `.w` the 100 cases give `b`, every one, of which 76 differ from the section (in the 24 others the five bits inserted at 8 are the five bits of `b` there); the others give the section's result (with `.b64` and a value above 255, D25) |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `bfe` and the other integer and logic instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1) | the probe records what the device does with the first and the second component of a `.v2` register |
| `bfi` with another type (`.u32`, `.s32`, `.u64`, `.s64`, `.b16`, `.u16`, `.b8`, `.b128`, `.f32`, `.f64`, `.pred`), with none, or with two | invalid: not a `.type` of the syntax; `ptxas` agrees ("Unexpected instruction types specified for 'bfi'") | `ptxas` (`scripts/probes/instructions.sh`) |
| a constant `c` or `d` outside 0..255 | invalid: "restricted to the 8-bit value range 0..255"; `ptxas` agrees ("value '256' out of range, expected to be in range [0..255]"), also for a negative constant and for one with bits above 32 (`fieldConstant`) | `ptxas` |

**The insertion, as the semantics block gives it.** `msb` is 31 or 63, the most
significant bit of the type. `pos` and `len` are the low 8 bits of `c` and `d` (`pos`,
`len`). `f` starts as `b`, and for `i` from 0 while `i < len` and `pos + i ≤ msb`, bit
`pos + i` of `f` is set to bit `i` of `a` (`value`, which runs the loop as it is written,
with `put` for `f[pos+i] = a[i]`). The loop stops at the first `i` where the condition
fails; as `pos + i` grows with `i`, running it to `len` and skipping the steps where
`pos + i ≤ msb` fails gives the same (`value` does so). So bit `j` of the result is bit
`j - pos` of `a` where `pos ≤ j < pos + len`, and bit `j` of `b` elsewhere
(`getLsbD_value`). The cases the text names follow from it:

* a length of zero gives `b` ("If the bit field length is zero, the result is b");
* a start beyond the most significant bit gives `b` ("If the start position is beyond the
  msb of the input, the result is b");
* a field that runs past the most significant bit is cut there: the bits of `a` from 0 to
  `msb - pos` go to `pos` to `msb`, and the bits of `a` above those are not read;
* a length above the width inserts at most `msb + 1 - pos` bits: with `pos = 0` and
  `len = 255` the result is `a`, every bit of it, and `b` is not read; the loop does not
  read `a[i]` for an `i` beyond the msb, as `pos + i ≤ msb` fails first.

**The closed form.** `closed` is the same as a mask and a shift: the mask has the bits
`pos` to `pos + len - 1` (those within the type), the result is `b` outside the mask and
`a` shifted left by `pos` within it (`value_eq_closed`). The examples of the device
(`Tests/Instructions/BfiVectors.lean`) evaluate `closed`, which has no loop.

**`c` and `d`.** "Operands c and d are type .u32": a register of type `.u32`, `.s32` or
`.b32`, or a component of a vector register of such a type, by the ordinary rule of 5.2.1
(`Sem.canRead .u32`), whatever the type of the instruction; `ptxas` refuses 8-, 16- and
64-bit registers, components of vector registers of those sizes, floating-point
registers (also `.f16x2`) and predicates there; `c` in a
component other than the first is refused with `.b32` (D26, above). A register is read as
its 32 bits, and the semantics keeps the low 8; with `.b32` the device does so, with values
that have bits above the low 8 (`0x100`, `0x101`, `0x11f`, `0x13f`, `0x140`, `0x1204`,
`0x80000000`, `0x80000003`, `0xffffff05`, `0xffffffff`) as `c`, as `d` and as both; with
`.b64` it does not, and where one is above 255 the model has no meaning for the instruction
(D25, above). "But are restricted to the 8-bit value range 0..255": an integer constant
is `c` or `d` only if its value is in 0..255 (`fieldConstant`), as `ptxas` asks, as with
`bfe`; `WARP_SZ` is 32. A floating-point constant is not one (`ptxas` refuses it).

**`a`, `b` and `f`** "have the same type as the instruction type", a bit-size type
(`IntArith.operands`, with `.b32` or `.b64`): a register of any fundamental type of its
size (5.2.1), floating-point ones and with `.b32` `.f16x2` among them, or a component of a
vector register of such a type, as `ptxas` takes them; `a` and `b` can be constants, of
which the low bits of the type are read ("converted to the appropriate size", 4.5.1), and
floating-point constants of the size, as their bits (`0f3F800000` with `.b32`,
`0d3FF0000000000000` and `1.5` with `.b64`; `ptxas` refuses the others). `ptxas` refuses
registers of another size and predicates as `a`, `b` and `f`.

**What the probe ran.** `scripts/probes/bfi.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, line by line from
the semantics block, not with the model; its docstring lists the grid. It has 44,849
cases, 22,357 of `.b32` and 22,492 of `.b64`, and the device gives what the section says
for every one but the ten of D1, the 179 of D25 and the 76 of D26.
`scripts/probes/bfi-vectors.py` writes what the device gives into
`Tests/Instructions/BfiVectors.lean` for the cases in which the instruction is executed and
whose form the model defines (43,732 rows of distinct sources), and there the model's
result (`closed`, which is `value`) is checked against every row.
`Tests/Instructions/Bfi.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz`, which has the two types, registers of the integer, bit-size and
floating-point types of the size, components of the `.v4 .u32` register, constants as `a`
and `b` (integers, and the bits of a floating-point constant), constants in 0..255 and
registers as `c` and `d` (with `.b32` `c` no component other than the first, D26), a
register `c` or `d` masked to below 64 one time in two, and with `.b64` otherwise to 0..255
(D25), and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `bfi` under a guard, plain and negated, and a program that
contains such a `bfi` ends in the same state in the model and on the device. A program does
not record whether a guard held, so this does not show that a guard that does not hold was
compared.

**Versions and targets.** "Introduced in PTX ISA version 2.0", "`bfi` requires `sm_20` or
higher": every form names the feature `bfi` (`feature`), which the feature table has as
such (`Instructions/Features.lean`), with its type. `ptxas` was asked for PTX 9.2 and
`sm_120` only; the rest is from the text of the spec.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'bfi'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10). And a constant `c` or `d` outside
0..255, which the text restricts and the semantics block would reduce to its low 8 bits, is
not PTX, as for `ptxas`.

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) as any source, and the name of a device function or of the kernel as `a` or
`b`, which the spec gives to `mov` (9.7.10.3). Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of these forms was
not looked at.

The definition holds for a module assembled with `ptxas -O0`, which is what the model is of
(`docs/design.md`, 9.1); D28 is what the optimizer changes. On the
cases of the probe the device gave the same with the optimizer on, but for 595 cases of
`bfi.b32` with a constant start from 1 to 30 (not 8, 16 or 24) and a constant length of 32
or more, where the optimizer inserts as many bits as the length modulo 32
(`docs/deviations.md`, D28, outside the model).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Bfi

/-- `bfi.t f, a, b, c, d` -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
  d   : LAtom
deriving DecidableEq, Repr

/-- The types of `bfi`: `.type = { .b32, .b64 }`. -/
def types : List DataType := [.b32, .b64]

/-- The type `c` and `d` are read with, whatever the type of the instruction: "Operands c
and d are type .u32". -/
def fieldType : DataType := .u32

/-- The operands of the form can be read and written: `f`, `a` and `b` with its type, `c`
and `d` as `.u32`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b &&
    Sem.canRead fieldType f.c && Sem.canRead fieldType f.d

/-- `c` or `d`: a register or a component of one of a type compatible with `.u32`, or an
integer constant in 0..255. "Operands c and d are type .u32, but are restricted to the
8-bit value range 0..255": `ptxas` refuses a constant outside it, also a negative one and
one with bits above 32, by its whole value ("value '256' out of range, expected to be in
range [0..255]"). The rule of `bfe` (9.7.1.20), written again here. -/
def fieldConstant : LAtom → Bool
  | .imm c =>
    match c.int? with
    | some (v, _) => decide (v.toNat ≤ 255)
    | none        => false
  | _ => true

/-- `c` or `d`, checked. -/
def field (which : String) (x : LAtom) : Except DecodeError Unit :=
  if !(isValue x && Sem.canRead fieldType x) then
    invalid ("bfi: " ++ which ++ " is a 32-bit integer register, or an integer constant")
  else if !fieldConstant x then
    invalid ("bfi: a constant " ++ which ++ " is in the range 0..255")
  else .ok ()

/-- `bfi.b32` with `c` in a component of a vector register other than the first (`.y`,
`.z`, `.w`). The device gives `b` there, whatever `c` and `d` are: `bfi.b32` of
`0xcafef00d` into `0x89abcdef` at 0 (in `.y`) with length 32 gives `0x89abcdef`, where the
section gives `0xcafef00d` (`docs/deviations.md`, D26). `c` in the first component, and
`d` in any component, are read as the section says. With `.b64` the device reads such a
`c` as the section says. -/
def laterComponent (f : Form) : Bool :=
  f.t.width == 32 &&
    match f.c with
    | .reg _ (some i) => i.val != 0
    | _ => false

/-- Which form an instruction is: one modifier, its type, and five operands. The operands
are checked before the forms the device does not do as the section says, so that a form
that is not PTX is invalid under a guard too. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b, c, d] =>
    (LogicShift.typeOf "bfi" types i.mods).bind fun t =>
      (IntArith.operands "bfi" t t false dst [a, b]).bind fun _ =>
        (field "c" c).bind fun _ =>
          (field "d" d).bind fun _ =>
            let f : Form := ⟨t, dst, a, b, c, d⟩
            if laterComponent f then
              unsupported "bfi: c in a component other than the first (docs/deviations.md, D26)"
            else (LogicShift.guardedDst "bfi" i.guarded dst).bind fun _ => .ok f
  | _ => invalid "bfi: five operands, a register and four values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `bfi`: "Introduced in PTX ISA version 2.0", "`bfi` requires `sm_20` or
higher". -/
def feature : Feature := ⟨"bfi"⟩

/-- What the form needs to be available: its type, and `bfi`. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- `msb = (.type==.b32) ? 31 : 63;` -/
def msb (t : DataType) : Nat := t.width - 1

/-- `pos = c & 0xff;  // pos restricted to 0..255 range` -/
def pos (c : BitVec 32) : Nat := (c &&& 0xff).toNat

/-- `len = d & 0xff;  // len restricted to 0..255 range` -/
def len (d : BitVec 32) : Nat := (d &&& 0xff).toNat

/-- `f[k] = v`: bit `k` of `f` set to `v`, the others kept. -/
def put {w : Nat} (f : BitVec w) (k : Nat) (v : Bool) : BitVec w :=
  (f &&& ~~~(BitVec.twoPow w k)) ||| (if v then BitVec.twoPow w k else 0)

/-- **The insertion**, the loop of the semantics block as it is written: `f = b;`, and for
`i` from 0 to `len - 1`, where `pos + i <= msb`, `f[pos+i] = a[i];`. Here `x` is `a` and
`y` is `b`, with `p` and `n` the start and the length. -/
def insert (t : DataType) (x y : BitVec t.width) (p n : Nat) : BitVec t.width :=
  (List.range n).foldl
    (fun f i => if p + i ≤ msb t then put f (p + i) (x.getLsbD i) else f) y

/-- **The result** for `a` = `x`, `b` = `y`, and the operands `c` and `d`. -/
def value (t : DataType) (x y : BitVec t.width) (c d : BitVec 32) : BitVec t.width :=
  insert t x y (pos c) (len d)

/-- The bits `p` to `p + n - 1` of the type, those of them that are within it. -/
def mask (w p n : Nat) : BitVec w := BitVec.ofNat w ((2 ^ n - 1) <<< p)

/-- **The closed form** of the insertion: `b` outside the mask, `a` shifted left by `p`
within it. -/
def closed (t : DataType) (x y : BitVec t.width) (p n : Nat) : BitVec t.width :=
  (y &&& ~~~(mask t.width p n)) ||| ((x <<< p) &&& mask t.width p n)

theorem getLsbD_put {w : Nat} (f : BitVec w) (k : Nat) (v : Bool) (j : Nat) :
    (put f k v).getLsbD j = if j = k ∧ j < w then v else f.getLsbD j := by
  unfold put
  by_cases hv : v <;> by_cases hj : j = k <;> by_cases hw : j < w <;> simp_all

/-- Bit `j` of the insertion: bit `j - p` of `a` where `p ≤ j < p + n`, and bit `j` of `b`
elsewhere, within the type. -/
theorem getLsbD_insert (t : DataType) (x y : BitVec t.width) (p n j : Nat) :
    (insert t x y p n).getLsbD j =
      if p ≤ j ∧ j < p + n ∧ j < t.width then x.getLsbD (j - p) else y.getLsbD j := by
  induction n with
  | zero =>
    simp only [insert, List.range_zero, List.foldl_nil]
    split <;> first | rfl | omega
  | succ n ih =>
    simp only [insert, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    split
    · next hm =>
      rw [getLsbD_put, ih]
      by_cases h1 : j = p + n
      · subst h1
        by_cases h2 : p + n < t.width
        · simp [h2]
        · simp only [h2, and_false, ite_false]
      · have e : (j < p + (n + 1)) = (j < p + n) := by apply propext; omega
        simp only [h1, false_and, ite_false, e]
    · next hm =>
      rw [ih]
      have e : (p ≤ j ∧ j < p + (n + 1) ∧ j < t.width) = (p ≤ j ∧ j < p + n ∧ j < t.width) := by
        apply propext; unfold msb at hm; omega
      simp only [e]

theorem getLsbD_closed (t : DataType) (x y : BitVec t.width) (p n j : Nat) :
    (closed t x y p n).getLsbD j =
      if p ≤ j ∧ j < p + n ∧ j < t.width then x.getLsbD (j - p) else y.getLsbD j := by
  simp only [closed, mask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one]
  by_cases hw : j < t.width
  · simp only [hw, decide_true, Bool.true_and]
    by_cases h : p ≤ j ∧ j < p + n
    · have h2 : j - p < n := by omega
      have h3 : ¬ j < p := by omega
      simp [h, h2, h3]
    · have h' : ¬ (p ≤ j ∧ j < p + n ∧ True) := by simpa using h
      simp only [h', ite_false]
      by_cases h1 : j ≥ p
      · have h2 : ¬ j - p < n := by omega
        simp [h1, h2]
      · simp [h1]
  · simp [hw, BitVec.getLsbD_of_ge y j (by omega)]

/-- **The loop and the closed form give the same.** -/
theorem insert_eq_closed (t : DataType) (x y : BitVec t.width) (p n : Nat) :
    insert t x y p n = closed t x y p n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  rw [getLsbD_insert, getLsbD_closed]

theorem value_eq_closed (t : DataType) (x y : BitVec t.width) (c d : BitVec 32) :
    value t x y c d = closed t x y (pos c) (len d) :=
  insert_eq_closed t x y (pos c) (len d)

/-- `c` or `d`, read as `.u32`, is above 255, with `.b64`: the device reads them as unsigned
32-bit numbers, all of their bits, where the semantics keeps their low 8 bits
(`docs/deviations.md`, D25). `bfi.b64` of `0xdeadbeefcafef00d` into `0x0123456789abcdef`
at `0x100` (in a register) with length 8 gives `b` on the device, where the section inserts
at 0 and gives `0x0123456789abcd0d`. With values 0..255 the device gives the section's
result. A constant `c` or `d` is in 0..255 (`fieldConstant`), so only a register can be
above 255. -/
def outside (t : DataType) (p n : BitVec 32) : Bool :=
  t.width == 64 && (decide (255 < p.toNat) || decide (255 < n.toNat))

/-- Why a program stops where `outside` holds. -/
def outsideReason : String :=
  "bfi: c or d of .b64 above 255 (docs/deviations.md, D25)"

/-- The program: `a`, `b`, `c` and `d` are read, and the result is written to the
destination; with `.b64`, where `c` or `d` is above 255, the model has no meaning for the
instruction (D25). -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  let p ← Sem.read fieldType f.c
  let n ← Sem.read fieldType f.d
  if outside f.t p n then Sem.unsupported outsideReason
  else do
    Sem.write f.t f.dst (value f.t x y p n)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `bfi` does.** If `a` reads as `x`, `b` as `y`, `c` as `p` and `d` as `n`, with
`.b64` `p` and `n` within 0..255, and the destination can be written, the program has one
behaviour: the destination is set to `x` inserted into `y` at `p` with the length `n`,
nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {dc : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y : BitVec f.t.width} {p n : BitVec 32}
    (ha : Interp.Reads dc id f.t f.a s x) (hb : Interp.Reads dc id f.t f.b s y)
    (hc : Interp.Reads dc id fieldType f.c s p) (hd : Interp.Reads dc id fieldType f.d s n)
    (hin : outside f.t p n = false) (hw : Interp.Writes dc id f.t f.dst s) :
    Interp.Behaves dc id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x y p n) s)) := by
  show Interp.Behaves dc id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind
    fun y => (Sem.read fieldType f.c).bind fun p => (Sem.read fieldType f.d).bind fun n =>
    if outside f.t p n then Sem.unsupported outsideReason
    else (Sem.write f.t f.dst (value f.t x y p n)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hd.behaves_bind]
  simp only [hin, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **`bfi.b64` with `c` or `d` above 255 has no meaning in the model** (D25): if the
sources read as `x`, `y`, `p` and `n` and one of `p` and `n` is above 255 with `.b64`, the
program stops as unsupported, with `outsideReason`, and changes nothing. -/
theorem behaves_exec_outside {dc : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y : BitVec f.t.width} {p n : BitVec 32}
    (ha : Interp.Reads dc id f.t f.a s x) (hb : Interp.Reads dc id f.t f.b s y)
    (hc : Interp.Reads dc id fieldType f.c s p) (hd : Interp.Reads dc id fieldType f.d s n)
    (hout : outside f.t p n = true) :
    Interp.Behaves dc id (exec f) s (.error (.unsupported outsideReason)) := by
  show Interp.Behaves dc id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind
    fun y => (Sem.read fieldType f.c).bind fun p => (Sem.read fieldType f.d).bind fun n =>
    if outside f.t p n then Sem.unsupported outsideReason
    else (Sem.write f.t f.dst (value f.t x y p n)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hd.behaves_bind]
  simp only [hout, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- With `.b32` the model has a meaning for every `c` and `d`. -/
theorem outside_of_width {t : DataType} (h : t.width = 32) (p n : BitVec 32) :
    outside t p n = false := by
  simp [outside, h]

end Bfi

end Instructions

end PTX
