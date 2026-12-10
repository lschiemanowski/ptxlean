module

public import PTXLean.Instructions.Tanh
public import PTXLean.Instructions.Sin
public import PTXLean.Instructions.Half

/-!
# `tanh`, half precision (9.7.4.9)

```
tanh.approx.f16    d, a;
tanh.approx.f16x2  d, a;
tanh.approx.bf16   d, a;
tanh.approx.bf16x2 d, a;
```

"Take hyperbolic tangent value of a." For `.f16x2` and `.bf16x2`, "each of the half-word
operands are operated in parallel and the results are packed appropriately".

| Form | | How it was checked |
|---|---|---|
| `tanh.approx.f16`, as a set of results | defined | against an RTX 5090, the module assembled by `ptxas -O0`: every one of the 65,536 operands (`scripts/probes/tanh-half.py`, a loop on the device), each result within the bound by the probe's reference (`mpmath`, not the model); 4,114 of them recorded in `Tests/Instructions/TanhHalfVectors.lean` and checked there by the kernel; all evaluated by the model, by hand (`scripts/probes/tanh-half-model.lean`); the 435 cases of the probe for operands and destinations; random programs, where the oracle is answered with the device's result |
| `tanh.approx.f16x2` | defined: the same, element by element | the same: every one of the 65,536 values of element 0 beside a negative subnormal number in element 1 (`0x8001`), every one of element 1 beside a negative signalling NaN in element 0 (`0xfc05`), every one in both elements at once, and a grid of 21 kinds of element against the same 21 (`abs-half.py`'s `kinds`); in every result each element is what `.f16` gives for its value (the probe fails otherwise); 1,948 recorded and checked by the kernel |
| `tanh.approx.bf16`, `tanh.approx.bf16x2` (PTX 7.8, `sm_90`) | defined: the same, in the format with 8 exponent bits, with the bound `2^-8`; but for an element `±0x3f3f` | the same (`0xff85` the NaN beside element 1); 4,114 and 1,954 recorded |
| an element `0x3f3f` or `0xbf3f` (`±0.74609375`) of `.bf16` or `.bf16x2` | **refused** at run time (`unsupported`, `deviates`): the device gives `0x3f21` (`0xbf21`), `2^-8 + 2.5 · 10^-7` from `tanh x`, outside the bound (`docs/deviations.md`, D34) | the probe records it, in both types and both elements, at `-O0` and `-O3` |
| sources and destinations: registers of the types the section lists (`.f16` and `.b16` for `.f16`; `.f16x2` and `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for each of the four forms: each register type as the source and as the destination, components `.x` and `.y` of a `.v2` and `.z` and `.w` of a `.v4` register of each of those types as the source (without a guard, under one that holds and one that does not) and as the destination without a guard; random programs (the registers of the fuzzer's pool that the type takes, and components of its vector register for the packed types, as the source and as the destination) |
| a guard, with a register as destination, also the source | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for the four forms and each register type |
| no `.approx`; `.ftz`; a rounding modifier, `.sat`, `.relu`, `.satfinite`, `.full`, `.cc`; two types, or a bit-size type; a constant as the source (a hexadecimal, a `0f` and a decimal one, for each of the four types); a register or a component of another type; a vector; the bit bucket as destination; a special register as the source; one or three operands | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`, the cases `tanhh-`; `tanhh-m-*` are the whole matrix of a declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64` register and of a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32` against the four types, as the source and as the destination: `ptxas` takes exactly what the section lists) |
| the type before `.approx`; `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section has `.approx` once and before the type and no other modifier, and its operands are registers (`units/9.7.4.9.marks`) |

**The operand types.** "For `.f16` instruction type, operands `d` and `a` have `.f16` or `.b16`
type. For `.f16x2` instruction type, operands `d` and `a` have `.f16x2` or `.b32` type. For
`.bf16` instruction type, operands `d` and `a` have `.b16` type. For `.bf16x2` instruction type,
operands `d` and `a` have `.b32` type": the list of the section of half-precision `abs`
(9.7.4.6), `Half.operandTypesAbs`, checked by `Half.registersFitIn` (the name of the list is
that unit's; this section has the same one). `ptxas` takes exactly this list.

**The result.** "Take hyperbolic tangent value of a", "implements an approximate hyperbolic
tangent in the target format", and "The maximum absolute error for `.f16` type is `2^-10.987`.
The maximum absolute error for `.bf16` type is `2^-8`" (the superscripts are lost in the text
of the spec). The spec gives a bound and not a result, so an element has a set of results,
`allowed`, and the oracle chooses one value for the whole destination, every element in it
(`result`), as for `tanh.approx.f32`:

* **the table of the section** for the special operands is part of the definition, exactly:
  `-Inf` gives `-1.0`, `-0.0` gives `-0.0`, `+0.0` gives `+0.0`, `+Inf` gives `1.0`, a NaN
  gives a NaN (which NaN is the oracle's);
* **for a number `x`**, a number or a zero `r` of the format with `|r - tanh x| ≤ E`, `E` the
  bound of the type, as `Sin.lean` has it for its absolute bound (`Sin.within`, without
  `.ftz`): the bound is absolute, so there is no rule about the sign of the result, and a zero
  of either sign is a result where `0` is within the bound. "The subnormal numbers are
  supported": there is no `.ftz`, and a subnormal operand or result is a number like any
  other.

**The bounds.** `2^-8` is rational. `2^-10.987` is not, and is replaced by the least
`m · 2^-40` above it, `errF16 = 541730471 · 2^-40` (`errF16_above`, `errF16_close`, checked by
the kernel as powers of integers): above it by `2^-43.596`, `1.53` parts in `10^10`.

**How the model knows `tanh x`**: by the enclosure of `tanh.approx.f32` (`Enclosure.tanh`),
which is narrow enough here: on every one of the 31,743 positive numbers of `.f16` and the
32,639 of `.bf16`, it is at most `2^-82` wide absolutely and `2^-66` relative to `x`
(`scripts/probes/tanh-half-width.lean`, the model's own definition evaluated by hand: the
largest absolute width has `⌊log2⌋ = -83` in each format, at `0x00ff` in `.f16` and `0x377f` in
`.bf16`, in the branch of the series), against a bound of `2^-10.987` or `2^-8`. A result is
allowed if it is within the implemented bound (`errF16`, or `2^-8`) of a point of the
enclosure, `[lo - E', hi + E']`. So the model allows what the text allows, and more by two
excesses, both on the safe side: the excess of the rounded bound (`2^-43.596` for `.f16`, none
for `.bf16`) and the width of the enclosure. On these formats neither admits a result: the
probe's reference finds, over every number `x` of each format, no number of the format at a
distance from `tanh x` between `E` and `E` plus those excesses (the nearest is beyond them by at
least `2^-29.7` in `.f16`, at `0x2ca3`, and `2^-133` in `.bf16`, at `0x0001`). With that, and
given that the enclosure holds `tanh x` (the proof owed to the library over the reals,
`Instructions/Enclosure.lean`), the model allows on every operand of either format exactly the
results the text allows.

**The edges** (each in `Tests/Instructions/TanhHalf.lean`, found with the probe's reference):

* **A large `x`.** `1.0` is a result from `0x4428` (4.156) on in `.f16` and from `0x4048` (3.125)
  in `.bf16`. The bound is absolute and the text does not say that the result is at most 1;
  but no number of either format above 1 is within the bound of any `tanh x < 1`: the next
  numbers above 1 are `1 + 2^-10` (`.f16`) and `1 + 2^-7` (`.bf16`), and the bounds are below
  `2^-10` and `2^-7`. So no result is above 1 in magnitude, and the model needs no rule for it
  (the upper end 1 of the enclosure cut off for `x ≥ 32` is inside, and harmless). For the
  largest numbers the results are `1.0` and the number below it, `0x3bff` and `0x3c00` in
  `.f16`, `0x3f7f` and `0x3f80` in `.bf16`. `+Inf` gives `1.0` exactly, by the table.
* **A small `x`.** For a tiny or subnormal `x` the bound is far above `|tanh x| ≈ |x|`: every
  number within `E` of `tanh x` is a result, a zero of either sign and numbers of the other sign
  among them. For the smallest subnormal number (`0x0001`) the results are the numbers from
  `0x9009` to `0x1009` (`±(2^-11 + 9 · 2^-21)`) in `.f16`, and from `0xbb7f` to `0x3b80` (`2^-8`)
  in `.bf16`; a zero is a result of a number up to `0x1009` and `0x3b80` in magnitude.
* There is no overflow and no infinity among the results of a number.

**What an RTX 5090 does** (`scripts/probes/tanh-half.py`, 2026-12-10, `ptxas -O0`; the same
verdicts with `-O3`, by hand). Every result of the 65,536 operands of `.f16` is within the
bound; the largest absolute error is `0.00049260470043...` (at `0x3e23`, `1.5341796875`,
result `0x3b49`, `0.91064453125`; `tanh x = 0.91113713595...`), below `2^-10.987 =
0.00049270099308...` itself by `9.63 · 10^-8`, and so not only below `errF16`: the device is at
the bound of the section. Of `.bf16` every result but those of `±0x3f3f` (D34) is within
`2^-8`; the largest error of the others is `2^-8` less `2.4 · 10^-7` (at `0x40ff`, 7.97, result
`0x3f7f`), and the largest of all is D34's, `2^-8 + 2.547 · 10^-7`, which is refused. No result of a number is a zero, none is
of the other sign, none is above 1 in magnitude; a subnormal operand gives itself, in every
one of the probe's 76,012 subnormal elements of `.f16` and 67,014 of `.bf16`. A NaN result is
`0x7fff` in both formats and in each element, for every NaN operand, quiet or signalling, of
either sign, with any payload (76,138 NaN elements of `.f16`, 67,140 of `.bf16`). In the packed
types, in every result of the probe's sweeps (each value of one element beside a fixed other,
either way round, and each value in both elements at once) and of the grid, each element is
what the scalar form gives for that element's value; the probe fails otherwise. That is what
was seen of the independence of the elements; pairs of two different values outside the grid
were not run. The model does not have the device's function, and
leaves the NaN to the oracle: another device may differ.

**What is kernel-checked.** The kernel needs about 5 to 11 ms for one element (the enclosure),
so the 525,397 results of the probe would take some 70 minutes of each build. Recorded and
checked by the kernel are 12,130 of them (`scripts/probes/tanh-half-vectors.py` says which:
every 16th operand of the scalar types and the 16 of the largest error, every 128th of the
packed sweeps, the grids, the cases), about two minutes; the probe's reference checks all of
them against the text, and `scripts/probes/tanh-half-model.lean` evaluates the model on all of
them (by hand, 2026-12-10: "525397 of 525397 results of the device are allowed by the model").

**What the random programs show.** The harness of the fuzzer answers the oracle as the device
does (`Harness/InstrFuzz.lean`): the module for the GPU logs the result of every `tanh` that
runs, all elements in one entry, the model is run with that log as the answers, and a result
the model does not allow stops the comparison. A source element `±0x3f3f` of a `.bf16` form is
made `±0x3f3e` just before (`genTanhHalf`; D34).

**Versions and targets.** "Introduced in PTX ISA version 7.0. `tanh.approx.{bf16/bf16x2}`
introduced in PTX ISA version 7.8"; "Requires `sm_75` or higher. `tanh.approx.{bf16/bf16x2}`
requires `sm_90` or higher". The `.f16` forms name `f16Feature` (PTX 7.0, `sm_75`), the `.bf16`
forms one each (`bf16Feature`, `bf16x2Feature`, PTX 7.8, `sm_90`), beside the feature of their
type. `scripts/probes/gating.py` has the cases `tanh-f16`, `tanh-f16x2`, `tanh-bf16`,
`tanh-bf16x2`, on its grid of 18 versions and 9 targets: `ptxas` agrees with the model on each
of the 648 (`--model`), `sm_75` with PTX 7.0 among them; `Tests/Instructions/Gating.lean` checks
`tanh-f16` and `tanh-bf16x2` on a part of it. That targets below `sm_75` and versions below 6.3
do not have the instruction is from the text only: this `ptxas` has neither.

**The other instruction with this opcode.** `tanh` of single precision (9.7.3.22) claims every
`tanh` that names `.f32` or no half-precision type (`Tanh.claims`); this file claims the rest,
which name a half-precision type and not `.f32`.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). What the
half-precision instructions share is in `Instructions/Half.lean`.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace TanhHalf

/-- `tanh.approx.t dst, a`. -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The instruction is half-precision `tanh`: a `tanh` that `tanh` of single precision
(`Tanh.claims`: it names `.f32`, or no half-precision type) does not claim. So it names a
half-precision type and not `.f32`. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "tanh" && !Tanh.claims i

/-- The operands of the form can be read and written with its type, which is one of the
four. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

The syntax is `tanh.approx.type`: `.approx` once and first, then the type, and nothing
else. The operands are registers of the types this section lists, which are those of the
section of `abs` (`Half.operandTypesAbs`: for `.f16x2` an `.f16x2` register too), or
components of vector registers of those types. A component as destination is defined
without a guard; under a guard it is not: where the guard does not hold the device writes
the first component into the others (`docs/deviations.md`, D1). There is no `.sat`, so D2
does not arise. -/
def parse (i : LInstr) : Except DecodeError Form :=
  if (i.mods.filter (· == "approx")).length > 1 then invalid "tanh: a modifier twice"
  else if !i.mods.contains "approx" then invalid "tanh: the modifier .approx is required"
  else
    match i.mods, i.operands.mapM atom? with
    | ["approx", name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "tanh: not a type"
      | some t =>
        if !Half.types.contains t then invalid "tanh: a type the instruction does not have"
        else if !Half.registersFitIn Half.operandTypesAbs t dst [a] then
          invalid "tanh: an operand does not fit the type"
        else
          match Half.componentRefusal "tanh" i.guarded false dst with
          | some why => unsupported why
          | none     => .ok ⟨t, dst, a⟩
    | ["approx", _], _ =>
      invalid "tanh: a destination and a source, each a register, are expected"
    | _, _ => invalid "tanh: the modifiers are .approx and then the type, and nothing else"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `tanh.approx.f16` and `tanh.approx.f16x2` (PTX 7.0, `sm_75`). -/
def f16Feature : Feature := ⟨"tanh.approx.f16"⟩

/-- The feature of `tanh.approx.bf16` (PTX 7.8, `sm_90`). -/
def bf16Feature : Feature := ⟨"tanh.approx.bf16"⟩

/-- The feature of `tanh.approx.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16x2Feature : Feature := ⟨"tanh.approx.bf16x2"⟩

/-- What the form needs to be available: its type, and the instruction with that type.
"Introduced in PTX ISA version 7.0. `tanh.approx.{bf16/bf16x2}` introduced in PTX ISA
version 7.8"; "Requires `sm_75` or higher. `tanh.approx.{bf16/bf16x2}` requires `sm_90` or
higher". -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .bf16 then [bf16Feature] else if f.t == .bf16x2 then [bf16x2Feature]
     else [f16Feature])

/-! ## The bounds of the section

"The maximum absolute error for `.f16` type is `2^-10.987`. The maximum absolute error for
`.bf16` type is `2^-8`" (the superscripts are lost in the text of the spec). `2^-8` is
rational. `2^-10.987` is not, and is replaced by the least rational `m · 2^-40` with an
integer `m` that is at least it, `541730471 · 2^-40`, so that the model allows at least what
the text allows. The theorems below check by the kernel, as powers of integers, that it is
at least the bound and that `m - 1` would not be (`errF16_above`), and that it is at most the
bound times `1 + 2^-32` (`errF16_close`). It is above the bound by `2^-43.60` absolutely
(`1.53` parts in `10^10` of it). -/

/-- `2^-10.987` from above: `541730471 · 2^-40`. -/
def errF16 : Rat := 541730471 * pow2 (-40)

/-- `2^-8`, exactly. -/
def errBf16 : Rat := pow2 (-8)

/-- `(541730471 · 2^-40)^1000 ≥ 2^-10987`, that is `541730471^1000 ≥ 2^29013`, and not so
for one less. -/
theorem errF16_above :
    2 ^ 29013 ≤ (541730471 : Nat) ^ 1000 ∧ (541730470 : Nat) ^ 1000 < 2 ^ 29013 := by
  decide +kernel

/-- `541730471 · 2^-40 ≤ 2^-10.987 · (1 + 2^-32)`: to the thousandth power and multiplied by
`2^72000`, `541730471^1000 · 2^32000 ≤ 2^29013 · (2^32 + 1)^1000`. -/
theorem errF16_close :
    (541730471 : Nat) ^ 1000 * 2 ^ 32000 ≤ 2 ^ 29013 * (2 ^ 32 + 1) ^ 1000 := by
  decide +kernel

/-- The bound of the type: of `.f16` and `.f16x2`, and of `.bf16` and `.bf16x2`. -/
def bound (t : DataType) : Rat := if Half.brain t then errBf16 else errF16

/-! ## The results -/

/-- The results `tanh.approx` may give for the value `a` of one element, with the absolute
bound `e`: the table of the section for the special operands, `-1` for `-Inf`, the zero
itself for a zero, `+1` for `+Inf`, a NaN for a NaN; and for a number `x`, a result within
`e` of some point of the enclosure `[lo, hi]` of `tanh x` (`Enclosure.tanh`), that is in
`[lo - e, hi + e]`: a number, or a zero of either sign where `0` is in it (`Sin.within`,
without `.ftz`); no infinity and no NaN. The bound is absolute, so there is no rule about the
sign: near `0` numbers of the other sign than `x` are allowed, and so are both zeros. -/
def allowed (fmt : FloatFormat) (e : Rat) (a r : FVal) : Bool :=
  match a with
  | .nan      => r.isNaN
  | .inf neg  => r == .finite (if neg then -1 else 1)
  | .zero neg => r == .zero neg
  | .finite x =>
    let c := Enclosure.tanh x
    Sin.within fmt false (c.1 - e) (c.2 + e) r

/-- The bits `b` are a result the model allows for the operand `a`: each element of `b` is
one of the results allowed for the same element of `a` (element 0 in the low 16 bits). A
type whose elements are as wide as their stride, as the four of this section, has no padding
(`Bits.pack_lane`), and the test of it, which goes bit by bit, is not made then. -/
def allows (f : Form) (a b : BitVec f.t.width) : Bool :=
  match formatOf f.t with
  | some fmt =>
    ((List.range f.t.count).all fun i =>
      allowed fmt (bound f.t) (fmt.decode (f.t.lane a i)) (fmt.decode (f.t.lane b i))) &&
      (f.t.stride == f.t.elem.width || decide (f.t.Padded b))
  | none => false

/-- The operand has an element where the device is outside the bound of the section, and the
model does not define the instruction (`docs/deviations.md`, D34): an element `0x3f3f` or
`0xbf3f` (`±0.74609375`) of `.bf16` or `.bf16x2`, for which an RTX 5090 gives `0x3f21`
(`0xbf21`), `2^-8 + 2.5 · 10^-7` from `tanh x`. -/
def deviates (f : Form) (a : BitVec f.t.width) : Bool :=
  Half.brain f.t && (List.range f.t.count).any fun i => (f.t.lane a i).toNat % 2 ^ 15 == 0x3f3f

/-- Write the result for the bits of the operand: a value the oracle chooses among those
allowed, one answer for the instruction, every element in it; not defined where the device
is outside the bound (`deviates`). -/
def result (f : Form) (a : BitVec f.t.width) : Prog Eff Unit :=
  if deviates f a then
    Sem.unsupported "tanh.approx: an element of .bf16 of ±0.74609375, where the device is \
      outside the bound of the section (D34)"
  else
    (Sem.choose (.bits f.t.width) fun bits => allows f a bits = true).bind fun bits =>
      Sem.write f.t f.dst bits

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (result f a).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

The instruction always asks the oracle: the destination is set to the answer, if `allows`
allows it, and an answer that is not allowed is no behaviour. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `tanh.approx` does in half precision.** For an operand the model defines (no
element is one of D34), the oracle is asked for the bits; if its answer is one of the
results allowed for the operand, the program has one behaviour: the
destination is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec {s s' : Exec} (f : Form) {x bits : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hdev : deviates f x = false) (hok : allows f x bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  simp only [hdev, Bool.false_eq_true, ↓reduceIte]
  rw [Prog.bind_assoc, Interp.behaves_choose_bind hask hok, (hw.of_ask hask).behaves_bind]
  exact Interp.behaves_pure _ _

/-- For an operand the model defines, an answer of the oracle that is not allowed for it is
no behaviour of `tanh.approx`. -/
theorem not_behaves_exec {s s' : Exec} (f : Form) {x bits : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hdev : deviates f x = false) (hok : allows f x bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  simp only [hdev, Bool.false_eq_true, ↓reduceIte]
  rw [Prog.bind_assoc]
  exact Interp.not_behaves_choose_bind hask (by simp [hok]) _ out

end Laws

end TanhHalf

end Instructions

end PTX
