module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `trace.mark` (9.7.21.6)

What the decoder of `PTXLean/Instructions/TraceMark.lean` says, with one example for each
case on `trace.mark` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); from which version and on which
targets the instruction is there; and a kernel, stepped.

All of it is from the spec only. `trace.mark` is from PTX 9.5 and `sm_107f`, and the
`ptxas` of CUDA 13.2, which takes `.version 9.2` at most, refuses every case ("Not a name
of any known instruction: 'trace.mark'"): the cases record that. Those the decoder accepts
are marked `NEWER`, and those it refuses by name, an event-label, `PART`. Nothing was run on
the device.
-/

namespace PTX.Tests.Instructions.TraceMark

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- `trace.mark` with these modifiers after `.mark`. -/
def tm (mods : List String) (ops : List Operand) (guard : Option Guard := none) : Stmt :=
  ins "trace" ("mark" :: mods) ops guard

def notP (name : String) : Operand := .atom (.not name)

/-! ### Modifiers and the event-id

"`event-id` ... must be an immediate non-negative integer in the range [0..4095]". -/

-- trace-mark-event: NEWER
example : verdict (tm [] [n 0]) = .accepted := by decide +kernel
-- trace-mark-event-max: NEWER
example : verdict (tm [] [n 4095]) = .accepted := by decide +kernel
-- trace-mark-event-4096
example : verdict (tm [] [n 4096]) = .invalid := by decide +kernel
-- trace-mark-event-negative
example : verdict (tm [] [neg 1]) = .invalid := by decide +kernel
-- trace-mark-event-register
example : verdict (tm [] [r "%r"]) = .invalid := by decide +kernel
-- trace-mark-event-float
example : verdict (tm [] [dec 1.5]) = .invalid := by decide +kernel
-- trace-mark-no-event
example : verdict (tm [] []) = .invalid := by decide +kernel
-- trace-mark-no-mark
example : verdict (ins "trace" [] [n 1]) = .invalid := by decide +kernel
-- trace-mark-u32
example : verdict (tm ["u32"] [n 1, r "%r"]) = .invalid := by decide +kernel
-- trace-mark-b16
example : verdict (tm ["b16"] [n 1, r "%bh"]) = .invalid := by decide +kernel
-- trace-mark-two-sizes
example : verdict (tm ["b32", "b64"] [n 1, r "%br"]) = .invalid := by decide +kernel
-- trace-mark-size-first
example : verdict (tm ["b32", "cond"] [n 1, r "%p", r "%br"]) = .invalid := by decide +kernel
-- trace-mark-cond-twice
example : verdict (tm ["cond", "cond"] [n 1, r "%p"]) = .invalid := by decide +kernel
-- trace-mark-sync
example : verdict (tm ["sync"] [n 1]) = .invalid := by decide +kernel

-- a constant expression is folded: `(4096-1)` is 4095, `(4095+1)` is 4096
example : (verdict (tm [] [.const (.bin .sub (.int 4096) (.int 1))]),
    verdict (tm [] [.const (.bin .add (.int 4095) (.int 1))])) = (.accepted, .invalid) := by
  decide +kernel

/-! ### The payload

"The size for the payload operand is specified by `.payload_size` modifier and must be
32-bit or otherwise 64-bit": a source of the type `.b32` or `.b64` (5.2.1). -/

-- trace-mark-b32-payload: NEWER
example : verdict (tm ["b32"] [n 1, r "%br"]) = .accepted := by decide +kernel
-- trace-mark-b64-payload: NEWER
example : verdict (tm ["b64"] [n 2, r "%bd"]) = .accepted := by decide +kernel
-- trace-mark-u32-payload: NEWER
example : verdict (tm ["b32"] [n 1, r "%r"]) = .accepted := by decide +kernel
-- trace-mark-f32-payload: NEWER
example : verdict (tm ["b32"] [n 1, r "%f"]) = .accepted := by decide +kernel
-- trace-mark-u64-payload: NEWER
example : verdict (tm ["b64"] [n 1, r "%d"]) = .accepted := by decide +kernel
-- trace-mark-constant-payload: NEWER
example : verdict (tm ["b32"] [n 1, n 7]) = .accepted := by decide +kernel
-- trace-mark-component-payload: NEWER
example : verdict (tm ["b32"] [n 1, sel "%v" 0]) = .accepted := by decide +kernel
-- trace-mark-size-no-payload: NEWER; the syntax block writes it
example : verdict (tm ["b32"] [n 3]) = .accepted := by decide +kernel
-- trace-mark-payload-no-size
example : verdict (tm [] [n 1, r "%br"]) = .invalid := by decide +kernel
-- trace-mark-b32-wide-payload
example : verdict (tm ["b32"] [n 1, r "%bd"]) = .invalid := by decide +kernel
-- trace-mark-b64-narrow-payload
example : verdict (tm ["b64"] [n 1, r "%br"]) = .invalid := by decide +kernel
-- trace-mark-predicate-payload
example : verdict (tm ["b32"] [n 1, r "%p"]) = .invalid := by decide +kernel
-- trace-mark-not-payload
example : verdict (tm ["b32"] [n 1, notP "%p"]) = .invalid := by decide +kernel
-- trace-mark-special-register-payload
example : verdict (tm ["b32"] [n 1, r "%laneid"]) = .invalid := by decide +kernel
-- trace-mark-vector-payload
example : verdict (tm ["b64"] [n 1, r "%vb"]) = .invalid := by decide +kernel
-- trace-mark-address-payload
example : verdict (tm ["b64"] [n 1, .brackets [.atom (.ident "%d")]]) = .invalid := by
  decide +kernel
-- trace-mark-too-many
example : verdict (tm ["b32"] [n 1, r "%br", r "g", r "g"]) = .invalid := by decide +kernel

/-! ### `.cond` and its predicate

"If specified, the event generation is conditional to the evaluation of the predicate
operand": `{!}predicate`, a predicate register, its complement, or an integer constant
("integer constants may be used as predicates", 4.5.3). -/

-- trace-mark-cond: NEWER
example : verdict (tm ["cond"] [n 1, r "%p"]) = .accepted := by decide +kernel
-- trace-mark-cond-negated: NEWER
example : verdict (tm ["cond"] [n 1, notP "%p"]) = .accepted := by decide +kernel
-- trace-mark-cond-b64: NEWER; the third example of the section, without the event-label
example : verdict (tm ["cond", "b64"] [n 2, notP "%p", r "%bd"]) = .accepted := by
  decide +kernel
-- trace-mark-cond-no-predicate
example : verdict (tm ["cond"] [n 1]) = .invalid := by decide +kernel
-- trace-mark-cond-register
example : verdict (tm ["cond"] [n 1, r "%r"]) = .invalid := by decide +kernel
-- trace-mark-cond-constant: NEWER; non-zero is True (4.5.3)
example : verdict (tm ["cond"] [n 1, n 1]) = .accepted := by decide +kernel
-- trace-mark-cond-zero: NEWER; zero is False (4.5.3)
example : verdict (tm ["cond"] [n 1, n 0]) = .accepted := by decide +kernel
-- trace-mark-cond-constant-payload: NEWER
example : verdict (tm ["cond", "b32"] [n 1, n 1, r "%br"]) = .accepted := by decide +kernel
-- trace-mark-cond-float
example : verdict (tm ["cond"] [n 1, dec 1.5]) = .invalid := by decide +kernel
-- trace-mark-not-without-cond
example : verdict (tm [] [n 1, notP "%p"]) = .invalid := by decide +kernel

-- `.cond.b32` with a payload, and a predicate that is a payload's register is not one
example : (verdict (tm ["cond", "b32"] [n 4095, r "%p2", r "%br"]),
    verdict (tm ["cond", "b32"] [n 1, r "%br", r "%br"])) = (.accepted, .invalid) := by
  decide +kernel

/-! ### The event-label

It must be "declared using `.metadata_label`" in the module's `.metadata_section`, which the
syntax of the model does not keep. A name the module declares as something else reaches the
decoder, which refuses it by name; a name nothing declares stops at linking. -/

-- trace-mark-label-variable: PART
example : verdict (tm [] [n 0, r "g"]) = .undefined := by decide +kernel
-- trace-mark-label-function: PART
example : verdict (tm ["b32"] [n 1, r "%br", r "inc"]) = .undefined := by decide +kernel
-- trace-mark-label-kernel: PART
example : verdict (tm ["cond", "b64"] [n 2, notP "%p", r "%bd", r "k"]) = .undefined := by
  decide +kernel
-- trace-mark-label-undeclared: the name of the section's first example, declared nowhere
example : verdict (tm [] [n 0, r "event_label1"]) = .unlinked := by decide +kernel
-- trace-mark-label-register
example : verdict (tm ["b32"] [n 1, r "%br", r "%r"]) = .invalid := by decide +kernel
-- trace-mark-label-offset
example : verdict (tm [] [n 0, .atom (.sum "g" (.int 4))]) = .invalid := by decide +kernel
-- trace-mark-label-offset-zero: PART; linked as `g`, so refused by name where the spec makes
-- it invalid (`TraceMark.lean`, the event-label)
example : verdict (tm [] [n 0, .atom (.sum "g" (.int 0))]) = .undefined := by decide +kernel
-- trace-mark-label-offset-zero-unsigned: `g+0U` has an offset of another type, told apart
example : verdict (tm [] [n 0, .atom (.sum "g" (.int 0 true))]) = .invalid := by decide +kernel
-- trace-mark-label-after-bad-payload: the payload is checked first
example : verdict (tm ["b32"] [n 1, r "%bd", r "g"]) = .invalid := by decide +kernel

-- a label of the code, too, is refused by name
example : verdictOf [.label "L", tm [] [n 0, r "L"]] = .undefined := by decide +kernel

/-! ### Guards -/

-- trace-mark-guard: NEWER
example : verdict (tm ["b32"] [n 1, r "%br"] (gd "%p")) = .accepted := by decide +kernel
-- trace-mark-guard-cond: NEWER
example : verdict (tm ["cond"] [n 0, r "%p"] (gd "%p2" true)) = .accepted := by decide +kernel

/-! ### What a form needs

"Introduced in PTX ISA version 9.5"; "supported on following family-specific
architectures: `sm_107f` or higher in the same family" (`TraceMark.feature`), checked here
with the feature table of the instruction set. -/

open PTX.Instructions in
example : (TraceMark.features ⟨0, none, none, none⟩) = [⟨"trace.mark"⟩] := by decide +kernel

/-- A kernel with the statement is valid for the version and the target. -/
def validOn (s : Stmt) (version : Version) (arch : Arch) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg pred "%p", reg b32 "%r", s, ret]] version
      with target := { arch } }).toOption.isSome

/-- A kernel with `trace.mark.cond.b32 1, %p, %r` is valid for the version and the target. -/
def traceOn (version : Version) (arch : Arch) : Bool :=
  validOn (tm ["cond", "b32"] [n 1, r "%p", r "%r"]) version arch

-- From PTX 9.5, on `sm_107f` and the higher targets of its family (`sm_107a`); not with
-- PTX 9.4, not on `sm_107` without the suffix, and not in another family.
example : (traceOn ⟨9, 5⟩ ⟨107, .f⟩, traceOn ⟨9, 5⟩ ⟨107, .a⟩, traceOn ⟨9, 4⟩ ⟨107, .f⟩,
    traceOn ⟨9, 5⟩ ⟨107, .base⟩, traceOn ⟨9, 5⟩ ⟨120, .f⟩, traceOn ⟨9, 5⟩ ⟨100, .f⟩,
    traceOn ⟨9, 2⟩ ⟨120, .base⟩)
    = (true, true, false, false, false, false, false) := by decide +kernel

-- trace-mark-version-9-5: NEWER; a module of PTX 9.5 for `sm_107f`, which this ptxas
-- refuses ("Unsupported .version 9.5; current version is '9.2'")
example : validOn (tm ["cond"] [n 1, notP "%p"]) ⟨9, 5⟩ ⟨107, .f⟩ = true := by decide +kernel

/-! ### A kernel, stepped

`trace.mark` changes nothing of the state of the model (`TraceMark.behaves_exec`): the body
runs to the same registers with it and with every `trace.mark` taken out.

```
0  mov.u32 %a, 5
1  trace.mark 0
2  add.u32 %a, %a, 1                 // 6
3  trace.mark.b32 7, %a
4  setp.eq.u32 %q, %a, 6             // true
5  trace.mark.cond.b64 4095, !%q, %d // the predicate is false: no event
6  @%q trace.mark.cond 1, %q
7  mul.lo.u32 %c, %a, 7              // 42
8  @!%q trace.mark.b32 2, %c         // not executed
```

The module is of PTX 9.5, for `sm_107f`. -/

def regs : List Stmt := [reg u32 "%a", reg u32 "%c", reg pred "%q", reg b64 "%d"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 5],
   tm [] [n 0],
   ins "add" ["u32"] [r "%a", r "%a", n 1],
   tm ["b32"] [n 7, r "%a"],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 6],
   tm ["cond", "b64"] [n 4095, notP "%q", r "%d"],
   tm ["cond"] [n 1, r "%q"] (gd "%q"),
   ins "mul" ["lo", "u32"] [r "%c", r "%a", n 7],
   tm ["b32"] [n 2, r "%c"] (gd "%q" true)]

/-- The body without `trace.mark`. -/
def bodyWithout : List Stmt :=
  body.filter fun
    | .instr i => i.opcode != "trace"
    | _ => true

/-- The registers `%a` and `%c` after the statements, run by one thread; nothing if the
module is not valid or a step stops. -/
def results (stmts : List Stmt) : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule
    { modOf [kernel (regs ++ stmts ++ [ret])] ⟨9, 5⟩
      with target := { arch := ⟨107, .f⟩ } }).toOption.bind
    fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate stmts.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 2).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat

example : bodyWithout.length = 4 := by decide +kernel
example : results body = some [some 6, some 42] := by decide +kernel
example : results bodyWithout = some [some 6, some 42] := by decide +kernel

end PTX.Tests.Instructions.TraceMark
