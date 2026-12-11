module

public import PTXLean.Instructions.Common

/-!
# `trace.mark` (9.7.21.6)

```
trace.mark{.payload_size} event-id {, payload} {, event-label};
trace.mark.cond{.payload_size} event-id, {!}predicate {, payload} {, event-label};

.payload_size = { .b32, .b64 };
```

"`trace.mark` instruction creates and marks an event for performance monitoring." The
event record (a timestamp, the event-id and the payload) is for performance tools.

| Form | | Checked |
|---|---|---|
| `trace.mark id`, `trace.mark.b32 id`, `trace.mark.b64 id` | defined: does nothing to the state of the model, and goes on to the next instruction | from the spec only |
| `trace.mark.b32 id, a`, `trace.mark.b64 id, a`, `a` a register or a constant of 32 or 64 bits | defined: the same | from the spec only |
| `trace.mark.cond{.b32, .b64} id, {!}p {, a}`, `p` a predicate register, or an integer constant in place of `{!}p` | defined: the same | from the spec only |
| any of these with a guard | defined: the guard is the core's | from the spec only |
| any of these with an `event-label` | refused by name (`unsupported`), where the name reaches the decoder; see below | from the spec only |

**What it does.** The state of the model is the registers, the memory and what the threads
of a launch share; it has no event records and no profiler (`docs/coverage.md`, 2, the
row of 9.7.21: "nothing a program can see: time, and counters of the profiler"). So the program of every form is `pure .next`: nothing is read,
nothing is written, and the thread goes on (`behaves_exec`). That holds whether the
predicate of `.cond` is true ("for successful event creation, the predicate operand must
evaluate to True") or false ("the instruction results in no operation"): an event that is
not created and one that is created leave the model's state alike. The form keeps the
event-id, the predicate and the payload all the same, so that what was written is not lost.
"The performance tools may overwrite the event-id operand": that is the record's, not the
model's.

**The operands**, as the section states them:

* `event-id` "must be an immediate non-negative integer in the range [0..4095]": an integer
  constant, whose value the decoder reads (`Const.int?`; a constant expression is folded, so
  `(4096-1)` is 4095). A value outside, a negative one (its 64 bits are read as a number
  above the range), a floating-point constant, a register or any other operand is invalid.
* `.cond` takes `{!}predicate`: a predicate register, its complement, or an integer
  constant, since "integer constants may be used as predicates ... zero values are False and
  non-zero values are True" (4.5.3), as `setp`, `set` and `bar` take one where a predicate
  is asked. Anything else in that place is invalid (a register of another type, a
  floating-point constant), and so is a complement of a predicate anywhere else, or `.cond`
  without the predicate.
* `payload` has "the size specified by the `.payload_size` modifier", 32 or 64 bits. It is
  read as a source of the type the modifier names, by the ordinary rule of 5.2.1 (a
  register of a type of that size, or a constant that fits, `Sem.canRead`); the section
  says "dynamic event information" and does not restrict the operand further. A special
  register is not a source (chapter 10: they are "accessed through mov or cvt"). A payload
  without `.payload_size` has no size, and is invalid. `.payload_size` without a payload is
  a form the syntax block writes (`trace.mark{.payload_size} event-id`), and is accepted:
  the section gives the size of the event information as 12 bits then.
* The modifiers are `.mark`, then `.cond` if wanted, then `.b32` or `.b64` if wanted, each
  once, in that order; any other spelling, or another modifier, is invalid.

**The `event-label`.** It "selects the portion of `.metadata_section` that applies", and
"must be declared using `.metadata_label` in exactly one `.metadata` element within the PTX
`.metadata_section`". The syntax tree of the core has no metadata section: "metadata
sections" are among what it leaves out as "meaningless for execution", and the parser drops
them (`docs/design.md`, 6.1; `PTXLean/Core/Syntax/Module.lean`). `docs/design.md` (11, the
list decided 2026-12-04) and `docs/coverage.md` (5) put "`trace.mark` with a metadata
label" outside this version. So a label of the model's modules is declared nowhere, and
what is written in its place goes one of two ways:

* a name that nothing in scope declares stops at linking (`unknownName`), before the
  decoder: such a form is *outside this version, since it cannot be written in the model's
  syntax*, and the decoder cannot refuse it;
* a name that the module declares as something else (a variable, a function, the kernel, a
  label of the code) reaches the decoder resolved as that. Whether PTX keeps the names of
  `.metadata_label` apart from those, so that the same name could also be the label, the
  section does not say. The decoder does not call it invalid: it refuses it by name
  (`unsupported`, "an event-label"), after the other operands are checked.

A variable with an offset is not a name and cannot be a label: `g+4` is invalid. But
linking writes `g+0` as it writes `g`, the variable with the offset `0` of 64 bits
(`LAtom.var v (.s64 0)`), so the decoder cannot tell them apart: `trace.mark 0, g+0` is
refused by name like `trace.mark 0, g`, where the spec makes it invalid. An offset of
another type, `g+0U`, is told apart and is invalid.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
9.5"; "supported on following family-specific architectures: `sm_107f` or higher in the
same family": the feature `trace.mark`, `since 9 5 (.family 107)`. The types `.b32` and
`.b64` need nothing more.

**Not in Table 2.** The reserved instruction keywords of the spec (Table 2, which
`Instructions.opcodes` copies) do not list `trace`. The line of the decoder claims the
opcode `trace` all the same, since 9.7.21.6 is an instruction of the spec.

**What was run.** Nothing on the device, and nothing that `ptxas` could check: the `ptxas` of
CUDA 13.2 takes `.version 9.2` at most ("Unsupported .version 9.5; current version is
'9.2'") and, under 9.2, says of every form "Not a name of any known instruction:
'trace.mark'" (`scripts/probes/instructions.sh`, the cases on `trace.mark`, each with an
example in `Tests/Instructions/TraceMark.lean`). That it does not know `.metadata_section`
either is from a run by hand, not in the saved logs: on 2026-12-11, `ptxas -O0 -arch=sm_120`
on a module of PTX 9.2 for `sm_120` with the section `.metadata_section { .metadata_domain 1
.metadata 1 { "x", .b32 0, .metadata_label "l1", .metadata_index 1 } }` and an empty
kernel said "Parsing error near '.metadata_domain': syntax error". The test device, an RTX
5090, is `sm_120`, which is not of the family of `sm_107`. Everything here is from the spec
only.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace TraceMark

/-- A decoded instruction: the event-id, the predicate of `.cond` (a predicate register,
its complement or an integer constant), the type of `.payload_size`, and the payload. -/
structure Form where
  event   : Fin 4096
  cond    : Option LAtom
  size    : Option DataType
  payload : Option LAtom
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 9.5", "supported on following family-specific
architectures: `sm_107f` or higher in the same family". -/
def feature : Feature := ⟨"trace.mark"⟩

/-- The predicate of `.cond` and the payload can be read with their types. -/
def Form.typed (f : Form) : Bool :=
  f.cond.all (Sem.canRead .pred) &&
  match f.size, f.payload with
  | _, none        => true
  | some t, some a => Sem.canRead t a
  | none, some _   => false

/-- `.mark`, then `.cond` if wanted, then the `.payload_size` if wanted. -/
def modifiers : List String → Option (Bool × Option DataType)
  | ["mark"]                => some (false, none)
  | ["mark", "b32"]         => some (false, some .b32)
  | ["mark", "b64"]         => some (false, some .b64)
  | ["mark", "cond"]        => some (true, none)
  | ["mark", "cond", "b32"] => some (true, some .b32)
  | ["mark", "cond", "b64"] => some (true, some .b64)
  | _                       => none

/-- The event-id: "an immediate non-negative integer in the range [0..4095]". -/
def eventId : LAtom → Option (Fin 4096)
  | .imm c =>
    match c.int?.map (·.1.toNat) with
    | some k => if h : k < 4096 then some ⟨k, h⟩ else none
    | none   => none
  | _ => none

/-- `{!}predicate`: a predicate register, its complement, or an integer constant ("integer
constants may be used as predicates", 4.5.3). -/
def isPredicate : LAtom → Bool
  | .reg r none => r.type == ⟨.pred, 1⟩
  | .notReg _   => true
  | .imm c      => c.int?.isSome
  | _           => false

/-- A name the module declares as something other than a register: what an event-label
resolves to, if it reaches the decoder at all. A variable with an offset is none, but
`g+0` links as `g` does and cannot be told apart. -/
def isName : LAtom → Bool
  | .var _ off       => off == .s64 0
  | .func _          => true
  | .label _         => true
  | .branchTargets _ => true
  | .callTargets _   => true
  | .prototype _     => true
  | _                => false

/-- The payload, of the type of `.payload_size`. -/
def payload (size : Option DataType) (a : LAtom) : Except DecodeError LAtom :=
  match size with
  | none => invalid "trace.mark: a payload needs .b32 or .b64, which give its size"
  | some t =>
    if isValue a && Sem.canRead t a then .ok a
    else invalid "trace.mark: the payload is a register or a constant of the size of .b32 or .b64"

/-- The event-label: refused by name where it reaches the decoder. -/
def label {α : Type} (a : LAtom) : Except DecodeError α :=
  if isName a then
    unsupported "trace.mark: an event-label (a .metadata_label of the module's \
      .metadata_section, which the syntax of this version does not keep)"
  else invalid "trace.mark: the last operand is a payload or an event-label"

/-- The optional operands after the event-id (and the predicate): a payload, an
event-label, or both in that order. -/
def rest (size : Option DataType) : List LAtom → Except DecodeError (Option LAtom)
  | []     => .ok none
  | [a]    => if isName a then label a else (payload size a).map some
  | [a, l] => (payload size a).bind fun _ => label l
  | _      => invalid "trace.mark: too many operands"

/-- Which form an instruction is. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.opcode == "trace", modifiers i.mods, i.operands.mapM atom? with
  | false, _, _ => invalid "trace: the instruction is trace.mark"
  | true, none, _ =>
    invalid "trace.mark: the modifiers are .mark, then .cond if wanted, then .b32 or .b64 \
      if wanted"
  | true, some _, none => invalid "trace.mark: every operand is a single one"
  | true, some (_, _), some [] => invalid "trace.mark: the event-id is expected"
  | true, some (cond, size), some (e :: ops) =>
    match eventId e with
    | none => invalid "trace.mark: the event-id is an integer constant in [0..4095]"
    | some k =>
      if cond then
        match ops with
        | p :: ops' =>
          if !isPredicate p then
            invalid "trace.mark.cond: a predicate register, its complement or an integer \
              constant follows the event-id"
          else (rest size ops').map fun a => ⟨k, some p, size, a⟩
        | [] => invalid "trace.mark.cond: a predicate register, its complement or an integer \
            constant follows the event-id"
      else (rest size ops).map fun a => ⟨k, none, size, a⟩

/-- The instruction is `trace`. -/
def claims (i : LInstr) : Bool := i.opcode == "trace"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

def features (_ : Form) : List Feature := [feature]

/-- Nothing the model has changes: the event record is not a part of its state. -/
def exec (_ : Form) : Prog Eff Control := .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `trace.mark` does**: nothing to the state, and control goes on to the next
instruction, whether the predicate of `.cond` holds or not. -/
theorem behaves_exec {d : Decls} {id : ThreadId} (f : Form) (s : Exec) :
    Interp.Behaves d id (exec f) s (.ok (.next, s)) :=
  Interp.behaves_pure _ _

end TraceMark

end Instructions

end PTX
