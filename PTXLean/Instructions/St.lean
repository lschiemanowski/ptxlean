module

public import PTXLean.Instructions.Address

/-!
# `st` (9.7.10.11)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `st{.weak}{.ss}.type [a], b` for the fifteen types of the spec, in `.global`, `.local` and `.shared` space or with a generic address; `st.param` to a `.param` variable of the function, which passes an argument to a call or sets a return value (7.1; where it may stand is a rule on the module, `Instructions/Calls.lean`); `a` a variable or a 64-bit register, with an optional offset; `b` a register, a component of a vector register, or a constant | the other synchronizations and their scopes; cache operators, hints and a cache policy; the vector forms; `.shared::cluster`; `st.param` through a register, and `st.param` from a register wider than the type; a constant address, an array element; 32-bit addressing (`Instructions/Address.lean`) |

The source register may be wider than the type: its low bits are stored (9.4.1,
Table 28).

Where the bytes go is the kernel's to say (`Eff.store`). A store that faults is undefined
behaviour: bytes that are not allocated or are read-only, as constant memory and the
kernel parameters are, or an address that is not a multiple of the size (6.4.1).

Not defined because the toolchain does not do what the spec says (`docs/deviations.md`,
D6): `st.param` with a source register wider than the type. The spec says the low bits
are stored. With CUDA 13.2, if the assembler knows the register to hold a floating-point
constant, the device stores the number converted to the type: 3.0 in a `.b64` register
arrives as the integer 3 through `st.param.u32`
(`scripts/probes/param-store.ptx`). A store to other memory, and a store of the same
width, are not affected.

Follows `ptxas` where it is narrower than the text of the spec: a special register is not
a source; an instruction without a state space does not take a `.const` variable, as the
one with `.const` does not exist ("stores to const memory are illegal").

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/St.lean`); the program against an RTX 5090 on
random programs (`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace St

/-- `st.space.t [addr], src`; without `space` the address is generic. -/
structure Form where
  space : Option StateSpace
  t     : DataType
  addr  : Addr
  src   : LAtom
  /-- What the way the instruction is written needs to be available, beyond its type. -/
  needs : List Feature
deriving DecidableEq, Repr

/-- The source can be read with the type, and the address computed. -/
def Form.typed (f : Form) : Bool := Sem.canRead f.t f.src .wide && f.addr.typed

/-- The source is a register, or a component of one, that has more bits than the type. -/
def wider (t : DataType) : LAtom → Bool
  | .reg r _ => decide (t.width < r.type.base.width)
  | _        => false

/-- The data operand of a vector form: a list in braces, or a whole vector register. -/
def isVectorOperand : LOperand → Bool
  | .braces _ => true
  | .atom a   => isVector a
  | _         => false

/-- Which form an instruction is, if it is one that is defined. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (Quals.of true i.mods).bind fun q =>
    let policy := i.operands.length == 3 && i.mods.contains "L2::cache_hint"
    if !(i.operands.length == 2 || policy) then invalid "st: an address and a source are expected"
    else
      match i.operands with
      | a :: b :: _ =>
        (Addr.of a).bind fun addr =>
          if q.space == some .const then invalid "st: stores to constant memory are illegal"
          else if q.entry then invalid "st: a kernel parameter is not written"
          else if q.space != some .param && !addr.goesWith q.space then
            invalid "st: the state space does not go with the address"
          else if q.space == some .param && !(match addr with
              | .var v _ => v.scope == .function && v.space == .param
              | .reg _ _ => true) then
            invalid "st.param: a .param variable of the function is expected"
          else if q.vector then
            if isVectorOperand b then unsupported "st: the vector forms"
            else invalid "st: a vector is expected as source"
          else
            match b with
            | .atom src =>
              if !isValue src then invalid "st: the source is not a register or a constant"
              else if !Sem.canRead q.type src .wide then
                invalid "st: the source does not fit the type"
              else if policy then unsupported "st: a cache policy"
              else if let some why := q.other then unsupported ("st: " ++ why)
              else if q.space == some .param && !(addr matches .var _ _) then
                unsupported "st.param through a register"
              else if q.space == some .param && wider q.type src then
                unsupported "st.param: a source register wider than the type"
              else if cfg.addressSize != .a64 then unsupported "st: 32-bit addressing"
              else .ok ⟨q.space, q.type, addr, src, q.needs⟩
            | _ => invalid "st: the source is not a register or a constant"
      | _ => invalid "st: an address and a source are expected"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

/-- What the form needs to be available: its type, and what its spelling needs. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ f.needs

def exec (f : Form) : Prog Eff Control := do
  let v ← Sem.read f.t f.src .wide
  let (acc, a) ← f.addr.eval f.space
  Sem.store acc f.t a v
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does -/

section Laws

variable {β : Type} {d : Decls} {id id' : ThreadId}

/-- **What `st` does.** If the source reads as `v`, the address evaluates to an access and
an address, and a value can be stored there, the program has one behaviour: `v` is stored,
nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {acc : Access} {a : Nat} {v : BitVec f.t.width}
    (hr : Interp.Reads d id f.t f.src s v .wide)
    (he : Addr.EvalsTo d id f.space false f.addr s acc a)
    (hs : Interp.Stores d id acc f.t a s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.storeAt id acc f.t a v s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.src .wide).bind fun v =>
    (f.addr.eval f.space).bind fun r => (Sem.store r.1 f.t r.2 v).bind fun _ =>
      Prog.pure Control.next) s _
  rw [hr.behaves_bind, he.behaves_bind, hs.behaves_bind]
  exact Interp.behaves_pure _ _

end Laws

end St

end Instructions

end PTX
