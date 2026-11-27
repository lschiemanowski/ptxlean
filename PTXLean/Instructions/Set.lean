module

public import PTXLean.Instructions.Mov
public import PTXLean.Instructions.Add
public import PTXLean.Instructions.Ret
public import PTXLean.Instructions.Ld
public import PTXLean.Instructions.St
public import PTXLean.Instructions.Bra
public import PTXLean.Instructions.Setp
public import PTXLean.Instructions.Call
public import PTXLean.Instructions.Fma

/-!
# The instruction set

The instructions that are defined, put together: a decoded instruction is a form of one
of them, the decoder goes by the opcode, and the program of a form is the one its file
gives. This is what the core is given as its instruction set (`InstrSet`).

So far there are nine, all pilots and all defined in part: `mov`, integer `add`, `ld`,
`st`, `ret`, `bra`, `setp`, `call`, `fma`.
Another opcode of PTX (`Instructions.opcodes`, the reserved instruction keywords of the
spec) decodes as `unsupported`, and a word that is no opcode as `unknownOpcode`.

A form names the type of its instruction as a feature, so the check of a module tests the
instruction against the target in force, and not only the registers it uses: `mov.f64`
between two `.b64` registers needs `.f64` to be available.

To add an instruction: a file of its own with `Form`, `decode`, `exec` and
`typed_of_decode` (`Instructions/Common.lean`), and one case in each definition here.
-/

@[expose] public section

namespace PTX

namespace Instructions

/-- A decoded instruction. -/
inductive Form where
  | mov (f : Mov.Form)
  | add (f : Add.Form)
  | ld (f : Ld.Form)
  | st (f : St.Form)
  | ret (f : Ret.Form)
  | bra (f : Bra.Form)
  | setp (f : Setp.Form)
  | call (f : Call.Form)
  | fma (f : Fma.Form)
deriving DecidableEq, Repr

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  if i.opcode == "mov" then (Mov.decode i).map .mov
  else if i.opcode == "add" then (Add.decode i).map .add
  else if i.opcode == "ld" then (Ld.decode cfg i).map .ld
  else if i.opcode == "st" then (St.decode cfg i).map .st
  else if i.opcode == "ret" then (Ret.decode i).map .ret
  else if i.opcode == "bra" then (Bra.decode i).map .bra
  else if i.opcode == "setp" then (Setp.decode i).map .setp
  else if i.opcode == "call" then (Call.decode i).map .call
  else if i.opcode == "fma" then (Fma.decode i).map .fma
  else if opcodes.contains i.opcode then unsupported (i.opcode ++ ": not defined yet")
  else .error (.unknownOpcode i.opcode)

/-- What a form needs to be available. -/
def features : Form → List Feature
  | .mov f => Mov.features f
  | .add f => Add.features f
  | .ld f  => Ld.features f
  | .st f  => St.features f
  | .ret f => Ret.features f
  | .bra f => Bra.features f
  | .setp f => Setp.features f
  | .call f => Call.features f
  | .fma f => Fma.features f

/-- The static half. -/
def decoder : Decoder Form := { decode, features }

def exec : Form → Prog Eff Control
  | .mov f => Mov.exec f
  | .add f => Add.exec f
  | .ld f  => Ld.exec f
  | .st f  => St.exec f
  | .ret f => Ret.exec f
  | .bra f => Bra.exec f
  | .setp f => Setp.exec f
  | .call f => Call.exec f
  | .fma f => Fma.exec f

def semantics : Semantics Form := { exec }

/-- The instruction set. -/
def set : InstrSet Form := { decoder, semantics }

/-- The operands of a form can be read and written with its type. -/
def Form.typed : Form → Bool
  | .mov f => f.typed
  | .add f => f.typed
  | .ld f  => f.typed
  | .st f  => f.typed
  | .ret _ => true
  | .bra _ => true
  | .setp f => f.typed
  | .call _ => true
  | .fma f => f.typed

/-- What the decoder accepts is well typed: the program of a decoded form does not stop
because an operand does not fit (`Sem.read_ne_unsupported`, `Sem.write_ne_unsupported`). -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true := by
  unfold decode at h
  split at h
  · cases hm : Mov.decode i with
    | error e => rw [hm] at h; cases h
    | ok g => rw [hm] at h; cases h; exact Mov.typed_of_decode hm
  · split at h
    · cases ha : Add.decode i with
      | error e => rw [ha] at h; cases h
      | ok g => rw [ha] at h; cases h; exact Add.typed_of_decode ha
    · split at h
      · cases hl : Ld.decode cfg i with
        | error e => rw [hl] at h; cases h
        | ok g => rw [hl] at h; cases h; exact Ld.typed_of_decode hl
      · split at h
        · cases hs : St.decode cfg i with
          | error e => rw [hs] at h; cases h
          | ok g => rw [hs] at h; cases h; exact St.typed_of_decode hs
        · split at h
          · cases hr : Ret.decode i with
            | error e => rw [hr] at h; cases h
            | ok g => rw [hr] at h; cases h; rfl
          · split at h
            · cases hb : Bra.decode i with
              | error e => rw [hb] at h; cases h
              | ok g => rw [hb] at h; cases h; rfl
            · split at h
              · cases hp : Setp.decode i with
                | error e => rw [hp] at h; cases h
                | ok g => rw [hp] at h; cases h; exact Setp.typed_of_decode hp
              · split at h
                · cases hc : Call.decode i with
                  | error e => rw [hc] at h; cases h
                  | ok g => rw [hc] at h; cases h; rfl
                · split at h
                  · cases hf : Fma.decode i with
                    | error e => rw [hf] at h; cases h
                    | ok g => rw [hf] at h; cases h; exact Fma.typed_of_decode hf
                  · split at h <;> cases h

end Instructions

end PTX
