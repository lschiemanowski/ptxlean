module

public import PTXLean.Instructions.Mov
public import PTXLean.Instructions.Add
public import PTXLean.Instructions.Addc
public import PTXLean.Instructions.Subc
public import PTXLean.Instructions.Sub
public import PTXLean.Instructions.Cvt
public import PTXLean.Instructions.Szext
public import PTXLean.Instructions.Bar
public import PTXLean.Instructions.Atom
public import PTXLean.Instructions.CpAsync
public import PTXLean.Instructions.Mbarrier
public import PTXLean.Instructions.Fence
public import PTXLean.Instructions.Trap
public import PTXLean.Instructions.Discard
public import PTXLean.Instructions.Stack
public import PTXLean.Instructions.Activemask
public import PTXLean.Instructions.AddFloat
public import PTXLean.Instructions.AddHalf
public import PTXLean.Instructions.AddMixed
public import PTXLean.Instructions.Ret
public import PTXLean.Instructions.Ld
public import PTXLean.Instructions.St
public import PTXLean.Instructions.Bra
public import PTXLean.Instructions.Setp
public import PTXLean.Instructions.Call
public import PTXLean.Instructions.Fma
public import PTXLean.Instructions.Rcp
public import PTXLean.Instructions.Mul
public import PTXLean.Instructions.MulHalf
public import PTXLean.Instructions.Shfl
public import PTXLean.Instructions.Vote
public import PTXLean.Instructions.Mma
public import PTXLean.Instructions.MmaFloat

/-!
# The instruction set

The instructions that are defined, put together: a decoded instruction is a form of one
of them, the decoder goes by the opcode, and the program of a form is the one its file
gives. This is what the core is given as its instruction set (`InstrSet`).

Integer `sub` is defined in whole (9.7.1.2). The others so far are pilots, defined in
part: `mov`, integer `add`,
`add.cc` with `addc`, `sub.cc` with `subc`, `atom`, `bar.sync`, `ld`,
`st`, `ret`, `bra`, `setp`, `call`, `fma`, `rcp`, `shfl.sync`, `mma.sync` with integer
and with half-precision elements (a file each), floating-point and
half-precision `mul`,
and floating-point, half-precision and mixed-precision `add`, which have the opcode of
the integer one and a file each. A
`mul` that is neither decodes as not defined yet. A vector load and a vector
store are forms of their own (`ldVec`, `stVec`).
Another opcode of PTX (`Instructions.opcodes`, the reserved instruction keywords of the
spec) decodes as `unsupported`, and a word that is no opcode as `unknownOpcode`.

`shfl.sync` is executed by the threads its mask names together, and `mma.sync` by the
whole warp (`collective`); every other form by one thread.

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
  | addFloat (f : AddFloat.Form)
  | addHalf (f : AddHalf.Form)
  | addMixed (f : AddMixed.Form)
  | addc (f : Addc.Form)
  | subc (f : Subc.Form)
  | sub (f : Sub.Form)
  | cvt (f : Cvt.Form)
  | szext (f : Szext.Form)
  | bar (f : Bar.Form)
  | barMore (f : Bar.More)
  | cp (f : CpAsync.Form)
  | mbar (f : Mbarrier.Form)
  | fence (f : Fence.Form)
  | trap (f : Trap.Form)
  | discard (f : Discard.Form)
  | stack (f : Stack.Form)
  | activemask (f : Activemask.Form)
  | atom (f : Atom.Form)
  | ld (f : Ld.Form)
  | ldVec (f : Ld.VecForm)
  /-- `ld.shared::cluster`: a scalar load from the shared memory of the cluster. -/
  | ldCluster (f : Ld.Form)
  | st (f : St.Form)
  | stVec (f : St.VecForm)
  /-- `st.shared::cluster`: a scalar store to the shared memory of the cluster. -/
  | stCluster (f : St.Form)
  | ret (f : Ret.Form)
  | bra (f : Bra.Form)
  | setp (f : Setp.Form)
  | call (f : Call.Form)
  | fma (f : Fma.Form)
  | rcp (f : Rcp.Form)
  | mul (f : Mul.Form)
  | mulHalf (f : MulHalf.Form)
  | shfl (f : Shfl.Form)
  | shflOld (f : Shfl.Legacy)
  | vote (f : Vote.Form)
  | mma (f : Mma.Form)
  | mmaFloat (f : MmaFloat.Form)
deriving DecidableEq, Repr

/-- The second half of the decoder: the floating-point instructions that have one opcode
each, and what is said of an opcode that no file defines. (The decoder is in two halves so
that the proof below stays small.) -/
def decodeMore (i : LInstr) : Except DecodeError Form :=
  if i.opcode == "fma" then (Fma.decode i).map .fma
  else if i.opcode == "rcp" then (Rcp.decode i).map .rcp
  else if i.opcode == "mul" && Mul.claims i then (Mul.decode i).map .mul
  else if i.opcode == "mul" && MulHalf.claims i then (MulHalf.decode i).map .mulHalf
  else if Shfl.claimsLegacy i then (Shfl.decodeLegacy i).map .shflOld
  else if i.opcode == "shfl" then (Shfl.decode i).map .shfl
  else if i.opcode == "addc" then (Addc.decode i).map .addc
  else if i.opcode == "cvt" then (Cvt.decode i).map .cvt
  else if i.opcode == "mma" && MmaFloat.claims i then (MmaFloat.decode i).map .mmaFloat
  else if i.opcode == "mma" then (Mma.decode i).map .mma
  else if opcodes.contains i.opcode then unsupported (i.opcode ++ ": not defined yet")
  else .error (.unknownOpcode i.opcode)

/-- The asynchronous copies and what follows them, integer `sub` (a `sub` with `.cc` is
taken by `decode` before), and then the second half. (A part of its own, again so that
the proof below stays small.) -/
def decodeRest (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  if Bar.more i then (Bar.decodeMore cfg i).map .barMore
  else if CpAsync.claims i then (CpAsync.decode cfg i).map .cp
  else if Mbarrier.claims i then (Mbarrier.decode cfg i).map .mbar
  else if Fence.claims i then (Fence.decode i).map .fence
  else if Trap.claims i then (Trap.decode i).map .trap
  else if i.opcode == "discard" then (Discard.decode cfg i).map .discard
  else if Stack.claims i then (Stack.decode cfg i).map .stack
  else if i.opcode == "activemask" then (Activemask.decode i).map .activemask
  else if i.opcode == "szext" then (Szext.decode i).map .szext
  else if i.opcode == "vote" then (Vote.decode i).map .vote
  else if Sub.claims i then (Sub.decode i).map .sub
  else decodeMore i

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  if i.opcode == "mov" then (Mov.decode i).map .mov
  else if i.opcode == "add" then
    if AddFloat.claims i then (AddFloat.decode i).map .addFloat
    else if AddHalf.claims i then (AddHalf.decode i).map .addHalf
    else if AddMixed.claims i then (AddMixed.decode i).map .addMixed
    else if Addc.claims i then (Addc.decode i).map .addc
    else (Add.decode i).map .add
  else if i.opcode == "ld" then
    (Ld.decode cfg i).map fun
      | .inl f => if clusters i then .ldCluster f else .ld f
      | .inr f => .ldVec f
  else if i.opcode == "st" then
    (St.decode cfg i).map fun
      | .inl f => if clusters i then .stCluster f else .st f
      | .inr f => .stVec f
  else if i.opcode == "ret" then (Ret.decode i).map .ret
  else if i.opcode == "bra" then (Bra.decode i).map .bra
  else if i.opcode == "setp" then (Setp.decode i).map .setp
  else if i.opcode == "call" then (Call.decode i).map .call
  else if i.opcode == "atom" then (Atom.decode cfg i).map .atom
  else if Subc.claims i then (Subc.decode i).map .subc
  else if Bar.claims i && !Bar.more i then (Bar.decode cfg i).map .bar
  else decodeRest cfg i

/-- What a form needs to be available. -/
def features : Form → List Feature
  | .mov f => Mov.features f
  | .add f => Add.features f
  | .addFloat f => AddFloat.features f
  | .addHalf f => AddHalf.features f
  | .addMixed f => AddMixed.features f
  | .addc f => Addc.features f
  | .subc f => Subc.features f
  | .sub f => Sub.features f
  | .cvt f => Cvt.features f
  | .szext f => Szext.features f
  | .bar f => Bar.features f
  | .barMore f => Bar.featuresMore f
  | .cp f => CpAsync.features f
  | .mbar f => Mbarrier.features f
  | .fence f => Fence.features f
  | .trap f => Trap.features f
  | .discard f => Discard.features f
  | .stack f => Stack.features f
  | .activemask f => Activemask.features f
  | .atom f => Atom.features f
  | .ld f  => Ld.features f
  | .ldVec f => Ld.featuresVec f
  | .ldCluster f => Ld.features f
  | .st f  => St.features f
  | .stVec f => St.featuresVec f
  | .stCluster f => St.features f
  | .ret f => Ret.features f
  | .bra f => Bra.features f
  | .setp f => Setp.features f
  | .call f => Call.features f
  | .fma f => Fma.features f
  | .rcp f => Rcp.features f
  | .mul f => Mul.features f
  | .mulHalf f => MulHalf.features f
  | .shfl f => Shfl.features f
  | .shflOld f => Shfl.featuresLegacy f
  | .vote f => Vote.features f
  | .mma f => Mma.features f
  | .mmaFloat f => MmaFloat.features f

/-- The static half. -/
def decoder : Decoder Form := { decode, features }

def exec : Form → Prog Eff Control
  | .mov f => Mov.exec f
  | .add f => Add.exec f
  | .addFloat f => AddFloat.exec f
  | .addHalf f => AddHalf.exec f
  | .addMixed f => AddMixed.exec f
  | .addc f => Addc.exec f
  | .subc f => Subc.exec f
  | .sub f => Sub.exec f
  | .cvt f => Cvt.exec f
  | .szext f => Szext.exec f
  | .bar f => Bar.exec f
  | .barMore f => Bar.execMore f
  | .cp f => CpAsync.exec f
  | .mbar f => Mbarrier.exec f
  | .fence f => Fence.exec f
  | .trap f => Trap.exec f
  | .discard f => Discard.exec f
  | .stack f => Stack.exec f
  | .activemask f => Activemask.exec f
  | .atom f => Atom.exec f
  | .ld f  => Ld.exec f
  | .ldVec f => Ld.execVec f
  | .ldCluster f => Ld.execCluster f
  | .st f  => St.exec f
  | .stVec f => St.execVec f
  | .stCluster f => St.execCluster f
  | .ret f => Ret.exec f
  | .bra f => Bra.exec f
  | .setp f => Setp.exec f
  | .call f => Call.exec f
  | .fma f => Fma.exec f
  | .rcp f => Rcp.exec f
  | .mul f => Mul.exec f
  | .mulHalf f => MulHalf.exec f
  | .shfl f => Shfl.exec f
  | .shflOld f => Shfl.execLegacy f
  | .vote f => Vote.exec f
  | .mma f => Mma.exec f
  | .mmaFloat f => MmaFloat.exec f

/-- The forms that threads execute together, with what each thread offers and does
(`Semantics.collective`): `shfl.sync` by the threads its mask names, `mma.sync` by the
whole warp at one place. -/
def collective : Form → Option Collective
  | .shfl f => some (Shfl.collective f)
  | .vote f => Vote.collective? f
  | .mma f  => some (Mma.collective f)
  | .mmaFloat f => some (MmaFloat.collective f)
  | _       => none

/-- The forms a thread waits at (`Semantics.waits`): the barriers. -/
def waits : Form → Bool
  | .bar _     => true
  | .barMore f => f.waits
  | _          => false

/-- The forms that record an arrival at a barrier of a CTA (`Step.Orderly`): `bar.sync`,
`bar.arrive` and `bar.red`. -/
def arrives : Form → Bool
  | .bar _     => true
  | .barMore f => f.arrives
  | _          => false

def semantics : Semantics Form := { exec, collective, waits }

/-- The instruction set. -/
def set : InstrSet Form := { decoder, semantics }

/-- The form has a part in multiply-add fusion: a `mul` without a rounding modifier,
floating-point or half-precision, which leaves its exact product for a later addition, or
an `add` without one, which may use such a product (`Instructions/Floats.lean`). -/
def Form.unrounded : Form → Bool
  | .mul f      => !f.rounded && !f.sat
  | .mulHalf f  => !f.rounded && !f.sat
  | .addFloat f => !f.rounded
  | .addHalf f  => !f.rounded
  | _           => false

/-- **Every floating-point instruction of the module names its rounding mode.** In such a
module nothing is fused: no instruction leaves an exact product and none asks for the
assembler's choice, so the launch's choices do not matter. This is what `nvcc --fmad=false`
emits, and what a program written with `.rn` everywhere is. -/
def explicitRounding (m : LModule Form) : Bool :=
  m.funcs.all fun f => (f.body.getD []).all fun st => !st.form.unrounded

/-- The operands of a form can be read and written with its type. -/
def Form.typed : Form → Bool
  | .mov f => f.typed
  | .add f => f.typed
  | .addFloat f => f.typed
  | .addHalf f => f.typed
  | .addMixed f => f.typed
  | .addc f => f.typed
  | .subc f => f.typed
  | .sub f => f.typed
  | .cvt f => f.typed
  | .szext f => f.typed
  | .bar f => f.typed
  | .barMore f => f.typed
  | .cp f => f.typed
  | .mbar f => f.typed
  | .fence f => f.typed
  | .trap f => f.typed
  | .discard f => f.typed
  | .stack f => f.typed
  | .activemask f => f.typed
  | .atom f => f.typed
  | .ld f  => f.typed
  | .ldVec f => f.typed
  | .ldCluster f => f.typed
  | .st f  => f.typed
  | .stVec f => f.typed
  | .stCluster f => f.typed
  | .ret _ => true
  | .bra _ => true
  | .setp f => f.typed
  | .call _ => true
  | .fma f => f.typed
  | .rcp f => f.typed
  | .mul f => f.typed
  | .mulHalf f => f.typed
  | .shfl f => f.typed
  | .shflOld f => f.typed
  | .vote f => f.typed
  | .mma f => f.typed
  | .mmaFloat f => f.typed

/-- What the decoder accepts is well typed: the program of a decoded form does not stop
because an operand does not fit (`Sem.read_ne_unsupported`, `Sem.write_ne_unsupported`). -/
theorem typed_of_decodeMore {i : LInstr} {f : Form} (h : decodeMore i = .ok f) :
    f.typed = true := by
  unfold decodeMore at h
  split at h
  · cases hm : Fma.decode i with
    | error e => rw [hm] at h; cases h
    | ok g => rw [hm] at h; cases h; exact Fma.typed_of_decode hm
  · split at h
    · cases hm : Rcp.decode i with
      | error e => rw [hm] at h; cases h
      | ok g => rw [hm] at h; cases h; exact Rcp.typed_of_decode hm
    · split at h
      · cases hm : Mul.decode i with
        | error e => rw [hm] at h; cases h
        | ok g => rw [hm] at h; cases h; exact Mul.typed_of_decode hm
      · split at h
        · cases hm : MulHalf.decode i with
          | error e => rw [hm] at h; cases h
          | ok g => rw [hm] at h; cases h; exact MulHalf.typed_of_decode hm
        · split at h
          · cases hm : Shfl.decodeLegacy i with
            | error e => rw [hm] at h; cases h
            | ok g => rw [hm] at h; cases h; exact Shfl.typed_of_decodeLegacy hm
          · split at h
            · cases hm : Shfl.decode i with
              | error e => rw [hm] at h; cases h
              | ok g => rw [hm] at h; cases h; exact Shfl.typed_of_decode hm
            · split at h
              · cases hm : Addc.decode i with
                | error e => rw [hm] at h; cases h
                | ok g => rw [hm] at h; cases h; exact Addc.typed_of_decode hm
              · split at h
                · cases hm : Cvt.decode i with
                  | error e => rw [hm] at h; cases h
                  | ok g => rw [hm] at h; cases h; exact Cvt.typed_of_decode hm
                · split at h
                  · cases hm : MmaFloat.decode i with
                    | error e => rw [hm] at h; cases h
                    | ok g => rw [hm] at h; cases h; exact MmaFloat.typed_of_decode hm
                  · split at h
                    · cases hm : Mma.decode i with
                      | error e => rw [hm] at h; cases h
                      | ok g => rw [hm] at h; cases h; exact Mma.typed_of_decode hm
                    · split at h <;> cases h

theorem typed_of_decodeRest {cfg : Config} {i : LInstr} {f : Form}
    (h : decodeRest cfg i = .ok f) : f.typed = true := by
  unfold decodeRest at h
  split at h
  · cases hc : Bar.decodeMore cfg i with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact Bar.typed_of_decodeMore hc
  split at h
  · cases hc : CpAsync.decode cfg i with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact CpAsync.typed_of_decode hc
  split at h
  · cases hc : Mbarrier.decode cfg i with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact Mbarrier.typed_of_decode hc
  split at h
  · cases hc : Fence.decode i with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact Fence.typed_of_decode hc
  split at h
  · cases hc : Trap.decode i with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; rfl
  split at h
  · cases hc : Discard.decode cfg i with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact Discard.typed_of_decode hc
  split at h
  · cases hc : Stack.decode cfg i with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact Stack.typed_of_decode hc
  split at h
  · cases hc : Activemask.decode i with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact Activemask.typed_of_decode hc
  · split at h
    · cases hz : Szext.decode i with
      | error e => rw [hz] at h; cases h
      | ok g => rw [hz] at h; cases h; exact Szext.typed_of_decode hz
    · split at h
      · cases hv : Vote.decode i with
        | error e => rw [hv] at h; cases h
        | ok g => rw [hv] at h; cases h; exact Vote.typed_of_decode hv
      · split at h
        · cases hs : Sub.decode i with
          | error e => rw [hs] at h; cases h
          | ok g => rw [hs] at h; cases h; exact Sub.typed_of_decode hs
        · exact typed_of_decodeMore h

theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true := by
  unfold decode at h
  split at h
  · cases hm : Mov.decode i with
    | error e => rw [hm] at h; cases h
    | ok g => rw [hm] at h; cases h; exact Mov.typed_of_decode hm
  · split at h
    · split at h
      · cases ha : AddFloat.decode i with
        | error e => rw [ha] at h; cases h
        | ok g => rw [ha] at h; cases h; exact AddFloat.typed_of_decode ha
      · split at h
        · cases ha : AddHalf.decode i with
          | error e => rw [ha] at h; cases h
          | ok g => rw [ha] at h; cases h; exact AddHalf.typed_of_decode ha
        · split at h
          · cases ha : AddMixed.decode i with
            | error e => rw [ha] at h; cases h
            | ok g => rw [ha] at h; cases h; exact AddMixed.typed_of_decode ha
          · split at h
            · cases ha : Addc.decode i with
              | error e => rw [ha] at h; cases h
              | ok g => rw [ha] at h; cases h; exact Addc.typed_of_decode ha
            · cases ha : Add.decode i with
              | error e => rw [ha] at h; cases h
              | ok g => rw [ha] at h; cases h; exact Add.typed_of_decode ha
    · split at h
      · cases hl : Ld.decode cfg i with
        | error e => rw [hl] at h; cases h
        | ok g =>
          rw [hl] at h
          cases g with
          | inl g => cases h; split <;> exact Ld.typed_of_decode hl
          | inr g => cases h; exact Ld.typed_of_decode_vec hl
      · split at h
        · cases hs : St.decode cfg i with
          | error e => rw [hs] at h; cases h
          | ok g =>
            rw [hs] at h
            cases g with
            | inl g => cases h; split <;> exact St.typed_of_decode hs
            | inr g => cases h; exact St.typed_of_decode_vec hs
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
                  · cases ha : Atom.decode cfg i with
                    | error e => rw [ha] at h; cases h
                    | ok g => rw [ha] at h; cases h; exact Atom.typed_of_decode ha
                  · split at h
                    · cases hs : Subc.decode i with
                      | error e => rw [hs] at h; cases h
                      | ok g => rw [hs] at h; cases h; exact Subc.typed_of_decode hs
                    · split at h
                      · cases hb : Bar.decode cfg i with
                        | error e => rw [hb] at h; cases h
                        | ok g => rw [hb] at h; cases h; exact Bar.typed_of_decode hb
                      · exact typed_of_decodeRest h

end Instructions

end PTX
