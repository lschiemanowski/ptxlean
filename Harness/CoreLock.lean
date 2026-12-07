import Lean

/-!
# The lock of the core

`lake exe corelock` lists what the core defines: every constant of the modules under
`PTXLean.Core` that is not a theorem (a definition, an inductive type with its constructors
and recursors, an instance, and what Lean generates for them), with a hash of its type and
of its value. `lake exe corelock --check core.lock` holds that list against the one that
was written down when the core was locked (`core.lock` at the root of the repository):

* a constant of the lock that is gone, or whose type or value is another, is a change to
  the core, and the check fails;
* a constant that is new is listed and allowed: a lemma file can add definitions that
  nothing of the locked core depends on, since what a locked definition depends on is in
  its value.

Theorems are not in the list: a proof can be rewritten, a lemma added or restated, a
comment corrected, and the list stays as it is. So the lock is on what the core *says*,
and not on its files.

`lake exe corelock --write core.lock` writes the list; that is the act of locking, or of
changing the core on purpose, and belongs in a commit that says why
(`docs/design.md`, section 11).

The hash is Lean's structural hash of an expression, which is short: it is a tripwire for
changes made by mistake or without thought, not a seal against someone who wants to get
past it. It depends on the version of Lean, which elaborates the definitions: a new
toolchain needs the lock written again, with the change of toolchain as the reason.

The tool reads the compiled core, so the core has to be built first (`lake build`).
-/

open Lean

/-- The module is one of the locked core. -/
def locked (m : Name) : Bool := (`PTXLean.Core).isPrefixOf m

/-- What kind of constant it is; none for a theorem, which is not locked. -/
def kindOf : ConstantInfo → Option String
  | .defnInfo _   => some "def"
  | .inductInfo _ => some "inductive"
  | .ctorInfo _   => some "constructor"
  | .recInfo _    => some "recursor"
  | .opaqueInfo _ => some "opaque"
  | .axiomInfo _  => some "axiom"
  | .quotInfo _   => some "quot"
  | .thmInfo _    => none

/-- The lines of the lock: a name, its kind, and the hash of its type and value. -/
def entries (env : Environment) : Array String := Id.run do
  let mut out : Array String := #[]
  for (name, info) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      if locked env.header.moduleNames[idx]! then
        if let some k := kindOf info then
          let value : UInt64 := (info.value?.map (·.hash)).getD 0
          out := out.push s!"{name} {k} {mixHash info.type.hash value}"
  return out.qsort (· < ·)

/-- The name a line of the lock is about. -/
def nameOf (line : String) : String := (line.splitOn " ").headD ""

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PTXLean.Core }] {} (trustLevel := 1024)
  let now := entries env
  match args with
  | [] =>
    now.forM IO.println
    return 0
  | ["--write", file] =>
    IO.FS.writeFile file (String.intercalate "\n" now.toList ++ "\n")
    IO.println s!"{now.size} definitions written to {file}"
    return 0
  | ["--check", file] =>
    let was := ((← IO.FS.readFile file).splitOn "\n").filter (· != "")
    let have_ : Std.HashSet String := now.foldl (·.insert ·) {}
    let names : Std.HashSet String := now.foldl (fun s l => s.insert (nameOf l)) {}
    let changed := was.filter fun l => !have_.contains l
    for l in changed do
      IO.eprintln (if names.contains (nameOf l) then s!"changed: {nameOf l}" else s!"gone: {nameOf l}")
    let added := now.size - (was.length - changed.length)
    if changed.isEmpty then
      IO.println s!"core lock holds: {was.length} definitions as locked, {added} added since"
      return 0
    else
      IO.eprintln s!"core lock broken: {changed.length} of {was.length} definitions differ from {file}"
      return 1
  | _ =>
    IO.eprintln "usage: corelock [--write FILE | --check FILE]"
    return 2
