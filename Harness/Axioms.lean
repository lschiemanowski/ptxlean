import Lean

/-!
# `lake exe axioms`: no theorem rests on more than the standard axioms

Reads the compiled libraries, with what their modules keep private, and collects the
axioms every constant of the named modules depends on. It fails if one of them is not
`propext`, `Classical.choice` or `Quot.sound`: so no proof left open (`sorryAx`), no
`native_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`) and no axiom of the project's
own is under anything that is stated.

```
lake exe axioms ROOT... [-- PREFIX...]
```

`ROOT` is a module to import (`PTXLean.Instructions`, `Kernels`, `Tests`); the constants
that are checked are those of the modules whose name begins with one of the `PREFIX`es
(by default: with one of the roots, and `PTXLean`). It reads the build, so build first.
-/

open Lean

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants a constant mentions: in its type, its value, and for an inductive type
its constructors. -/
def uses (info : ConstantInfo) : Array Name :=
  let own := info.type.getUsedConstants ++
    (match info.value? (allowOpaque := true) with
     | some v => v.getUsedConstants
     | none => #[])
  match info with
  | .inductInfo i => own ++ i.ctors.toArray
  | _ => own

/-- The axioms the constants depend on. -/
def axiomsOf (env : Environment) (names : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut found : Array Name := #[]
  let mut todo := names
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some info =>
      if let .axiomInfo _ := info then found := found.push n
      todo := todo ++ uses info
  return found

unsafe def main (args : List String) : IO UInt32 := do
  let roots := args.takeWhile (· != "--")
  let prefixes := (args.dropWhile (· != "--")).drop 1
  if roots.isEmpty then
    IO.eprintln "usage: axioms ROOT... [-- PREFIX...]"
    return 2
  let roots := roots.map String.toName
  let prefixes := if prefixes.isEmpty then `PTXLean :: roots else prefixes.map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (roots.toArray.map fun m => { module := m, importAll := true }) {}
    (trustLevel := 1024)
  let mods := env.header.moduleNames
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      let m := mods[idx.toNat]!
      if prefixes.any (·.isPrefixOf m) then names := names.push name
    | none => pure ()
  let found := axiomsOf env names
  let bad := found.filter (!standard.contains ·)
  if bad.isEmpty then
    -- Naming the standard ones that were reached shows that the proofs were read.
    IO.println s!"axioms: {names.size} constants of {prefixes} rest on the standard axioms \
      only (reached: {found})"
    return 0
  IO.println s!"axioms that are not standard: {bad}"
  let mut shown := 0
  for n in names do
    if shown ≥ 20 then break
    let own := (axiomsOf env #[n]).filter (!standard.contains ·)
    if !own.isEmpty then
      IO.println s!"  {n}: {own}"
      shown := shown + 1
  return 1
