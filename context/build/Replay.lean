import Lean
import Lean.Replay

/-!
# Fresh kernel replay of project proofs and their imports

Usage after a build
  lake env lean -s65536 --run context/build/Replay.lean Ising4D

The environment loaded from disk is used only to obtain proof terms.
Follow the transitive dependencies of every safe project declaration.
Reconstruct them, including those from the libraries, in an initially
empty environment by Lean's own kernel replay function. Fail on any
unexpected axiom, missing constant or use of an unsafe or partial term.
-/

open Lean

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "supply exactly one module name")
  unless root == "Ising4D" || root.startsWith "Ising4D.formal." do
    throw (IO.userError "expected Ising4D or an Ising4D.formal module")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root.toName}] {} 0
  let mut roots := #[]
  let mut mods := 0
  for mod in env.header.moduleNames do
    unless (`Ising4D).isPrefixOf mod do continue
    mods := mods + 1
    let some i := env.getModuleIdx? mod | throw (IO.userError s!"missing module {mod}")
    for c in env.header.moduleData[i]!.constants do
      unless c.isUnsafe || c.isPartial do roots := roots.push c.name
  if roots.isEmpty then throw (IO.userError "no project declarations")
  IO.println s!"{root} imports {mods} project modules with {roots.size} safe declarations"
  let checked := env.checked.get
  let mut terms : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots
  let mut i := 0
  let mut ax : Array Name := #[]
  while i < todo.size do
    let name := todo[i]!
    i := i+1
    if terms.contains name then continue
    let some c := checked.find? name | throw (IO.userError s!"unresolved {name}")
    if c.isPartial || c.isUnsafe then throw (IO.userError s!"unsafe dependency {name}")
    if let .axiomInfo _ := c then
      unless #[`propext, `Classical.choice, `Quot.sound].contains name do
        throw (IO.userError s!"unauthorised axiom {name}")
      ax := ax.push name
    terms := terms.insert name c
    for k in c.getUsedConstantsAsSet do todo := todo.push k
    if let .inductInfo a := c then
      for k in a.all ++ a.ctors do todo := todo.push k
  IO.println s!"Replaying {terms.size} constants from the empty kernel. Axioms {ax.qsort Name.lt}"
  (← IO.getStdout).flush
  let fresh ← mkEmptyEnvironment 0
  -- Local private names can have the same short spelling across
  -- modules. Keep the kernel environment and start a fresh elaborator
  -- bookkeeping table at each original module boundary.
  let mut result := fresh
  let mut count := 0
  for md in env.header.moduleData do
    let mut items : Std.HashMap Name ConstantInfo := {}
    for c in md.constants do
      if terms.contains c.name && (result.toKernelEnv.find? c.name).isNone then
        items := items.insert c.name terms[c.name]!
    if items.isEmpty then continue
    let next ← Environment.replay items result
    result := Environment.ofKernelEnv next.toKernelEnv
    if count / 5000 < (count + items.size) / 5000 then
      IO.println s!"Checked {count + items.size} constants"
      (← IO.getStdout).flush
    count := count + items.size
  for (name,c) in terms do
    let some got := result.toKernelEnv.find? name
      | throw (IO.userError s!"dependency omitted {name}")
    if got.type != c.type then throw (IO.userError s!"dependency's type changed {name}")
  for name in roots do
    let some c := result.find? name | throw (IO.userError s!"not replayed {name}")
    unless c.type == terms[name]!.type do throw (IO.userError s!"type changed {name}")
  IO.println s!"All {roots.size} project declarations replayed with their original types"
