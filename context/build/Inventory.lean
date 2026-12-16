import Ising4D
import Lean

/-!
Find the declarations in the actual Lake target, including declarations
with attributes. A single kernel-environment traversal checks the union of
dependencies of *all* project declarations, including private helpers and
definitions. The accompanying driver also requests the type of each public theorem separately.
The reverse dependency graph determines individual transitive axiom
sets in one shared pass. In the default mode we cross-check every
set against a separate #print axioms.
-/
open Lean


open Lean
namespace ProjectInventory

/-- The outgoing edges of Lean 4.19's Lean.CollectAxioms.collect. -/
def used : ConstantInfo → Array Name
  | .axiomInfo _  => #[]
  | .defnInfo c   => c.type.getUsedConstants ++ c.value.getUsedConstants
  | .thmInfo c    => c.type.getUsedConstants ++ c.value.getUsedConstants
  | .opaqueInfo c => c.type.getUsedConstants ++ c.value.getUsedConstants
  | .quotInfo _   => #[]
  | .ctorInfo c   => c.type.getUsedConstants
  | .recInfo c    => c.type.getUsedConstants
  | .inductInfo c => c.type.getUsedConstants ++ c.ctors.toArray

abbrev Edges := Std.HashMap Name (List Name)

/-- Breadth-first search also handles cycles among inductive declarations. -/
def descendants (parents : Edges) (seed : Name) : Std.HashSet Name := Id.run do
  let mut todo := #[seed]
  let mut seen : Std.HashSet Name := {seed}
  let mut i := 0
  for _ in [:parents.size + 1] do
    if h : i < todo.size then
      let x := todo[i]
      i := i+1
      for y in parents.getD x [] do
        if !seen.contains y then
          todo := todo.push y
          seen := seen.insert y
    else break
  return seen

/-- One vertex per constant in the official kernel traversal. The search
bound suffices because even a longest simple path has fewer edges
than vertices. No axiom outside the joint traversal can pass its check. -/
def showAxioms (env : Environment) (names : Array Name) (state : CollectAxioms.State) :
    IO Unit := do
  let mut parents : Edges := {}
  let checked := env.checked.get
  for nm in state.visited do
    let some c := checked.find? nm | throw <| IO.userError s!"missing declaration {nm}"
    parents := parents.insert nm (parents.getD nm [])
    for k in used c do
      unless state.visited.contains k do
        throw <| IO.userError s!"dependency outside closure {k}"
      let a := parents.getD k []
      parents := parents.insert k (nm :: a)
  let mut m := #[]
  for ax in state.axioms.qsort Name.lt do
    m := m.push (ax, descendants parents ax)
  for nm in names do
    let mut axs := #[]
    for (ax,s) in m do
      if s.contains nm then axs := axs.push ax
    IO.println s!"D\t{nm}\t{axs.toList}"

end ProjectInventory

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut all : Array Name := #[]
  let mut publicNames : Array Name := #[]
  for mod in env.header.moduleNames do
    unless (`Ising4D).isPrefixOf mod do continue
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    IO.println s!"M\t{mod}"
    for c in env.header.moduleData[i]!.constants do
      let r ← findDeclarationRanges? c.name
      -- Lean also emits unsafe compiler helpers with no source declaration.
      if c.isUnsafe || c.isPartial then
        if r.isSome then throwError "unsafe or partial declaration {c.name}"
        continue
      all := all.push c.name
      if let .thmInfo _ := c then
        if c.name.isInternal || isPrivateName c.name then continue
        let some info := r | continue
        publicNames := publicNames.push c.name
        let kind := if env.isProjectionFn c.name then "P" else "T"
        IO.println s!"{kind}\t{mod}\t{c.name}\t{info.selectionRange.pos.line}"
  let (_, state) := ((all.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "nonstandard axiom {ax}"
  IO.println s!"A\t{all.size}\t{state.axioms.qsort Name.lt |>.toList}"
  ProjectInventory.showAxioms env publicNames state
