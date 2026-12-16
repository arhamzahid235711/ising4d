import Ising4D
import Lean

/-!
Find the declarations in the actual Lake target, including declarations
with attributes. A single kernel-environment traversal checks the union of
dependencies of *all* project declarations, including private helpers and
definitions. The accompanying driver also requests the type and transitive
axioms of each public theorem separately.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut all : Array Name := #[]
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
        let kind := if env.isProjectionFn c.name then "P" else "T"
        IO.println s!"{kind}\t{mod}\t{c.name}\t{info.selectionRange.pos.line}"
  let (_, state) := ((all.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "nonstandard axiom {ax}"
  IO.println s!"A\t{all.size}\t{state.axioms.qsort Name.lt |>.toList}"
