import TYSemigroups
import Lean.Util.CollectAxioms

/-! Audit all safe kernel declarations in the project, including private definitions.
The Lean compiler also emits unsafe auxiliary declarations for executable code. Sharing the traversal state visits common dependencies once.
Run from the repository root with `lake env lean scripts/CheckAxioms.lean`. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`TYSemigroups).isPrefixOf modName then
      for decl in data.constants do
        unless decl.isUnsafe do
          roots := roots.push decl.name
  if roots.isEmpty then
    throwError "No project declarations were found"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := state.axioms.filter (fun n => !allowed.contains n)
  unless extra.isEmpty do
    throwError "Unexpected axioms in project dependencies: {extra}"
  logInfo m!"Axiom audit passed for {roots.size} project declarations: {state.axioms}"
