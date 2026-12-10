import TYSemigroups
import Lean.Replay

/-! Independently send every safe, total project declaration back to the pinned Lean kernel.
The initial environment contains only imports outside `TYSemigroups`. Modules are
replayed in dependency order. At each module boundary a fresh front-end environment
retains the accumulated kernel constants, so identical private user names in
different modules keep their fully qualified kernel names. The original axiom audit
is complementary and still checks transitive dependencies into mathlib and Lean. -/

open Lean

run_cmd do
  let original ← getEnv
  let mut imports : Array Import := #[]
  let mut modules : Array (Name × ModuleData) := #[]
  for (mod, data) in original.header.moduleNames.zip original.header.moduleData do
    if `TYSemigroups |>.isPrefixOf mod then
      modules := modules.push (mod, data)
      for dep in data.imports do
        if !(`TYSemigroups |>.isPrefixOf dep.module) && !imports.any (·.module == dep.module) then
          imports := imports.push dep
  if modules.isEmpty then throwError "No project module imports"
  let base ← importModules imports {} 0
  if base.header.moduleNames.any (`TYSemigroups |>.isPrefixOf ·) then
    throwError "External base unexpectedly imports project modules"
  let mut checked := base
  let mut total := 0
  let mut repeated := 0
  let mut externalEquations : Array Name := #[]
  let mut partialHelpers := 0
  let mut theorems := 0
  for (mod, data) in modules do
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if let some prior := base.toKernelEnv.find? ci.name then
        if `TYSemigroups |>.isPrefixOf (privateToUserName? ci.name |>.getD ci.name) then
          throwError "External base already supplies project declaration {ci.name}"
        match prior, ci with
        | .thmInfo old, .thmInfo current =>
          unless old == current do throwError "Different external theorem record {ci.name}"
          -- The same equation can be emitted both in mathlib and on demand in a project module.
          -- Check its proof again at a fresh name directly in the external environment.
          let freshName := Name.num `ReplayProjectProofs.externalEquation externalEquations.size
          let decl := Declaration.thmDecl { current with name := freshName, all := [freshName] }
          match base.addDeclCore 0 decl (cancelTk? := none) with
          | .error ex => throwError "Kernel rejected external equation {ci.name}: {← ex.toMessageData {} |>.toString}"
          | .ok _ => pure ()
          externalEquations := externalEquations.push ci.name
          continue
        | _, _ => throwError "Unexpected externally supplied constant {ci.name} in {mod}"
      if let some prior := checked.toKernelEnv.find? ci.name then
        -- Equation lemmas can be realized independently in two importing modules.
        -- Compare the full theorem record, including its universe parameters, type and proof.
        match prior, ci with
        | .thmInfo old, .thmInfo current =>
          unless old == current do throwError "Two different proofs for repeated {ci.name}"
        | _, _ => throwError "Unexpected repeated declaration {ci.name} in {mod}"
        repeated := repeated + 1
        continue
      if ci matches .thmInfo _ then
        if ci.isUnsafe || ci.isPartial then throwError "Uncheckable theorem {ci.name} in {mod}"
        theorems := theorems + 1
      if !ci.isUnsafe && ci.isPartial then
        unless (ci matches .defnInfo _) && ci.name.getString! == "_unsafe_rec" do
          throwError "Unexpected partial declaration {ci.name} in {mod}"
        partialHelpers := partialHelpers + 1
      if !ci.isUnsafe && !ci.isPartial then
        if ci matches .axiomInfo _ then throwError "Project axiom {ci.name} in {mod}"
        total := total + 1
      constants := constants.insert ci.name ci
    checked ← Environment.replay constants (Environment.ofKernelEnv checked.toKernelEnv)
    for ci in data.constants do
      unless ci.isUnsafe || ci.isPartial do
        unless checked.toKernelEnv.constants.contains ci.name do throwError "Missing {ci.name} after replay"
  if total == 0 then throwError "No safe project constants to replay"
  for name in externalEquations do logInfo m!"Rechecked identical external theorem record: {name}"
  logInfo m!"Kernel replay passed for {total} safe, total declarations in {modules.size} project modules, starting with external imports only. Skipped {partialHelpers} compiler-generated partial recursion helpers. All {theorems} distinct theorem declarations were replayed. Verified {repeated} identical repeated project theorem records and rechecked {externalEquations.size} independently emitted external theorem records."
