import InverseTrace
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let declarations := (← getEnv).constants.toList
  let theorems := declarations.filterMap fun (name, info) =>
    if (`InverseTrace).isPrefixOf name then
      match info with
      | .thmInfo _ => some name
      | .axiomInfo _ => some name
      | _ => none
    else none
  let ordered := theorems.mergeSort fun a b => a.toString ≤ b.toString
  if ordered.isEmpty then
    throwError "No public declarations found to audit"
  for name in ordered do
    let dependencies ← Lean.collectAxioms name
    logInfo m!"{name}: {dependencies.toList}"
    for axiomName in dependencies do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {name}"
  logInfo m!"Audited {ordered.length} public declarations and their transitive dependencies."
