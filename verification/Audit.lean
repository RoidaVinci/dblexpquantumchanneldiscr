import Challenge
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut decls : Nat := 0
  let mut modules : Nat := 0
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless m == `Challenge || (`Quantum).isPrefixOf m do continue
    modules := modules + 1
    for ci in data.constants do
      let name := ci.name
      decls := decls + 1
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Unapproved axiom {ax} in {name}"
      if ci.isTheorem && (`Quantum).isPrefixOf name && !name.isInternal then
        logInfo m!"{m}  {name}  {axioms}"
  if decls == 0 then throwError "No declarations audited"
  logInfo m!"PASS. Checked dependencies of {decls} declarations in {modules} project modules."

