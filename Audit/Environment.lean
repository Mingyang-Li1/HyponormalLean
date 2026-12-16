import HyponormalLean
import Lean
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if (`HyponormalLean).isPrefixOf modName then
      modules := modules + 1
      for name in env.header.moduleData[i]!.constNames do
        let deps ← collectAxioms name
        for dep in deps do
          unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
            throwError "Unexpected dependency {dep} in {name}"
        count := count + 1
  unless count > 0 do throwError "Empty environment"
  logInfo s!"Verified {count} declarations from {modules} project modules"
