import IndependentHomologyReviewAudit
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := `IndependentHomologyReviewAudit
  let mut count := 0
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if env.header.moduleNames[index.toNat]! == target then
        count := count + 1
        if info.isAxiom || info.isUnsafe || info.isPartial then throwError "Bad helper {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        let axioms ← collectAxioms name
        unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
          throwError "Bad helper axioms {name}: {axioms}"
        liftIO <| IO.println s!"HELPER\t{name}\t{axioms}"
  unless count == 0 do throwError "Unexpected helper declarations: {count}"
  liftIO <| IO.println s!"HELPER_TOTAL\t{count}"
