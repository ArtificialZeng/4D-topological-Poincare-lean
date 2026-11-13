import RequestBridgeTarget
import Lean

/-! Expected failing replay of the R3 review's NO_PASS_INDEX witness.
Original theorem INCOMPLETE. Only the import and tested names are migrated.
Both guards must now reject the review's former assumption. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let pass := `Poincare4D.Section10RequestBridge.PassNormalization
  let n := `Poincare4D.Section10RequestBridge.PostPassTowers
  let some ci := env.find? n | throwError "Missing {n}"
  if ci.type.getUsedConstants.contains pass then
    throwError "Unexpected pass index {n} (expected rejection of run005 assumption)"
  logInfo m!"NO_PASS_INDEX {n}: {ci.type}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let pass := `Poincare4D.Section10RequestBridge.PassNormalization
  let n := `Poincare4D.Section10RequestBridge.RequestFamily
  let some ci := env.find? n | throwError "Missing {n}"
  if ci.type.getUsedConstants.contains pass then
    throwError "Unexpected pass index {n} (expected rejection of run005 assumption)"
  logInfo m!"NO_PASS_INDEX {n}: {ci.type}"
