import RequestBridgeTarget
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for n in [`Poincare4D.PlacementContract.EdgeFilled, `Poincare4D.Section10RequestBridge.PlacementInput] do
    match env.find? n with
    | some ci => logInfo m!"{n} found kind axiom={ci.isAxiom}"
    | none => logInfo m!"{n} NOT FOUND"
  let some ci := env.find? `Poincare4D.Section10RequestBridge.PlacementInput | throwError "x"
  logInfo m!"{ci.type.getUsedConstants}"
  if let some v := ci.value? (allowOpaque := true) then logInfo m!"{v.getUsedConstants}"
#print Poincare4D.Section10RequestBridge.PlacementInput
