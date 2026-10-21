import NativeCancelSupport
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let namespaceName := `DifferentialGeometry.Topology.CancelModel
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    if namespaceName.isPrefixOf n then
      count := count+1
      liftIO <| IO.println s!"EXISTING_CANCEL_MODEL_NAME\t{n}"
  unless count==0 do throwError "CancelModel namespace is already populated: {count}"
  liftIO <| IO.println "EXISTING_CANCEL_MODEL_COUNT\t0"
