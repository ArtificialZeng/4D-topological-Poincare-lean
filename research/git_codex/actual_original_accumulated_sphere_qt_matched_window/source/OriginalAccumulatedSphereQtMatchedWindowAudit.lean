import OriginalAccumulatedSphereQtMatchedWindowAuditOwned
import OriginalAccumulatedSphereQtMatchedWindowAuditContract
import OriginalAccumulatedSphereQtMatchedWindowAuditConsumption
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`OriginalAccumulatedSphereQtMatchedWindowAuditOwned,
      `OriginalAccumulatedSphereQtMatchedWindowAuditContract,
      `OriginalAccumulatedSphereQtMatchedWindowAuditConsumption] do
    let some idx := env.getModuleIdx? name | throwError "Missing audit gate {name}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing audit gate data {name}"
    unless data.constNames.isEmpty do throwError "Unchecked audit gate declarations {name}: {data.constNames}"
  liftIO <| IO.println "AUDIT_AGGREGATE_PASS OWNED_CLOSURE CONTRACT SINGLE_CALLS_ORIGINS"
