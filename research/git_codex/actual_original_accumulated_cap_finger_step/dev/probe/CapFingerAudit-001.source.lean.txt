import CapFingerAuditOwned
import CapFingerAuditContracts
import CapFingerAuditConsumption
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`CapFingerAuditOwned,`CapFingerAuditContracts,`CapFingerAuditConsumption] do
    let some idx := env.getModuleIdx? name | throwError "Missing audit {name}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing audit data {name}"
    unless data.constNames.isEmpty do throwError "Unchecked audit declarations {name}"
  liftIO <| IO.println "AUDIT_AGGREGATE_PASS CONDITIONAL_MIXED_CLEARING CAP_DOUBLES_ADDED INITIAL_STATE_ASSUMED"
