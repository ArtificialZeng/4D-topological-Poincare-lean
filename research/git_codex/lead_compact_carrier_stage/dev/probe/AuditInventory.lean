import AuditCompactCarrier
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut found := false
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == `AuditCompactCarrier then
      found := true
      let names := env.header.moduleData[i]!.constNames
      unless names.isEmpty do throwError "Audit module adds declarations {names}"
      liftIO <| IO.println "AUDIT_MODULE_DECLARATIONS 0"
  unless found do throwError "Missing audit import"
#check @Poincare4D.CompactCarrierStage.compactCarrierStageTarget_holds
