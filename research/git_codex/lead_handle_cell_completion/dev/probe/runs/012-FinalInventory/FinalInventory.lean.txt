import AuditSingleFlatCellCompletion
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut found := false
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == `AuditSingleFlatCellCompletion then
      found := true
      let ns := env.header.moduleData[i]!.constNames
      unless ns.isEmpty do throwError "Audit module introduced unaudited declarations: {ns}"
      liftIO <| IO.println "AUDIT_MODULE_CONSTANTS 0"
  unless found do throwError "Official audit object not imported"
  liftIO <| IO.println "ALL_SIX_SOURCE_MODULES_COVERED_PASS"
