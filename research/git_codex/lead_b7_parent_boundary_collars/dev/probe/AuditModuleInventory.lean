import B7ParentAudit
import Lean
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `B7ParentAudit | throwError "Missing audit module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing audit module data"
  unless data.constNames.isEmpty do
    throwError "Audit introduced persistent declarations: {data.constNames}"
  logInfo "AUDIT_MODULE_DECLARATIONS 0"
