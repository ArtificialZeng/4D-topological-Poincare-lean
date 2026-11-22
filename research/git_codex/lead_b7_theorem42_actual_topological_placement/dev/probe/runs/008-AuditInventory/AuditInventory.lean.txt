import B7Theorem42ActualAudit

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `B7Theorem42ActualAudit | throwError "Missing official audit module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing official audit metadata"
  unless data.constNames.isEmpty do
    throwError "Unexpected audit-owned declarations {data.constNames}"
  logInfo "AUDIT_MODULE_INVENTORY_PASS kernel_declarations=0"
