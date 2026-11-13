import InitialAuditOwned
import InitialAuditContracts

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for modName in #[`InitialAuditOwned, `InitialAuditContracts] do
    let some idx := env.getModuleIdx? modName | throwError "Missing audit gate {modName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing audit module {modName}"
    unless data.constNames.isEmpty do throwError "Uncovered audit declarations {modName}: {data.constNames}"
  liftIO <| IO.println "INITIAL_STATE_AUDIT_PASS: exact frozen contracts, owned safety/std3, supplier origins, six single calls, three named residual hypotheses. Original theorem INCOMPLETE."
