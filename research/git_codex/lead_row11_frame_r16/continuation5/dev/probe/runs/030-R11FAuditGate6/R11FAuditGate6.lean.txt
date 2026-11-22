import Lean
import R11FAudit
import R11FAudit2
import R11FAudit3
import R11FAudit4
import R11FAudit4Twist
import R11FAudit5

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  for owner in #[`R11FAudit, `R11FAudit2, `R11FAudit3, `R11FAudit4, `R11FAudit4Twist, `R11FAudit5] do
    let some i := env.header.moduleNames.idxOf? owner | throwError "Missing module {owner}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Missing declaration inventory for {owner}"
    for n in names do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      if n.toString.endsWith "_unsafe_rec" || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
    liftIO <| IO.println s!"AUDIT_MODULE_CLEAN {owner} {names.size}"
  liftIO <| IO.println "R11F_ALL_AUDIT_HELPERS_CLEAN"
