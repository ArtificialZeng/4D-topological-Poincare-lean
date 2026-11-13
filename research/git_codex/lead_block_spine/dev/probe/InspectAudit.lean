import AuditBlockSpine
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == `AuditBlockSpine then
      let names := env.header.moduleData[i]!.constNames
      liftIO <| IO.println s!"AUDIT_MODULE_OWN_CONSTANTS {names.size}"
      for n in names do
        let some ci := env.find? n | throwError "Missing audit constant {n}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Disallowed audit declaration {n}"
        let axs ← collectAxioms n
        unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
          throwError "Nonstandard audit declaration {n}"
      liftIO <| IO.println "AUDIT_MODULE_SAFE_STD3_PASS"
