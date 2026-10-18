import NativeBoundaryFlowAxiomAudit
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `NativeBoundaryFlowAxiomAudit then
        let axs ← collectAxioms n
        unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
          throwError "Nonstandard audit-module axioms: {n}: {axs}"
        if ci.isUnsafe || ci.isAxiom then throwError "Invalid audit declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT_AUX\t{n}\t{axs}"
  liftIO <| IO.println s!"AUDIT_MODULE_DECLARATIONS\t{count}"
