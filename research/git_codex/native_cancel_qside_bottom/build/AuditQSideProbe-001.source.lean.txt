import TypeProbe
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `TypeProbe then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Invalid diagnostic-owned declaration: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard diagnostic dependency: {n}: {axs}"
        liftIO <| IO.println s!"DIAGNOSTIC_AUDIT\t{n}\t{axs}"
        count := count+1
  if count==0 then throwError "Missing diagnostic-owned declarations"
  liftIO <| IO.println s!"DIAGNOSTIC_COUNT\t{count}"
  liftIO <| IO.println "LEAD008_DIAGNOSTIC_ALL_OWNED_STD3_SAFETY_PASS"
