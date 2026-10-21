import AuditTubeHighRecovery
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeTubeHighQPositiveRecovery,`AuditTubeHighRecovery]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/axiom/implementedBy {n}"
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        liftIO <| IO.println s!"AUDIT {n} {axs}"
        count := count+1
        if !seen.contains mn then seen := seen.push mn
  unless owned.all seen.contains do throwError "Missing owned module audit"
  liftIO <| IO.println s!"TUBE_HIGH_RECOVERY_ALL_OWNED_STD3_SAFETY_PASS COUNT={count}"
