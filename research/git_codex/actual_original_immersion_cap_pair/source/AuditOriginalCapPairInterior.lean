import OriginalCapPairInterior
import AuditOriginalImmersionCapPair
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `OriginalCapPairInterior then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unaccepted declaration {n}"
        count := count+1
        liftIO <| IO.println s!"INTERIOR_AUDIT {n} {axs}"
  unless count == 2 do throwError "Unexpected interior declaration count: {count}"
