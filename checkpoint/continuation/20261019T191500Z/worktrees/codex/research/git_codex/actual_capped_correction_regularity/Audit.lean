import TopCorrectionRegularity
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`BottomCorrectionRegularity, `TopCorrectionRegularity]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe declaration: {n}"
        if ci.isAxiom then
          throwError "Unexpected axiomatic declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs}"
  if count != 11 then throwError "Expected eleven owned declarations including generated ones, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#print Poincare4D.ActualCappedCorrectionRegularity.bottom_corrected_noncritical
#print Poincare4D.ActualCappedCorrectionRegularity.top_corrected_noncritical
#print axioms Poincare4D.ActualCappedCorrectionRegularity.bottom_corrected_noncritical
#print axioms Poincare4D.ActualCappedCorrectionRegularity.top_corrected_noncritical
