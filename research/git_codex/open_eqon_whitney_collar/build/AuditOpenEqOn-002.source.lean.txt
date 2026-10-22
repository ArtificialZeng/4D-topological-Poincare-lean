import OpenEqOnConsumers
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OpenEqOnTarget, `OpenEqOnEdge, `OpenEqOnGeometry, `OpenEqOnEdgeConsumer, `OpenEqOnTwoEdges, `OpenEqOnWhole, `OpenEqOnRestrictions, `OpenEqOnConsumers]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        count := count+1
        counts := counts.insert m (counts.getD m 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"COUNT\t{count}"


#print axioms Poincare4D.OpenEqOnWhitneyCollar.openEdgeTarget_holds
#print axioms Poincare4D.OpenEqOnWhitneyCollar.exact_raw_open_edge_consumer

#print axioms Poincare4D.OpenEqOnWhitneyCollar.openWholeCollarTarget_holds
#print axioms Poincare4D.OpenEqOnWhitneyCollar.exact_raw_open_whole_consumer
#print axioms Poincare4D.OpenEqOnWhitneyCollar.original_collar_consumer
#print axioms Poincare4D.OpenEqOnWhitneyCollar.OpenWholeCollar.mfderiv_lower_zero
#print axioms Poincare4D.OpenEqOnWhitneyCollar.OpenWholeCollar.mfderiv_lower_middle
#print axioms Poincare4D.OpenEqOnWhitneyCollar.OpenWholeCollar.mfderiv_lower_one
#print axioms Poincare4D.OpenEqOnWhitneyCollar.OpenWholeCollar.mfderiv_upper_zero
#print axioms Poincare4D.OpenEqOnWhitneyCollar.OpenWholeCollar.mfderiv_upper_middle
#print axioms Poincare4D.OpenEqOnWhitneyCollar.OpenWholeCollar.mfderiv_upper_one
