import GenericMatchedCollar
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MatchedCollarTarget, `RibbonSourceCoordinates, `ActualJoins, `FourActualJoins, `JoinRank, `ActualJoinRank, `RawMatchedConsumer, `MatchedEdges, `RegularJoinedStrips, `CompleteEdgeRibbons, `TwoMatchedEdges, `LensPatchGeometry, `LensPatchPaste, `WholeMatchedCollar, `MatchedFilling, `IntervalBridgeRibbon, `IntervalCornerRank, `RawTubeCurveLift, `GenericMatchedCollar]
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

#print axioms Poincare4D.ActualMatchedWhitneyCollar.retained_network_four_actual_joins

#print axioms Poincare4D.ActualMatchedWhitneyCollar.retained_network_uniform_regular_joins
#print axioms Poincare4D.ActualMatchedWhitneyCollar.actual_join_axis_rank
#print axioms Poincare4D.ActualMatchedWhitneyCollar.regular_neighborhood_in_actual_chart

#print axioms Poincare4D.ActualMatchedWhitneyCollar.actualMatchedCollarTarget_holds
#print axioms Poincare4D.ActualMatchedWhitneyCollar.actualMatchedFillingTarget_holds

#print axioms Poincare4D.ActualMatchedWhitneyCollar.wholeWhitneyCollarTarget_holds
#print axioms Poincare4D.ActualMatchedWhitneyCollar.wholeWhitneyFillingTarget_holds
#print axioms Poincare4D.ActualMatchedWhitneyCollar.original_raw_whole_collar
#print axioms Poincare4D.ActualMatchedWhitneyCollar.original_raw_whole_filling
