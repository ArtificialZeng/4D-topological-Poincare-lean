import RawWholeCollarConsumer
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`WholeCollarTarget, `TubeRibbonTarget,
    `NormalTubeRibbon, `CornerSourceCoordinates, `LensSourceComparison,
    `LensFillingTransfer, `C4TubeRibbonConsumer, `ActualBandRibbonConsumer,
    `CornerPiecesTarget, `ActualCornerPieces, `SourceCornerPullback,
    `CornerTubeOverlap, `NormalFieldBridge, `VariableNormalRibbon,
    `ActualCornerRibbonBridge, `CornerEdgeRibbons, `TubeMapInterpolation,
    `RawWholeCollarConsumer]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        count := count+1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#print axioms Poincare4D.WholeWhitneyCollar.retained_network_corners_and_source_filling
#print axioms Poincare4D.WholeWhitneyCollar.uniformTubeRibbonTarget_holds
#print axioms Poincare4D.WholeWhitneyCollar.twoCornerPiecesTarget_holds
#print axioms Poincare4D.WholeWhitneyCollar.sourceComparisonTarget_holds

#print axioms Poincare4D.WholeWhitneyCollar.retained_network_actual_corner_ribbons
#print axioms Poincare4D.WholeWhitneyCollar.actual_corner_edge_ribbons
#print axioms Poincare4D.WholeWhitneyCollar.actual_tube_map_interpolation
#print axioms Poincare4D.WholeWhitneyCollar.normal_blend_derivative
