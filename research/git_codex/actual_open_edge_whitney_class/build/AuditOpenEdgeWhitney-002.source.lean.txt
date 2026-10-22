import OriginalOpenEdgeExpandedConsumer
import WholeCornerWhitneyBridge
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualCornerNormalReading,
    `ActualJoinSheetLine,
    `ActualTubeNormalClass,
    `CornerUpperJoinBridge,
    `EdgeTangentAlgebra,
    `FullOpenEdgeAssembly,
    `MiddleRibbonSheetLine,
    `OneCornerUpperJoinBridge,
    `OpenEdgeWhitneyTarget,
    `OriginalJoinLineConsumer,
    `OriginalOpenEdgeExpandedConsumer,
    `OriginalOpenEdgeFinal,
    `OriginalOpenEdgeGeometry,
    `OriginalOpenEdgeGeometryTarget,
    `SourceRangeTransport,
    `WholeCornerRangeTransport,
    `WholeCornerWhitneyBridge,
    `WholeMiddleEdgeGeometry,
    `WholeUpperNormalClass]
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
        count := count + 1
        counts := counts.insert m (counts.getD m 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"COUNT\t{count}"

#print axioms Poincare4D.ActualOpenEdgeWhitney.original_four_join_sheet_lines
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_join_normal_quarter_class
#print axioms Poincare4D.ActualOpenEdgeWhitney.tubeCoordinateLift_continuous
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_corner_whitney_normal_reading
#print axioms Poincare4D.ActualOpenEdgeWhitney.same_normal_reading_nonzero_blend

#print axioms Poincare4D.ActualOpenEdgeWhitney.originalOpenEdgeLineTarget_holds
#print axioms Poincare4D.ActualOpenEdgeWhitney.originalOpenEdgeGeometryTarget_holds
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_whole_corner_upper_comparisons
#print axioms Poincare4D.ActualOpenEdgeWhitney.expanded_original_open_edge_geometry
