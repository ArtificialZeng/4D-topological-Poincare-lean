import WholeBoundaryConsumers
import WholeBoundarySectionConsumers
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`WholeBoundaryTarget, `EndpointCompatibility, `LowerPositiveBlend, `SameBetaNormalTransport, `BoundaryCutoff, `BoundaryNativeGluing, `WholeBoundaryMain, `WholeBoundaryConsumers, `BoundaryEdgeCurves, `BoundaryVertexNonzero, `WholeBoundarySectionFinal, `WholeBoundarySectionConsumers]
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


#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actualWholeBoundarySectionTarget
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.compatible_single_sign
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.endpointCompatibility_iff_single_sign
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actual_two_lower_positive_blends
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_canonical_lower_ne_zero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_four_corner_blends
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.endpointCompatibility_iff_forward_product
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.native_linear_combination_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.native_frontier_quotient_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.pasteFrontierCurves_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.zeroCornerNative_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.oneCornerNative_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.zero_corner_native_limit
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.one_corner_native_limit
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_upper_normal_ne_zero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_zero_upper_blend
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_one_upper_blend
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.expanded_original_boundary_transition_consumer
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.edgeCurve_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.edgeCurve_zero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.edgeCurve_one
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actual_corner_column_one_ne_zero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_zero_vertex_nonzero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_one_vertex_nonzero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actual_edge_curves_nonzero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.frontierNativeCurve_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actualWholeBoundarySectionTarget_holds
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.same_beta_whole_section_consumer
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.original_actual_whole_boundary_section

example : Poincare4D.ActualWholeWhitneyBoundarySection.actualWholeBoundarySectionTarget := Poincare4D.ActualWholeWhitneyBoundarySection.actualWholeBoundarySectionTarget_holds
