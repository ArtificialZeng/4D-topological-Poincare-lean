import ActualOriginalFiniteTubeGeometry
import UniverseResidents
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`GivenSphereRegularCollars, `ActualHandleCollars, `RefinedRealizationHandleCollars, `CanonicalCellSphere, `SmoothNormalProductDomain, `ActualTubeAmbientSmooth, `NativeRegularTubeSmooth, `SmoothNormalInverseCoordinates, `NativeTubeDiffeomorphs, `NativeTubeDiffeomorphIdentities, `FiniteCompactSeparation, `FiniteTubeRadii, `ActualJointTubeFamily, `ActualSeparatedNormalProducts, `ActualOriginalSmoothSphereTubes, `ActualOriginalFiniteTubeGeometry, `CompactChartedSmall, `ShrinkChartedTransfer, `PoincareUniverseLift, `UniverseResidents]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        unless seen.contains m do seen := seen.push m
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing frozen mathematical module"
  if count < 100 then throwError "Unexpectedly small all20-owned declaration set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.RefinedHandleCollars.exists_original_collars_for_given_sphere_chart
#check @Poincare4D.RefinedHandleCollars.actual_refined_stage_chart_eq_selected
#check @Poincare4D.RefinedHandleCollars.actual_refined_realization_has_handle_collars
#check @Poincare4D.RefinedHandleCollars.exists_original_refined_realization_with_handle_collars
#check @Poincare4D.ActualSmoothMorseNormalProducts.actualIndexTwoBeltTubeDiffeomorph
#check @Poincare4D.ActualSmoothMorseNormalProducts.actualIndexThreeAttachingTubeDiffeomorph
#check @Poincare4D.ActualSmoothMorseNormalProducts.actualIndexTwoBeltTubeDiffeomorph_toEquiv
#check @Poincare4D.ActualSmoothMorseNormalProducts.actualIndexThreeAttachingTubeDiffeomorph_toEquiv
#check @Poincare4D.FiniteNormalTubeSeparation.exists_actual_finite_separated_normal_products
#check @Poincare4D.OriginalSmoothSphereTubes.actual_smooth_sphere_tubes_of_regular
#check @Poincare4D.OriginalSmoothSphereTubes.refined_original_actual_smooth_tubes
#check @Poincare4D.OriginalSmoothSphereTubes.exists_original_realization_with_finite_smooth_geometry
#check @Poincare4D.UniverseTopologicalReduction.compactChartedSpace_small
#check @Poincare4D.UniverseTopologicalReduction.lift_compact_charted_homeomorph
#check @Poincare4D.UniverseTopologicalReduction.homotopySphere4_small
#check @Poincare4D.UniverseTopologicalReduction.poincare4d_of_type0
#check @Poincare4D.UniverseTopologicalReduction.liftedSphere4_original_hypotheses

#print axioms Poincare4D.RefinedHandleCollars.exists_original_collars_for_given_sphere_chart
#print axioms Poincare4D.RefinedHandleCollars.actual_refined_stage_chart_eq_selected
#print axioms Poincare4D.RefinedHandleCollars.actual_refined_realization_has_handle_collars
#print axioms Poincare4D.RefinedHandleCollars.exists_original_refined_realization_with_handle_collars
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.actualIndexTwoBeltTubeDiffeomorph
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.actualIndexThreeAttachingTubeDiffeomorph
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.actualIndexTwoBeltTubeDiffeomorph_toEquiv
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.actualIndexThreeAttachingTubeDiffeomorph_toEquiv
#print axioms Poincare4D.FiniteNormalTubeSeparation.exists_actual_finite_separated_normal_products
#print axioms Poincare4D.OriginalSmoothSphereTubes.actual_smooth_sphere_tubes_of_regular
#print axioms Poincare4D.OriginalSmoothSphereTubes.refined_original_actual_smooth_tubes
#print axioms Poincare4D.OriginalSmoothSphereTubes.exists_original_realization_with_finite_smooth_geometry
#print axioms Poincare4D.UniverseTopologicalReduction.compactChartedSpace_small
#print axioms Poincare4D.UniverseTopologicalReduction.lift_compact_charted_homeomorph
#print axioms Poincare4D.UniverseTopologicalReduction.homotopySphere4_small
#print axioms Poincare4D.UniverseTopologicalReduction.poincare4d_of_type0
#print axioms Poincare4D.UniverseTopologicalReduction.liftedSphere4_original_hypotheses
