import ActualRefinedOriginalRealization
import SmallBoundaryParameters
import ActualJointHandleObstacles
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`IsolatedCriticalValueGap, `NormalizedCofaceRadiusChange, `ShrunkActualMorseChart, `UniformNormalNeighborhood, `ActualCofaceRadiusTransport, `ActualIsolatedCriticalValueGap, `NormalProductRestriction, `ActualNativeRegularGap, `ActualRestrictedNormalProducts, `SmallFilledBoundaryTransport, `ActualGloballyRegularSphereLevels, `ActualJointHandleObstacles, `SmallBoundaryParameters, `ActualSphereRegularCollars, `ClosedHandleRefinement, `ActualJointFamilyRefinement, `OriginalRealizationSphereCollars, `ActualRefinedMorseDecomposition, `ActualRefinedOriginalRealization]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        unless seen.contains m do seen := seen.push m
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing frozen mathematical module"
  if count < 100 then throwError "Unexpectedly small all19-owned set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.RegularMorseSphereLevels.exists_original_refined_realization
#check @Poincare4D.RegularMorseSphereLevels.refinedOriginalRealization_actual_levels_regular
#check @Poincare4D.RegularChartFamilyRefinement.refinedJointFamily
#check @Poincare4D.RegularChartFamilyRefinement.refinedJointFamily_closedHandle_subset
#check @Poincare4D.RegularChartFamilyRefinement.exists_original_refined_countable_morse_decomposition
#check @Poincare4D.RegularMorseSphereLevels.exists_original_sphere_regular_collars
#check @Poincare4D.ActualIsolatedCriticalValueGap.exists_original_native_punctured_gap
#check @Poincare4D.ActualNormalTubeObstacleAvoidance.exists_joint_belt_protected_product
#check @Poincare4D.ActualNormalTubeObstacleAvoidance.exists_joint_attaching_protected_product
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph_sourceCoface
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph_sourceOuter
#check @Poincare4D.ActualCofaceSmallRadiusTransport.smallCoface_normal_re_abs_lt_ribbon
#print axioms Poincare4D.RegularMorseSphereLevels.exists_original_refined_realization
#print axioms Poincare4D.RegularChartFamilyRefinement.refinedJointFamily
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.exists_joint_belt_protected_product
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph
