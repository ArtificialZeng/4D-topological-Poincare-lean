import OriginalNativeReadZeroTarget
import OriginalOrientationReuseOriginal
import Lean
set_option autoImplicit false

#check Poincare4D.ActualRegularLevelOrientation.original_puncture_simply_connected
#check Poincare4D.ActualRegularLevelOrientation.exists_actual_full_level_orientation_of_simply_connected
#check Poincare4D.ActualRegularLevelOrientation.actual_original_orientation_from_realization
#print axioms Poincare4D.ActualRegularLevelOrientation.original_puncture_simply_connected
#print axioms Poincare4D.ActualRegularLevelOrientation.exists_actual_full_level_orientation_of_simply_connected
#print axioms Poincare4D.ActualRegularLevelOrientation.actual_original_orientation_from_realization

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`OriginalOrientationReuseIntervalTangent, `OriginalOrientationReuseSplitInduced, `OriginalOrientationReuseAmbientSplit, `OriginalOrientationReuseCapped, `OriginalOrientationReuseMain, `OriginalOrientationReuseConsumers, `OriginalOrientationReuseOriginal]
  let publicFamilies : Array (Name × Name) := #[(`DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc, `OriginalOrientationReuseIntervalTangent),
    (`DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc_apply, `OriginalOrientationReuseIntervalTangent),
    (`DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc_one, `OriginalOrientationReuseIntervalTangent),
    (`DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc_symm_apply, `OriginalOrientationReuseIntervalTangent),
    (`DifferentialGeometry.Manifold.Interval.contMDiff_tangentCoordinateIcc, `OriginalOrientationReuseIntervalTangent),
    (`DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc_symm_apply_of_lt, `OriginalOrientationReuseIntervalTangent),
    (`DifferentialGeometry.Manifold.Interval.mfderiv_subtypeVal_Icc_single_of_lt, `OriginalOrientationReuseIntervalTangent),
    (`DifferentialGeometry.Topology.Manifold.splitFrameBasis, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitFrameBasis_apply_inl, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitFrameBasis_apply_inr, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitFrameBasis_det, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitInducedOrientation, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitInducedOrientation_basis_independent, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitInducedOrientation_eq_iff, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitInducedOrientation_neg, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitInducedOrientation_map, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitInducedOrientation_change, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.splitInducedOrientation_eventually_eq, `OriginalOrientationReuseSplitInduced),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitFrame, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitFrame_apply, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitFrame_inl, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitFrame_inr, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitFrameEquiv, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitFrameEquiv_apply, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitOrientationField, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitChartDomain, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitChartDomain_mem_left, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitChartDomain_mem_right, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitFrameInCharts, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplit_chart_representation, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.preferredChartTangentEquiv_apply_eq_trivialization_snd, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplit_derivative_in_chart_apply, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitFrameInCharts_continuousAt, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitSmoothOrientation, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitSmoothOrientation_apply, `OriginalOrientationReuseAmbientSplit),
    (`DifferentialGeometry.Topology.Manifold.ambientSplitSmoothOrientation_eq_iff, `OriginalOrientationReuseAmbientSplit),
    (`Poincare4D.ActualRegularLevelOrientation.intervalSmoothOrientation, `OriginalOrientationReuseCapped),
    (`Poincare4D.ActualRegularLevelOrientation.actualCappedOrientationTarget_holds, `OriginalOrientationReuseCapped),
    (`Poincare4D.ActualRegularLevelOrientation.actualRegularLevelOrientationTarget_holds, `OriginalOrientationReuseMain),
    (`Poincare4D.ActualRegularLevelOrientation.expanded_raw_orientation_consumer, `OriginalOrientationReuseConsumers),
    (`Poincare4D.ActualRegularLevelOrientation.exists_actual_full_level_orientation_of_simply_connected, `OriginalOrientationReuseConsumers),
    (`Poincare4D.ActualRegularLevelOrientation.original_bottom_regular, `OriginalOrientationReuseConsumers),
    (`Poincare4D.ActualRegularLevelOrientation.original_top_regular, `OriginalOrientationReuseConsumers),
    (`Poincare4D.ActualRegularLevelOrientation.original_morse_orientation_consumer, `OriginalOrientationReuseConsumers),
    (`Poincare4D.ActualRegularLevelOrientation.actual_original_realization_orientation_consumer, `OriginalOrientationReuseConsumers),
    (`Poincare4D.ActualRegularLevelOrientation.originalBottomHomotopyEquiv, `OriginalOrientationReuseOriginal),
    (`Poincare4D.ActualRegularLevelOrientation.original_puncture_simply_connected, `OriginalOrientationReuseOriginal),
    (`Poincare4D.ActualRegularLevelOrientation.actual_original_orientation_from_realization, `OriginalOrientationReuseOriginal)]
  let privateFamilies : Array (String × Name) := #[("DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc_symm_one_of_lt", `OriginalOrientationReuseIntervalTangent),
    ("DifferentialGeometry.Topology.Manifold.prod_toMatrix_eq_fromBlocks", `OriginalOrientationReuseSplitInduced),
    ("DifferentialGeometry.Topology.Manifold.orientation_cases_of_neg", `OriginalOrientationReuseSplitInduced)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in owned do
    unless env.header.moduleNames.contains m do
      throwError "Missing actually imported reuse module: {m}"
  for (n,m) in publicFamilies do
    let some i := env.getModuleIdxFor? n | throwError "Missing reused public family: {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong actual reused public family provider: {n}"
  for (u,m) in privateFamilies do
    let mut found := false
    for (n,_) in env.constants.toList do
      if isPrivateName n && n.toString.endsWith ("." ++ u) then
        let some i := env.getModuleIdxFor? n | throwError "Missing private provider: {n}"
        unless env.header.moduleNames[i.toNat]! == m do
          throwError "Wrong mapped private user-name provider: {n}"
        found := true
    unless found do throwError "Missing actual mapped private family: {u}"
  let fixedProviders : Array (Name × Name) := #[
    (`DifferentialGeometry.productOrientation, `NativeProductOrientationReuse),
    (`Poincare4D.ActualRegularLevelOrientation.exists_actual_level_normal, `RegularLevelOrientationNormal),
    (`Poincare4D.ActualRegularLevelOrientation.actualCappedOrientationTarget, `RegularLevelOrientationTarget)]
  for (n,m) in fixedProviders do
    let some i := env.getModuleIdxFor? n | throwError "Missing preserved inherited supplier: {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Changed inherited first supplier: {n}"
    liftIO <| IO.println s!"PRESERVED_PROVIDER {m} {n}"
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard reused declaration axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/axiomatic/partial/implementedBy reuse declaration: {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"REUSE_AUDIT {m} {n} {axs}"
  for m in owned do
    unless moduleCounts.getD m 0 > 0 do throwError "No actual declarations from reused module: {m}"
    liftIO <| IO.println s!"REUSE_MODULE {m} {moduleCounts.getD m 0}"
  liftIO <| IO.println s!"ORIGINAL_ORIENTATION_REUSE_FINAL_PASS ALL={count} PRIVATE={priv} GENERATED={gen} PUBLIC_FAMILIES=48 PRIVATE_FAMILIES=3 MODULES=7 STD3 SAFETY TRUE_PROVIDERS"
