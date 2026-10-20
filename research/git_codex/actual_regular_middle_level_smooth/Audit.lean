import ActualSmoothLevelResident
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AmbientSmoothLevelAtlas, `BoundarySliceData, `BoundarySliceSmoothFormulas, `NativeProductSmoothChart, `AmbientSmoothChartTransfer, `ActualBoundarySmoothCharts, `SliceAmbientSmoothChart, `ActualInteriorSmoothChart, `ActualFullLevelSmoothStructure, `ActualSmoothLevelResident]
  -- Memoize the header projection: its getter maps over ALL module data.
  -- Recomputing it for every declaration made the first gate CPU-bound.
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"


set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.AmbientSmoothLevelChart.transition_smooth
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.AmbientSmoothLevelChart.transition_smooth

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.ambientSmoothLevel_isManifold
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.ambientSmoothLevel_isManifold

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.ambientSmoothLevel_inclusion_smooth
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.ambientSmoothLevel_inclusion_smooth

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.ProductBoundarySliceData.nativeInverse_smooth
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.ProductBoundarySliceData.nativeInverse_smooth

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.ProductBoundarySliceData.nativeForward_smooth
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.ProductBoundarySliceData.nativeForward_smooth

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_bottom_smooth_level_chart
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_bottom_smooth_level_chart

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_top_smooth_level_chart
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_top_smooth_level_chart

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_interior_smooth_level_chart
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_interior_smooth_level_chart

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_full_level_smooth_structure
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_full_level_smooth_structure

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_native_inclusion_smooth
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_native_inclusion_smooth

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_boundary_iff
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_boundary_iff

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelSmooth.actual_resident_full_level_smooth
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.actual_resident_full_level_smooth
