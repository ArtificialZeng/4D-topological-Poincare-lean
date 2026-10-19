import ActualBoundaryResidents
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeProductBoundaryExtension, `ActualEndBoundaryExtensions, `ProductBoundaryTransversality, `DepthPreservingSliceCoordinates, `ActualRegularBoundaryExtensions, `ExtensionSliceCharts, `NativeExtensionSliceHomeomorph, `NativeProductHalfSpaceChart, `NativeFiberChartTransport, `ActualBottomLevelChart, `ActualTopLevelChart, `PositiveModelChart, `FullLevelTopologicalAtlas, `ActualBoundaryResidents]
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
#check @Poincare4D.ActualRegularMiddleLevelBoundary.exists_actual_regular_bottom_boundary_extension
#print axioms Poincare4D.ActualRegularMiddleLevelBoundary.exists_actual_regular_bottom_boundary_extension

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelBoundary.exists_actual_regular_top_boundary_extension
#print axioms Poincare4D.ActualRegularMiddleLevelBoundary.exists_actual_regular_top_boundary_extension

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelBoundary.exists_bottom_level_halfspace_chart
#print axioms Poincare4D.ActualRegularMiddleLevelBoundary.exists_bottom_level_halfspace_chart

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelBoundary.exists_top_level_halfspace_chart
#print axioms Poincare4D.ActualRegularMiddleLevelBoundary.exists_top_level_halfspace_chart

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelBoundary.fullLevelHalfspaceChartedSpace
#print axioms Poincare4D.ActualRegularMiddleLevelBoundary.fullLevelHalfspaceChartedSpace

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelBoundary.fullLevelHalfspace_isBoundaryPoint_iff
#print axioms Poincare4D.ActualRegularMiddleLevelBoundary.fullLevelHalfspace_isBoundaryPoint_iff

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelBoundary.actual_bottom_resident_has_halfspace_chart
#print axioms Poincare4D.ActualRegularMiddleLevelBoundary.actual_bottom_resident_has_halfspace_chart

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevelBoundary.actual_top_resident_has_halfspace_chart
#print axioms Poincare4D.ActualRegularMiddleLevelBoundary.actual_top_resident_has_halfspace_chart
