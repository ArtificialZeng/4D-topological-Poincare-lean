import EuclideanInteriorLevelAtlas
import ActualHeightResident
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeInteriorLevel, `PointwiseLevelCharts,
    `InteriorLevelAtlas, `EuclideanInteriorLevelAtlas, `ActualHeightResident]
  let mut count : Nat := 0
  for moduleName in owned do
    let mut moduleCount := 0
    for (n, ci) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? n then
        if env.header.moduleNames[idx.toNat]! == moduleName then
          let axs ← collectAxioms n
          unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
          if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
            throwError "Unsafe/partial/implementedBy: {n}"
          if ci.isAxiom then throwError "Owned axiom: {n}"
          count := count + 1
          moduleCount := moduleCount + 1
          liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevel.exists_actual_interior_level_chart

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevel.interiorLevelEuclideanChartedSpace

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevel.interiorLevelEuclideanIsManifold

set_option pp.universes true in
#check @Poincare4D.ActualRegularMiddleLevel.interiorLevelEuclidean_inclusion_smooth

#print axioms Poincare4D.ActualRegularMiddleLevel.exists_actual_interior_level_chart
#print axioms Poincare4D.ActualRegularMiddleLevel.interiorLevelEuclideanIsManifold
#print axioms Poincare4D.ActualRegularMiddleLevel.interiorLevelEuclidean_inclusion_smooth
#print axioms Poincare4D.ActualRegularMiddleLevel.physical_height_noncritical
#print axioms Poincare4D.ActualRegularMiddleLevel.actualHeightLevel_has_chart
