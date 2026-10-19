import NativeRegularTubeSmooth
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CanonicalCellSphere, `SmoothNormalProductDomain, `ActualTubeAmbientSmooth, `NativeRegularTubeSmooth]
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
#check @Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3Sphere
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3Sphere

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3ChartedSpace
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3ChartedSpace

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3IsManifold
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3IsManifold

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3_val_smooth
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3_val_smooth

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.normalSphereProduct_val_smooth
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.normalSphereProduct_val_smooth

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.beltTube_ambient_contMDiff
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.beltTube_ambient_contMDiff

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.attachingTube_ambient_contMDiff
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.attachingTube_ambient_contMDiff

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.actual_indexTwo_beltTube_smooth
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.actual_indexTwo_beltTube_smooth

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.actual_indexTwo_beltSphere_smooth
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.actual_indexTwo_beltSphere_smooth

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.actual_indexThree_attachingTube_smooth
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.actual_indexThree_attachingTube_smooth

set_option pp.universes true in
#check @Poincare4D.ActualSmoothMorseNormalProducts.actual_indexThree_attachingSphere_smooth
#print axioms Poincare4D.ActualSmoothMorseNormalProducts.actual_indexThree_attachingSphere_smooth
