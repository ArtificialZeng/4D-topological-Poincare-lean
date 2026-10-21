import ActualSlabMarkedFaces
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ActualFiniteSlabSmoothStructure, `ActualInteriorSlabLowerCorner, `ActualInteriorSlabLowerSmooth, `ActualInteriorSlabUpperCorner, `ActualInteriorSlabUpperSmooth, `ActualNativePhysicalNormal, `ActualSlabAllLocalCorners, `ActualSlabBottomLowerCorner, `ActualSlabBottomLowerSmooth, `ActualSlabBottomUpperCorner, `ActualSlabBottomUpperSmooth, `ActualSlabMarkedFaces, `ActualSlabTopLowerCorner, `ActualSlabTopLowerSmooth, `ActualSlabTopUpperCorner, `ActualSlabTopUpperSmooth, `CompactSlabCornerModel, `CornerSmoothPrimitives, `InteriorHeightOpenCoordinates, `NativeInactiveCutChart, `SlabQuarterCoordinates, `SlabStrictWindowChart, `SlabUpperQuarterCoordinates ]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

set_option pp.piBinderTypes true
#check @Poincare4D.ActualCompactSlabCorners.exists_actual_slab_smooth_corner
#print axioms Poincare4D.ActualCompactSlabCorners.exists_actual_slab_smooth_corner
#check @Poincare4D.ActualCompactSlabCorners.exists_actual_finite_slab_corner_atlas
#print axioms Poincare4D.ActualCompactSlabCorners.exists_actual_finite_slab_corner_atlas
#check @Poincare4D.ActualCompactSlabCorners.finiteSlabChartedSpace
#print axioms Poincare4D.ActualCompactSlabCorners.finiteSlabChartedSpace
#check @Poincare4D.ActualCompactSlabCorners.finiteSlab_isManifold
#print axioms Poincare4D.ActualCompactSlabCorners.finiteSlab_isManifold
#check @Poincare4D.ActualCompactSlabCorners.finiteSlab_native_inclusion_smooth
#print axioms Poincare4D.ActualCompactSlabCorners.finiteSlab_native_inclusion_smooth
#check @Poincare4D.ActualCompactSlabCorners.exists_actual_compact_slab_smooth_structure
#print axioms Poincare4D.ActualCompactSlabCorners.exists_actual_compact_slab_smooth_structure
#check @Poincare4D.ActualCompactSlabCorners.actual_slab_faces_closed
#print axioms Poincare4D.ActualCompactSlabCorners.actual_slab_faces_closed
#check @Poincare4D.ActualCompactSlabCorners.actual_slab_faces_compact
#print axioms Poincare4D.ActualCompactSlabCorners.actual_slab_faces_compact
#check @Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.lower_bottom_edge_iff
#print axioms Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.lower_bottom_edge_iff
#check @Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.lower_top_edge_iff
#print axioms Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.lower_top_edge_iff
#check @Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.upper_bottom_edge_iff
#print axioms Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.upper_bottom_edge_iff
#check @Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.upper_top_edge_iff
#print axioms Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.upper_top_edge_iff
#check @Poincare4D.ActualCompactSlabCorners.lowerFace
#print axioms Poincare4D.ActualCompactSlabCorners.lowerFace
#check @Poincare4D.ActualCompactSlabCorners.upperFace
#print axioms Poincare4D.ActualCompactSlabCorners.upperFace
#check @Poincare4D.ActualCompactSlabCorners.bottomFace
#print axioms Poincare4D.ActualCompactSlabCorners.bottomFace
#check @Poincare4D.ActualCompactSlabCorners.topFace
#print axioms Poincare4D.ActualCompactSlabCorners.topFace
#check @Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart
#print axioms Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart
#check @Poincare4D.ActualCompactSlabCorners.FiniteMarkedSlabCornerAtlas
#print axioms Poincare4D.ActualCompactSlabCorners.FiniteMarkedSlabCornerAtlas
