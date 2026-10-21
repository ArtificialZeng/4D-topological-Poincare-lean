import ActualSlabBottomLowerSmooth
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `CompactSlabCornerModel, `SlabQuarterCoordinates, `CornerSmoothPrimitives, `ActualSlabBottomLowerCorner, `ActualSlabBottomLowerSmooth ]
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
#check @Poincare4D.ActualCompactSlabCorners.Corner5
#print axioms Poincare4D.ActualCompactSlabCorners.Corner5
#check @Poincare4D.ActualCompactSlabCorners.CornerVector5
#print axioms Poincare4D.ActualCompactSlabCorners.CornerVector5
#check @Poincare4D.ActualCompactSlabCorners.cornerModel5
#print axioms Poincare4D.ActualCompactSlabCorners.cornerModel5
#check @Poincare4D.ActualCompactSlabCorners.cornerModel5_dimension
#print axioms Poincare4D.ActualCompactSlabCorners.cornerModel5_dimension
#check @Poincare4D.ActualCompactSlabCorners.slabSet
#print axioms Poincare4D.ActualCompactSlabCorners.slabSet
#check @Poincare4D.ActualCompactSlabCorners.Slab
#print axioms Poincare4D.ActualCompactSlabCorners.Slab
#check @Poincare4D.ActualCompactSlabCorners.lowerFace
#print axioms Poincare4D.ActualCompactSlabCorners.lowerFace
#check @Poincare4D.ActualCompactSlabCorners.upperFace
#print axioms Poincare4D.ActualCompactSlabCorners.upperFace
#check @Poincare4D.ActualCompactSlabCorners.bottomFace
#print axioms Poincare4D.ActualCompactSlabCorners.bottomFace
#check @Poincare4D.ActualCompactSlabCorners.topFace
#print axioms Poincare4D.ActualCompactSlabCorners.topFace
#check @Poincare4D.ActualCompactSlabCorners.isCompact_slabSet
#print axioms Poincare4D.ActualCompactSlabCorners.isCompact_slabSet
#check @Poincare4D.ActualCompactSlabCorners.lower_upper_disjoint
#print axioms Poincare4D.ActualCompactSlabCorners.lower_upper_disjoint
#check @Poincare4D.ActualCompactSlabCorners.bottom_top_disjoint
#print axioms Poincare4D.ActualCompactSlabCorners.bottom_top_disjoint
#check @Poincare4D.ActualCompactSlabCorners.CutSide
#print axioms Poincare4D.ActualCompactSlabCorners.CutSide
#check @Poincare4D.ActualCompactSlabCorners.PhysicalSide
#print axioms Poincare4D.ActualCompactSlabCorners.PhysicalSide
#check @Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart
#print axioms Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart
#check @Poincare4D.ActualCompactSlabCorners.FiniteMarkedSlabCornerAtlas
#print axioms Poincare4D.ActualCompactSlabCorners.FiniteMarkedSlabCornerAtlas
#check @Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.transition_smooth
#print axioms Poincare4D.ActualCompactSlabCorners.MarkedSlabCornerChart.transition_smooth
#check @Poincare4D.ActualCompactSlabCorners.nonnegativeHalfLine
#print axioms Poincare4D.ActualCompactSlabCorners.nonnegativeHalfLine
#check @Poincare4D.ActualCompactSlabCorners.BandFoot
#print axioms Poincare4D.ActualCompactSlabCorners.BandFoot
#check @Poincare4D.ActualCompactSlabCorners.bandFootProduct
#print axioms Poincare4D.ActualCompactSlabCorners.bandFootProduct
#check @Poincare4D.ActualCompactSlabCorners.quarterLeftChart
#print axioms Poincare4D.ActualCompactSlabCorners.quarterLeftChart
#check @Poincare4D.ActualCompactSlabCorners.quarterLeftChart_source
#print axioms Poincare4D.ActualCompactSlabCorners.quarterLeftChart_source
#check @Poincare4D.ActualCompactSlabCorners.quarterLeftChart_readout
#print axioms Poincare4D.ActualCompactSlabCorners.quarterLeftChart_readout
#check @Poincare4D.ActualCompactSlabCorners.quarterLeftChart_inverse_readout
#print axioms Poincare4D.ActualCompactSlabCorners.quarterLeftChart_inverse_readout
#check @Poincare4D.ActualCompactSlabCorners.closedBandRestriction
#print axioms Poincare4D.ActualCompactSlabCorners.closedBandRestriction
#check @Poincare4D.ActualCompactSlabCorners.closedBandRestriction_source
#print axioms Poincare4D.ActualCompactSlabCorners.closedBandRestriction_source
#check @Poincare4D.ActualCompactSlabCorners.closedBandRestriction_apply_val
#print axioms Poincare4D.ActualCompactSlabCorners.closedBandRestriction_apply_val
#check @Poincare4D.ActualCompactSlabCorners.closedBandRestriction_inverse_val
#print axioms Poincare4D.ActualCompactSlabCorners.closedBandRestriction_inverse_val
#check @Poincare4D.ActualCompactSlabCorners.halfLineOfReal
#print axioms Poincare4D.ActualCompactSlabCorners.halfLineOfReal
#check @Poincare4D.ActualCompactSlabCorners.halfLineOfReal_readout
#print axioms Poincare4D.ActualCompactSlabCorners.halfLineOfReal_readout
#check @Poincare4D.ActualCompactSlabCorners.contMDiffOn_halfLineOfReal
#print axioms Poincare4D.ActualCompactSlabCorners.contMDiffOn_halfLineOfReal
#check @Poincare4D.ActualCompactSlabCorners.halfLineVal_smooth
#print axioms Poincare4D.ActualCompactSlabCorners.halfLineVal_smooth
#check @Poincare4D.ActualCompactSlabCorners.corner_first_normal_smooth
#print axioms Poincare4D.ActualCompactSlabCorners.corner_first_normal_smooth
#check @Poincare4D.ActualCompactSlabCorners.corner_last_normal_smooth
#print axioms Poincare4D.ActualCompactSlabCorners.corner_last_normal_smooth
#check @Poincare4D.ActualCompactSlabCorners.corner_foot_smooth
#print axioms Poincare4D.ActualCompactSlabCorners.corner_foot_smooth
#check @Poincare4D.ActualCompactSlabCorners.cornerOfCoordinates
#print axioms Poincare4D.ActualCompactSlabCorners.cornerOfCoordinates
#check @Poincare4D.ActualCompactSlabCorners.contMDiffOn_cornerOfCoordinates
#print axioms Poincare4D.ActualCompactSlabCorners.contMDiffOn_cornerOfCoordinates
#check @Poincare4D.ActualCompactSlabCorners.exists_actual_bottom_lower_slab_corner
#print axioms Poincare4D.ActualCompactSlabCorners.exists_actual_bottom_lower_slab_corner
#check @Poincare4D.ActualCompactSlabCorners.exists_actual_bottom_lower_smooth_corner
#print axioms Poincare4D.ActualCompactSlabCorners.exists_actual_bottom_lower_smooth_corner
