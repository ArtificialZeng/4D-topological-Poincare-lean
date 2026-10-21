import TargetPositiveCellProduct
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TargetCeilingSwapFormula, `TargetCentralAxisEdges, `TargetCentralEdgeMarkings, `TargetCutAxisPreimages, `TargetCutOuterPreimages, `TargetFloorBandReflection, `TargetFloorPageReflection, `TargetFloorReflection, `TargetImaginaryInnerCutProduct, `TargetImaginaryOuterCutMarkings, `TargetImaginaryOuterCutProduct, `TargetInnerCutBoundaryShape, `TargetInnerCutCeilingArc, `TargetInnerCutCeilingImage, `TargetInnerCutFlattening, `TargetInnerCutRectangle, `TargetInnerFloorArc, `TargetInnerFloorHeight, `TargetMarkedCellCeiling, `TargetMarkedFaceSeparation, `TargetOuterCylinderEndPreimages, `TargetPositiveCellProduct, `TargetQuarterBoundaryContinuity, `TargetQuarterBoundaryCutPreimages, `TargetQuarterBoundaryEndPreimages, `TargetQuarterBoundaryFrontier, `TargetQuarterBoundaryInjective, `TargetQuarterBoundaryOuterPreimage, `TargetQuarterBoundarySurjective, `TargetQuarterBoundaryValue, `TargetQuarterCellProductMarkings, `TargetQuarterMarkedBoundary, `TargetQuarterOuterCylinder, `TargetQuarterOuterCylinderImage, `TargetQuarterSourceBoundary, `TargetQuarterSwap, `TargetSignedMarkingReflection]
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

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_floor

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_ceiling

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_outer

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_real_cut_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_imag_cut_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterCellProduct

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterCellProduct_boundary

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterCellProduct_frontier_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterCellProduct_real_cut_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterCellProduct_imag_cut_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterBoundaryHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterBoundaryFrontierMap_injective

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterBoundaryFrontierMap_surjective

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.continuousOn_quarterBoundaryValue

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.quarterOuterCylinderHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.imaginaryOuterCutProduct

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.imaginaryInnerCutProduct

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.mirror_axisEdge

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.outerCutProduct_axis_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.innerCutProduct_axis_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.outerCutProduct_outer_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.innerCutProduct_not_outer

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.realInnerCutRectangle

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.innerFloorHeightHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.innerCeilingBoundaryHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.prescribed_ceiling_same_positive_cell_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.signedCellHomeomorph

#check @Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct
#check @Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_floor
#check @Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_ceiling
#check @Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_outer
#check @Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_real_cut_iff
#check @Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.positiveCellProduct_imag_cut_iff
