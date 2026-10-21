import TargetInnerCutProduct
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TargetInnerCutBoundaryBijective, `TargetInnerCutNormalization, `TargetInnerCutPerimeter, `TargetInnerCutProduct, `TargetInnerCutFlattening, `TargetInnerCutRectangle, `TargetInnerFloorArc, `TargetInnerFloorHeight, `TargetInnerCutCeilingArc, `TargetInnerCutCeilingImage, `TargetInnerCutBoundaryShape]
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


#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerHeightUnitHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerSourceParameter

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.fractions_order

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.range_normalizedInnerCeiling

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.normalizedInnerCeiling_zero

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.normalizedInnerCeiling_one

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerPerimeterMap

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerBoundaryMap_injective

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerBoundaryMap_surjective

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerBoundaryHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct_floor

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct_ceiling

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct_centralLeft

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct_centralRight

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.innerCutFlattening

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.realInnerCutRectangle

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.innerFloorHeightHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.innerCeilingBoundaryHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.realInnerCutRectangle_ceiling_iff

#check Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct

#check Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct_floor

#check Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct_ceiling

#check Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct_centralLeft

#check Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut.innerCutProduct_centralRight
