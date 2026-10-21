import ActualMarkedQuadrantFlattening
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`GrooveLinePush, `ActualAGroovePush, `ActualAQuadrantFlattening, `ActualGrooveFaceLaws, `ActualTwoGrooveFlattening, `ActualWholeFloorRibbon, `ActualMarkedQuadrantFlattening]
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

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.linePush_linePull

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.linePull_linePush

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.aOutside_iff_clearance

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.bOutside_of_a_changed_low

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.aPushHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.cell_iff_afterA_push

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenA

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenA_outer

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenA_old_imag_cut

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenBoth

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenBoth_outer

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.band_image_iff_aRim

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.full_floor_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.full_ceiling_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenBoth_full_floor_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenBoth_full_ceiling_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenBoth_old_imag_cut_iff

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.flattenBoth_old_real_cut_iff
