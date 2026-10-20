import ActualTargetWindowArchBProfile
import ActualTargetWindowCellFaces
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualTargetWindowCell, `ActualTargetWindowCellFaces, `ActualTargetWindowHookAProfile, `ActualTargetWindowArchAProfile, `ActualTargetWindowDeletionBranches, `ActualTargetWindowArchBProfile]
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

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.cells_cover

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.opposite_inter

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.floorFaceHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.outerFaceHomeomorph

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.bandApex_mem_all_cells

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.bandApex_not_on_flat_floor

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.hookAProfile_parameters

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.actualHookADeleted_iff_profile

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.actualArchADeleted_iff_profile

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.tube_core_window_cases

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.actualArchBDeleted_iff_profile

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.actualDeleted_iff_two_profiles

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.targetWindowCoord_iff_two_grooves

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowCell.cell_iff_two_grooves
