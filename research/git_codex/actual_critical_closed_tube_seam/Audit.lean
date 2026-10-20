import OriginalSelectedClosedSeam
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SeamTubeGeometry, `CriticalClosedSeam, `OriginalSelectedClosedSeam]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count+1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualCriticalClosedTubeSeam.seamRadius_order
#check @Poincare4D.ActualCriticalClosedTubeSeam.seamBeltRadius_lt_handleRadius
#check @Poincare4D.ActualCriticalClosedTubeSeam.seamBeltRadius_gt_old
#check @Poincare4D.ActualCriticalClosedTubeSeam.openAttachingTubeImage_eq
#check @Poincare4D.ActualCriticalClosedTubeSeam.openBeltTubeImage_eq
#check @Poincare4D.ActualCriticalClosedTubeSeam.isClosed_incomingSeamComplement
#check @Poincare4D.ActualCriticalClosedTubeSeam.isClosed_outgoingSeamComplement
#check @Poincare4D.ActualCriticalClosedTubeSeam.closedSeamAttaching_subset_barrier
#check @Poincare4D.ActualCriticalClosedTubeSeam.closedSeamBelt_subset_barrier
#check @Poincare4D.ActualCriticalClosedTubeSeam.incomingSeam_subset_literal
#check @Poincare4D.ActualCriticalClosedTubeSeam.outgoingSeam_subset_literal
#check @Poincare4D.ActualCriticalClosedTubeSeam.attaching_boundary_mem_closedComplement
#check @Poincare4D.ActualCriticalClosedTubeSeam.belt_boundary_mem_closedComplement
#check @Poincare4D.ActualCriticalClosedTubeSeam.model_forward_seam
#check @Poincare4D.ActualCriticalClosedTubeSeam.local_openTube_iff
#check @Poincare4D.ActualCriticalClosedTubeSeam.canonicalLiteral_openTube_iff
#check @Poincare4D.ActualCriticalClosedTubeSeam.closedSeamHomeomorph
#check @Poincare4D.ActualCriticalClosedTubeSeam.canonicalLiteral_seam
#check @Poincare4D.ActualCriticalClosedTubeSeam.closedSeamHomeomorph_seam
#check @Poincare4D.ActualCriticalClosedTubeSeam.closedSeamHomeomorph_symm_seam
#check @Poincare4D.ActualCriticalClosedTubeSeam.closedSeamHomeomorph_eq_canonicalDiffeomorph
#check @Poincare4D.ActualCriticalClosedTubeSeam.closedSeamHomeomorph_symm_eq_canonicalDiffeomorph
#check @Poincare4D.ActualCriticalClosedTubeSeam.exists_original_selected_closed_tube_seam
#print axioms Poincare4D.ActualCriticalClosedTubeSeam.closedSeamHomeomorph_seam
#print axioms Poincare4D.ActualCriticalClosedTubeSeam.closedSeamHomeomorph
#print axioms Poincare4D.ActualCriticalClosedTubeSeam.exists_original_selected_closed_tube_seam
