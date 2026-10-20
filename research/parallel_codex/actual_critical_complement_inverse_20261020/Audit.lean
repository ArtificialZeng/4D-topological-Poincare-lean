import OriginalComplementHomeomorph
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualReverseHeightDynamics,`ActualReverseBarrierNoEntry,`ActualReverseProtectedCrossing,`ActualComplementHomeomorph,`OriginalComplementHomeomorph]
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


#check @Poincare4D.ActualCriticalComplementInverse.height_backward_bounds
#print axioms Poincare4D.ActualCriticalComplementInverse.height_backward_bounds


#check @Poincare4D.ActualCriticalComplementInverse.hasDerivAt_reverse_radius_zero
#print axioms Poincare4D.ActualCriticalComplementInverse.hasDerivAt_reverse_radius_zero


#check @Poincare4D.ActualCriticalComplementInverse.reverse_flow_avoids_closed_barrier
#print axioms Poincare4D.ActualCriticalComplementInverse.reverse_flow_avoids_closed_barrier


#check @Poincare4D.ActualCriticalComplementInverse.reverse_flow_original_height_eq
#print axioms Poincare4D.ActualCriticalComplementInverse.reverse_flow_original_height_eq


#check @Poincare4D.ActualCriticalComplementInverse.reverse_flow_reaches_original_incoming
#print axioms Poincare4D.ActualCriticalComplementInverse.reverse_flow_reaches_original_incoming


#check @Poincare4D.ActualCriticalComplementInverse.originalLevelComplement
#print axioms Poincare4D.ActualCriticalComplementInverse.originalLevelComplement


#check @Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph
#print axioms Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph


#check @Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph_apply_val
#print axioms Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph_apply_val


#check @Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph_symm_apply_val
#print axioms Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph_symm_apply_val


#check @Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph_ends
#print axioms Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph_ends


#check @Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph_symm_ends
#print axioms Poincare4D.ActualCriticalComplementInverse.protectedComplementHomeomorph_symm_ends


#check @Poincare4D.ActualCriticalComplementInverse.exists_joint_original_complement_homeomorph
#print axioms Poincare4D.ActualCriticalComplementInverse.exists_joint_original_complement_homeomorph
