import ActualBarrierFieldTrace
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalSafeSlabRadii,`ActualSafeSlabGeometry,`OriginalSafeSlabField,`ActualMovedBeltSafeSlab,`ActualBarrierFieldTrace]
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


#check @Poincare4D.ActualCriticalSafeSlab.shellRadii_order
#print axioms Poincare4D.ActualCriticalSafeSlab.shellRadii_order


#check @Poincare4D.ActualCriticalSafeSlab.safeSlab
#print axioms Poincare4D.ActualCriticalSafeSlab.safeSlab


#check @Poincare4D.ActualCriticalSafeSlab.matchingAnnulus
#print axioms Poincare4D.ActualCriticalSafeSlab.matchingAnnulus


#check @Poincare4D.ActualCriticalSafeSlab.safeSlab_compact
#print axioms Poincare4D.ActualCriticalSafeSlab.safeSlab_compact


#check @Poincare4D.ActualCriticalSafeSlab.matchingAnnulus_closed
#print axioms Poincare4D.ActualCriticalSafeSlab.matchingAnnulus_closed


#check @Poincare4D.ActualCriticalSafeSlab.matchingAnnulus_subset_actualShell
#print axioms Poincare4D.ActualCriticalSafeSlab.matchingAnnulus_subset_actualShell


#check @Poincare4D.ActualCriticalSafeSlab.safeSlab_native_noncritical
#print axioms Poincare4D.ActualCriticalSafeSlab.safeSlab_native_noncritical


#check @Poincare4D.ActualCriticalSafeSlab.nativeSlabSingleton_of_puncturedGap_injective
#print axioms Poincare4D.ActualCriticalSafeSlab.nativeSlabSingleton_of_puncturedGap_injective


#check @Poincare4D.ActualCriticalSafeSlab.joint_chart_zero_eq
#print axioms Poincare4D.ActualCriticalSafeSlab.joint_chart_zero_eq


#check @Poincare4D.ActualCriticalSafeSlab.exists_joint_safe_slab_field
#print axioms Poincare4D.ActualCriticalSafeSlab.exists_joint_safe_slab_field


#check @Poincare4D.ActualCriticalSafeSlab.exists_joint_safe_slab_field_of_injective_punctured_gap
#print axioms Poincare4D.ActualCriticalSafeSlab.exists_joint_safe_slab_field_of_injective_punctured_gap


#check @Poincare4D.ActualCriticalSafeSlab.exists_actual_next_belt_safe_slab
#print axioms Poincare4D.ActualCriticalSafeSlab.exists_actual_next_belt_safe_slab


#check @Poincare4D.ActualCriticalSafeSlab.barrierSphereTrace_subset_matching_safe
#print axioms Poincare4D.ActualCriticalSafeSlab.barrierSphereTrace_subset_matching_safe


#check @Poincare4D.ActualCriticalSafeSlab.actualField_radius_rate_on_barrier
#print axioms Poincare4D.ActualCriticalSafeSlab.actualField_radius_rate_on_barrier
