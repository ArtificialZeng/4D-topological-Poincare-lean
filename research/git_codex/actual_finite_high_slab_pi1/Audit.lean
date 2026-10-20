import ActualFiniteHighSlabPi1
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualSingletonStageConnectivity,`RegularStageConnectivity,`SameOriginalHighCrossing,`FiniteHighSlabInduction,`ActualFiniteHighSlabPi1]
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
#check @Poincare4D.ActualFiniteHighSlabPi1.exists_actual_native_stage_connected_inclusion_pi1
#print axioms Poincare4D.ActualFiniteHighSlabPi1.exists_actual_native_stage_connected_inclusion_pi1


set_option pp.universes true in
#check @Poincare4D.ActualFiniteHighSlabPi1.upper_pathConnected_of_strong_retraction
#print axioms Poincare4D.ActualFiniteHighSlabPi1.upper_pathConnected_of_strong_retraction


set_option pp.universes true in
#check @Poincare4D.ActualFiniteHighSlabPi1.actual_regular_connected_inclusion_pi1
#print axioms Poincare4D.ActualFiniteHighSlabPi1.actual_regular_connected_inclusion_pi1


set_option pp.universes true in
#check @Poincare4D.ActualFiniteHighSlabPi1.sublevel_inclusion_pi1_trans
#print axioms Poincare4D.ActualFiniteHighSlabPi1.sublevel_inclusion_pi1_trans


set_option pp.universes true in
#check @Poincare4D.ActualFiniteHighSlabPi1.exists_same_original_connected_high_crossing
#print axioms Poincare4D.ActualFiniteHighSlabPi1.exists_same_original_connected_high_crossing


set_option pp.universes true in
#check @Poincare4D.ActualFiniteHighSlabPi1.criticalSlab_finite
#print axioms Poincare4D.ActualFiniteHighSlabPi1.criticalSlab_finite


set_option pp.universes true in
#check @Poincare4D.ActualFiniteHighSlabPi1.actual_finite_high_slab_of_critical_count
#print axioms Poincare4D.ActualFiniteHighSlabPi1.actual_finite_high_slab_of_critical_count


set_option pp.universes true in
#check @Poincare4D.ActualFiniteHighSlabPi1.actual_finite_high_slab_pi1
#print axioms Poincare4D.ActualFiniteHighSlabPi1.actual_finite_high_slab_pi1


set_option pp.universes true in
#check @Poincare4D.ActualFiniteHighSlabPi1.actual_ordered_upper_slab_pi1
#print axioms Poincare4D.ActualFiniteHighSlabPi1.actual_ordered_upper_slab_pi1
