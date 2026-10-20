import ActualFiniteCriticalValueSeparation
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`FiniteShiftAvoidance, `ActualSingleCriticalValueSeparation, `ActualFiniteCriticalValueSeparation]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        unless seen.contains m do seen := seen.push m
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing mathematical module"
  if count < 6 then throwError "Unexpectedly small all-owned set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualFiniteCriticalValueSeparation.exists_small_shift_avoiding
#check @Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_shift_avoiding_finite_with_support
#check @Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_shift_avoiding_finite
#check @Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_finset_critical_value_separation_with_support
#check @Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_finite_critical_value_separation_with_support
#check @Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_finite_critical_value_separation

#print axioms Poincare4D.ActualFiniteCriticalValueSeparation.exists_small_shift_avoiding
#print axioms Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_shift_avoiding_finite_with_support
#print axioms Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_shift_avoiding_finite
#print axioms Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_finset_critical_value_separation_with_support
#print axioms Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_finite_critical_value_separation_with_support
#print axioms Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_finite_critical_value_separation
