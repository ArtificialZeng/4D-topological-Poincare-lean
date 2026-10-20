import ActualIsolatedNativeDynamics
import ActualBoundaryAvoidingMorsePerturbation
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`ActualFiniteForbiddenCriticalValues,
    `ActualIsolatedNativeShift,`ActualIsolatedNativeDynamics,`ActualBoundaryAvoidingMorsePerturbation]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy {n}"
        if ci.isAxiom then throwError "Owned mathematical axiom {n}"
        count := count+1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing expected module"
  if count<20 then throwError "Too few owned declarations"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualFiniteForbiddenCriticalValues.exists_actual_finset_critical_value_separation_avoiding_with_support
#check @Poincare4D.ActualFiniteForbiddenCriticalValues.exists_actual_finset_critical_value_separation_avoiding
#check @Poincare4D.NativeBoundaryValueAvoidance.IsolatedNativeShift
#check @Poincare4D.NativeBoundaryValueAvoidance.exists_isolated_native_critical_shift
#check @Poincare4D.NativeBoundaryValueAvoidance.exists_original_isolated_native_gradient_dynamics
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.exists_original_global_boundary_avoiding_morse_perturbation
#print axioms Poincare4D.ActualFiniteForbiddenCriticalValues.exists_actual_finset_critical_value_separation_avoiding_with_support
#print axioms Poincare4D.ActualFiniteForbiddenCriticalValues.exists_actual_finset_critical_value_separation_avoiding
#print axioms Poincare4D.NativeBoundaryValueAvoidance.exists_isolated_native_critical_shift
#print axioms Poincare4D.NativeBoundaryValueAvoidance.exists_original_isolated_native_gradient_dynamics
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.exists_original_global_boundary_avoiding_morse_perturbation
