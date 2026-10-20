import OriginalBoundarySeparatedSingletonDynamics
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`SameOriginalCriticalWindow,
    `SameOriginalSingletonDynamics,`OriginalBoundarySeparatedSingletonDynamics]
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
  if count<30 then throwError "Too few owned declarations"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.SameOriginalSingletonDynamics.exists_same_original_critical_window
#check @Poincare4D.SameOriginalSingletonDynamics.exists_same_original_singleton_dynamics
#check @Poincare4D.SameOriginalSingletonDynamics.exists_original_boundary_separated_singleton_dynamics
#print axioms Poincare4D.SameOriginalSingletonDynamics.exists_same_original_critical_window
#print axioms Poincare4D.SameOriginalSingletonDynamics.exists_same_original_singleton_dynamics
#print axioms Poincare4D.SameOriginalSingletonDynamics.exists_original_boundary_separated_singleton_dynamics
