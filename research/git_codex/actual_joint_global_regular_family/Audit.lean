import NormalizedRegularFamily
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods : Array Name := #[`GlobalJointRegularity, `ActualRegularJointFamily, `NormalizedRegularFamily]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if mods.contains env.header.moduleNames[idx.toNat]! then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  if count != 11 then throwError "Expected eleven owned declarations including generated equations, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"
set_option pp.universes true in
#check @Poincare4D.ActualJointGlobalRegularFamily.exists_actual_global_regular_joint_family
#print axioms Poincare4D.ActualJointGlobalRegularFamily.exists_actual_global_regular_joint_family
#print axioms Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily_noncritical_of_isolated_band
