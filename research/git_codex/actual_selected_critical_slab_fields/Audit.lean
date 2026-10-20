import OriginalSelectedCriticalSlabDynamics
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`SelectedCriticalSlabConditions,
    `SelectedCriticalSlabFields, `OriginalSelectedCriticalSlabDynamics]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for mod in owned do
    let mut localCount := 0
    for (n, ci) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? n then
        if env.header.moduleNames[idx.toNat]! == mod then
          let axioms ← collectAxioms n
          unless axioms.all allowed.contains do
            throwError "Nonstandard axioms for {n}: {axioms}"
          if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
              (Lean.Compiler.getImplementedBy? env n).isSome then
            throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
          liftIO <| IO.println s!"AUDIT\t{n}\t{axioms}"
          localCount := localCount + 1
    if localCount == 0 then throwError "No owned declarations in {mod}"
    liftIO <| IO.println s!"MODULE\t{mod}\t{localCount}"
    count := count + localCount
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualSelectedCriticalSlabFields.exists_original_selected_critical_slab_dynamics
#print axioms Poincare4D.ActualSelectedCriticalSlabFields.exists_original_selected_critical_slab_dynamics
