import ActualForcedTailExcursion
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualForcedTailExcursion]
  let moduleNames := env.header.moduleNames
  let mut count : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy {n}"
        if ci.isAxiom then throwError "Owned axiom {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count == 0 then throwError "No module-owned declarations audited"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print axioms Poincare4D.ActualForcedTailExcursion.continuous_curve_mem_retained_component
#print axioms Poincare4D.ActualForcedTailExcursion.exists_bottom_negative_excursion
#print axioms Poincare4D.ActualForcedTailExcursion.exists_top_negative_excursion
#check @Poincare4D.ActualForcedTailExcursion.exists_bottom_negative_excursion
#check @Poincare4D.ActualForcedTailExcursion.exists_top_negative_excursion
