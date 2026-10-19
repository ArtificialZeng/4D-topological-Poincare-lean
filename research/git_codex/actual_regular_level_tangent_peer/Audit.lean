import ActualLevelTangentIdentification
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`AmbientLevelTangent,`ActualLevelTangent,`ActualLevelTangentIdentification]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        unless seen.contains m do seen := seen.push m
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing actual tangent module"
  if count < 10 then throwError "Unexpectedly small actual tangent declaration set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualRegularLevelTangent.localRetraction_eventually_leftInverse
#check @Poincare4D.ActualRegularLevelTangent.localRetraction_smoothWithin
#check @Poincare4D.ActualRegularLevelTangent.inclusion_derivative_leftInverse
#check @Poincare4D.ActualRegularLevelTangent.inclusion_derivative_injective
#check @Poincare4D.ActualRegularLevelTangent.actualFullLevel_inclusion_derivative_injective
#check @Poincare4D.ActualRegularLevelTangent.actualFullLevel_derivative_comp_inclusion
#check @Poincare4D.ActualRegularLevelTangent.actualFullLevel_inclusion_range_le_ker
#check @Poincare4D.ActualRegularLevelTangent.actualFullLevel_native_derivative_ne_zero
#check @Poincare4D.ActualRegularLevelTangent.actualFullLevel_inclusion_range_eq_ker
#print axioms Poincare4D.ActualRegularLevelTangent.inclusion_derivative_leftInverse
#print axioms Poincare4D.ActualRegularLevelTangent.actualFullLevel_inclusion_derivative_injective
#print axioms Poincare4D.ActualRegularLevelTangent.actualFullLevel_inclusion_range_eq_ker
