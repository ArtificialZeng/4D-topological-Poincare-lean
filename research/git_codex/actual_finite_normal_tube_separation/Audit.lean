import ActualSeparatedNormalProducts
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`FiniteCompactSeparation,`FiniteTubeRadii,`ActualJointTubeFamily,`ActualSeparatedNormalProducts]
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
  unless targets.all seen.contains do throwError "Missing actual finite tube module"
  if count < 20 then throwError "Unexpectedly small all-owned tube set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.FiniteNormalTubeSeparation.exists_pairwise_disjoint_open_neighborhoods
#check @Poincare4D.FiniteNormalTubeSeparation.exists_finite_separated_tube_radii
#check @Poincare4D.FiniteNormalTubeSeparation.originalZero_belt
#check @Poincare4D.FiniteNormalTubeSeparation.originalZero_attaching
#check @Poincare4D.FiniteNormalTubeSeparation.originalZero_pairwise
#check @Poincare4D.FiniteNormalTubeSeparation.same_point_mixed_zero_ne
#check @Poincare4D.FiniteNormalTubeSeparation.restrictedCarrier_eq_tube_range
#check @Poincare4D.FiniteNormalTubeSeparation.exists_actual_finite_separated_normal_products
#print axioms Poincare4D.FiniteNormalTubeSeparation.exists_pairwise_disjoint_open_neighborhoods
#print axioms Poincare4D.FiniteNormalTubeSeparation.exists_finite_separated_tube_radii
#print axioms Poincare4D.FiniteNormalTubeSeparation.originalZero_pairwise
#print axioms Poincare4D.FiniteNormalTubeSeparation.exists_actual_finite_separated_normal_products
