import GenericLocalRegularFactorization
import GenericFiniteFactorizationCover
import Lean

#check LashofGenericRegularAmbient.exists_local_regular_ambient_factorization
#check LashofGenericRegularAmbient.exists_centered_chart
#check LashofGenericRegularAmbient.exists_finite_fixed_factorization_cover
#check LashofGenericRegularAmbient.unit_euclidean4_inclusion_witness

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`GenericLocalRegularFactorization, `GenericFiniteFactorizationCover]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let owner := env.header.moduleNames[i.toNat]!
      if targets.contains owner then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Rejected declaration {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Bad axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
