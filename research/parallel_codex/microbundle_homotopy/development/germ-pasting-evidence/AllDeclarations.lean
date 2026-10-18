import LocallyFiniteGermPasting
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `LocallyFiniteGermPasting then
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#print axioms PunctureSmoothing.MicrobundleHomotopy.exists_common_section_neighborhood
#print axioms PunctureSmoothing.MicrobundleHomotopy.exists_continuous_section_germ_pasting
