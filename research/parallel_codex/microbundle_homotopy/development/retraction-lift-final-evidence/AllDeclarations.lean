import BundleRetractionLift
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  liftIO <| IO.println s!"TARGET\t{← findOLean `BundleRetractionLift}"
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `BundleRetractionLift then
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#print axioms PunctureSmoothing.Microbundle.GermEquiv.liftBaseMap
#print axioms PunctureSmoothing.Microbundle.GermEquiv.liftBaseMap_source
#print axioms PunctureSmoothing.Microbundle.GermEquiv.liftBaseMap_apply
#print axioms PunctureSmoothing.Microbundle.GermEquiv.liftBaseMap_mem_source_of_fixed
#print axioms PunctureSmoothing.Microbundle.GermEquiv.liftBaseMap_eq_self
#print axioms PunctureSmoothing.Microbundle.GermEquiv.mk.congr_simp
#print axioms PunctureSmoothing.Microbundle.mk.congr_simp
