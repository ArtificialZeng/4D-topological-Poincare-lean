import OriginalLocalExtension
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if #[`AlphaRectangles, `AlphaRectanglePhase, `CylinderImageStrip, `CompactEmbeddingFamily, `ParametricConjugation, `CylinderStretch, `CylinderStretchControl, `CylinderOrbitFibers, `CylinderPasting, `CylinderQuotient, `CylinderInteriorOpen, `AlphaPlane, `AlphaFour, `AlphaConjugatedFamily, `CylinderIdentity, `CylinderTorusHomeomorph, `CylinderCentralAgreement, `OriginalTorusFamily, `SmallTorusLift, `ParametricRadialCompactification, `OriginalLocalExtension].contains env.header.moduleNames[i.toNat]! then
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL	{env.header.moduleNames[i.toNat]!}	{n}	{n.isInternalDetail}	{isPrivateName n}	{axs.toList}"
