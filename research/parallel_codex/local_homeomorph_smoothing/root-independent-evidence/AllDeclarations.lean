import LocalHomeomorphSmoothing
#print axioms PunctureSmoothing.LocalHomeomorphSmoothing.exists_smooth_structure
#print axioms PunctureSmoothing.LocalHomeomorphSmoothing.exists_euclidean_smooth_structure
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`LocalHomeomorphSmoothing, `DifferentialGeometry.Topology.Manifold.CoveringAtlas]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
