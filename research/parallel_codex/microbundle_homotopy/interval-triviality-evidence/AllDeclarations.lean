import IntervalTriviality
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if #[`MicrobundlePullback, `IntervalLocalTriviality, `LocallyFiniteGermPasting, `BundleMapRepresentatives, `BundleRetractionLift, `PullbackBundleMaps, `ParametricOpenEmbedding, `BundleMapLocalEquivalence, `HalfIntervalTriviality, `IntervalTriviality].contains env.header.moduleNames[i.toNat]! then
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{env.header.moduleNames[i.toNat]!}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
