import MicrobundleBundleReduction
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`ClassifyingBundles.IsFiberBundle, `ClassifyingBundles.ContinuousSection, `ClassifyingBundles.Equiv, `ClassifyingBundles.ContinuousBundleHom, `ClassifyingBundles.ContinuousBundleIso, `ClassifyingBundles.IsContractibleIn, `ClassifyingBundles.OpenPartialHomeomorph, `Mathlib.Topology.Order.NhdsSet, `ClassifyingBundles.RealInduction, `Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle, `ClassifyingBundles.IsTrivialOn, `ClassifyingBundles.PositivePartition, `ClassifyingBundles.PartitionOfUnity, `Mathlib.Topology.Separation.PerfectlyNormal, `ClassifyingBundles.IsCozeroSet, `ClassifyingBundles.NumerableCover, `ClassifyingBundles.NumerableBundle, `ContractibleEuclideanBundle, `SectionPreservingTrivialization, `MicrobundleBundleReduction]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
