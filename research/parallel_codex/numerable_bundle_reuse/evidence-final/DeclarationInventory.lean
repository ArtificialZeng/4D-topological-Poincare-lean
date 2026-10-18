import MicrobundleBundleReduction
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`ClassifyingBundles.IsFiberBundle, `ClassifyingBundles.ContinuousSection, `ClassifyingBundles.Equiv, `ClassifyingBundles.ContinuousBundleHom, `ClassifyingBundles.ContinuousBundleIso, `ClassifyingBundles.IsContractibleIn, `ClassifyingBundles.OpenPartialHomeomorph, `Mathlib.Topology.Order.NhdsSet, `ClassifyingBundles.RealInduction, `Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle, `ClassifyingBundles.IsTrivialOn, `ClassifyingBundles.PositivePartition, `ClassifyingBundles.PartitionOfUnity, `Mathlib.Topology.Separation.PerfectlyNormal, `ClassifyingBundles.IsCozeroSet, `ClassifyingBundles.NumerableCover, `ClassifyingBundles.NumerableBundle, `ContractibleEuclideanBundle, `SectionPreservingTrivialization, `MicrobundleBundleReduction]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}"
