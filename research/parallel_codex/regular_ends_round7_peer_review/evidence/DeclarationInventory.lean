import RegularNeighborhoodConsumer

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`DifferentialGeometry.External.TauCeti.Analysis.Calculus.Sard.EqualDimension, `DifferentialGeometry.Analysis.Calculus.Rademacher, `DifferentialGeometry.Analysis.Integration.Measure.LipschitzChangeOfVariables, `DifferentialGeometry.Analysis.Calculus.Inverse.LocalSubmersion, `Mathlib.Analysis.Calculus.TaylorIntegral, `DifferentialGeometry.Analysis.Calculus.Sard, `DifferentialGeometry.Topology.Manifold.Sard, `CommonRegularLevels, `DifferentialGeometry.Topology.Manifold.LocalExtrema, `CappedRegularFrontiers, `ControlledRegularEnds, `DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSlice, `DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts, `CappedFaceCharts, `RegularNeighborhoodConsumer]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}"
