import CappedMorseCorrection

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`DifferentialGeometry.Topology.Morse.RelativePerturbation, `DifferentialGeometry.Topology.Morse.RelativePerturbationFamily, `DifferentialGeometry.Topology.Morse.HessianNaturality, `DifferentialGeometry.Topology.Morse.RelativePerturbationChart, `DifferentialGeometry.Topology.Morse.RelativePerturbationDifferential, `DifferentialGeometry.Topology.Morse.RegularZeroCoordinates, `DifferentialGeometry.Topology.Manifold.RegularZero.Atlas, `DifferentialGeometry.Topology.Morse.RegularZeroAtlas, `DifferentialGeometry.Topology.Morse.CriticalImageNull, `DifferentialGeometry.Topology.Morse.RelativePerturbationZeroLocus, `DifferentialGeometry.Topology.Manifold.RegularZero.Tangent, `DifferentialGeometry.Topology.Morse.RegularZeroTangent, `DifferentialGeometry.Topology.Morse.RelativePerturbationHessian, `DifferentialGeometry.Topology.Morse.RelativePerturbationManifold, `DifferentialGeometry.Topology.Morse.RelativePerturbationPositive, `DifferentialGeometry.Topology.Morse.RelativePerturbationMorse, `DifferentialGeometry.Topology.Morse.RelativePerturbationAvoidance, `DifferentialGeometry.Topology.Morse.CriticalFinite, `DifferentialGeometry.Topology.Morse.RelativeApproximation, `InteriorMorseStability, `RelativeMorseCorrection, `CappedMorseCorrection]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}"
