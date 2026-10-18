import ActualNativeCompleteDynamics
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    let path ← findOLean m
    liftIO <| IO.println s!"LOADER\t{m}\t{path}"
  let targets : Array Name := #[`NativeHalfspaceCoordinates, `NativeChartExtension, `NativeCoordinateCurves, `CappedCoordinateTangency, `CappedAmbientExtension, `AmbientHalfspaceInvariance, `NativeCoordinateTransport, `CappedAmbientLocalFlow, `CappedBoundaryLocalFlow, `NativeInteriorLocalFlow, `CappedUniformLocalFlow, `NativeUniformTime, `CappedNativeCompleteness, `NativeCompleteSlabDynamics, `ActualNativeCompleteDynamics, `DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Basic, `DifferentialGeometry.Analysis.Calculus.IteratedDerivative.DirectionalJets, `DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.ProductMatching, `DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric, `DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe then
          throwError "Unsafe declaration: {n}"
        if ci.isAxiom then
          throwError "Unexpected axiomatic declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs}"
  if count == 0 then throwError "Empty declaration audit"
  liftIO <| IO.println s!"COUNT\t{count}"
