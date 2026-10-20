import ActualBandAmbientEnds
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`NormalPlaneCutoff,`CompactNormalPlaneFlow,`NormalPlaneDynamics,`NormalProductDynamics,`CompactIdentityExtension,`SameTubeCompactDynamics,`ActualTubeAmbientDynamics,`AmbientTransverseParallelSlices,`ActualBandAmbientBelt,`ActualBandAmbientEnds]
  let externalTargets : Array Name := #[`FiniteNormalReadingRegularValues,`FiniteTransverseParallelSlices]
  let referenceTargets : Array Name := #[`DifferentialGeometry.External.TauCeti.Analysis.ODE.UniformTime,`DifferentialGeometry.External.TauCeti.Analysis.ODE.Regularity,`DifferentialGeometry.External.TauCeti.Geometry.Manifold.MFDeriv.Curve,`DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Basic,`DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Extension,`DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Maximal,`DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.EuclideanCk,`DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.EuclideanLocalCk,`DifferentialGeometry.Analysis.ODE.Flow.LocalIntegralCurve,`DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.SmoothDependence,`DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  let mut extCount : Nat := 0
  let mut referenceCount : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m || externalTargets.contains m || referenceTargets.contains m then
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Unproved mathematical axiom: {n}"
        if targets.contains m then count:=count+1
        else if externalTargets.contains m then extCount:=extCount+1
        else referenceCount:=referenceCount+1
        unless seen.contains m do seen:=seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless (targets++externalTargets++referenceTargets).all seen.contains do
    throwError "Missing audited source"
  liftIO <| IO.println s!"COUNT_OWNED\t{count}"
  liftIO <| IO.println s!"COUNT_EXTERNAL_DS092\t{extCount}"
  liftIO <| IO.println s!"COUNT_REFERENCE\t{referenceCount}"

#check @Poincare4D.ActualTubeParallelAmbientIsotopy.compactPlaneFlow_domain_univ
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.normalPlaneFlow_zero_segment
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_joint_smooth
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_zero_section
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.exists_actual_ambient_finite_transverse_parallel_slice
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.exists_actual_band_ambient_transverse_belt
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.actualJointBandAmbientBelt_fixes_ends
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.compactPlaneFlow_domain_univ
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.normalPlaneFlow_zero_segment
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_joint_smooth
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_zero_section
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.exists_actual_ambient_finite_transverse_parallel_slice
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.exists_actual_band_ambient_transverse_belt
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.actualJointBandAmbientBelt_fixes_ends
