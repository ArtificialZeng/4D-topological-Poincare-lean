import NativeTubeRoleNormalDictionary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality TransverseSphereIntersections
open ActualWhitneyMeetingEndpointSignComparison ActualMorseSphereNormalFraming ActualSheetCoefficients

/-- The actual normal-ball inclusion in its selected open-subset atlas has
its canonical model derivative. This is proved from the real inclusion
chain rule; no K factor was silently discarded in the sign dictionary. -/
theorem actual_normalBallValueDerivative_eq_refl {s : ℝ} (b : NormalBall s) :
    normalBallValueDerivative b = ContinuousLinearEquiv.refl ℝ NativeTwo := by
  apply ContinuousLinearEquiv.ext
  funext z
  dsimp only [normalBallValueDerivative,ContinuousLinearEquiv.trans_apply]
  rw [openInclusionDerivative_apply,DifferentialGeometry.mfderiv_subtype_val,
    chartTangentEquiv_eq_model]
  rfl

/-- Equal-set sphere transport is canonical in the SAME native model, as
proved by the actual source-chart derivative cancellation. -/
theorem actual_cellSphere_mfderiv_eq_id (u : CellBoundary 3) :
    mfderiv 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) cellSphereDiffeomorph u =
      ContinuousLinearMap.id ℝ NativeTwo := by
  have h := cell_source_chart_derivative u
  rw [chartTangentEquiv_eq_model,chartTangentEquiv_eq_model] at h
  exact h

#print axioms actual_normalBallValueDerivative_eq_refl
#print axioms actual_cellSphere_mfderiv_eq_id
end Poincare4D.ActualNativeTubeRoleCoefficient
