import EndpointForwardContinuity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWhitneyEndpointSignedMeeting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch ActualWholeWhitneyBoundarySection
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

omit [T2Space X] in
/-- Both actual original transverse meetings lie in the same second tube. -/
theorem original_endpoints_in_second_tube
    (_E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    A.arcs.leftExtension 0 ∈ Q ∧ A.arcs.leftExtension 1 ∈ Q := by
  constructor
  · rw [A.left_zero,A.meet₀]
    exact (S (b,A.v₀)).property
  · rw [A.left_one,A.meet₁]
    exact (S (b,A.v₁)).property

/-- Genuine endpoint continuity; not restricted to punctured corner intervals. -/
theorem actual_endpoint_forward_determinants_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContinuousAt (forwardNormalDeterminant E) 0 ∧
    ContinuousAt (forwardNormalDeterminant E) 1 := by
  have h := original_endpoints_in_second_tube E
  exact ⟨forward_normal_determinant_continuousAt_in_tube E 0 h.1,
    forward_normal_determinant_continuousAt_in_tube E 1 h.2⟩

end Poincare4D.ActualWhitneyEndpointSignedMeeting
#print axioms Poincare4D.ActualWhitneyEndpointSignedMeeting.actual_endpoint_forward_determinants_continuous
