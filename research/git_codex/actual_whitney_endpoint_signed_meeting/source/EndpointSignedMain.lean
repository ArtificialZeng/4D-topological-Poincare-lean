import EndpointSignedCore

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

theorem actual_whitney_endpoint_signed_meeting : endpointSignedMeetingTarget :=
  endpointSignedMeetingTarget_holds

theorem actual_whitney_endpoint_signed_meeting_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR),
    ContinuousAt (forwardNormalDeterminant E) 0 ∧
    ContinuousAt (forwardNormalDeterminant E) 1 ∧
    forwardNormalDeterminant E 0 ≠ 0 ∧
    forwardNormalDeterminant E 1 ≠ 0 ∧
    ∀ _W : OpenWholeCollar O T Q S a b E,
      EndpointCompatibility E ↔
        forwardNormalDeterminant E 0 * forwardNormalDeterminant E 1 < 0 := actual_whitney_endpoint_signed_meeting

end Poincare4D.ActualWhitneyEndpointSignedMeeting
#print axioms Poincare4D.ActualWhitneyEndpointSignedMeeting.actual_whitney_endpoint_signed_meeting
