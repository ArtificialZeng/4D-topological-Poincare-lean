import NativeMeetingSignCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient ActualWholeWhitneyBoundarySection
open ActualWhitneyEndpointSignedMeeting ActualSheetCoefficients ActualIntersectionSign
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualMorseSphereNormalFraming TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Exact frozen original target, supplied without positive-chart or successful-framing inputs. -/
theorem actual_native_meeting_endpoint_sign_comparison : nativeMeetingEndpointSignTarget :=
  nativeMeetingEndpointSignTarget_holds

/-- Expanded original consumer, checked against the frozen target by the final gate. -/
theorem actual_native_meeting_endpoint_sign_comparison_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ),t∈Icc (0:ℝ) 1 →
    ∀ (v : CellBoundary 3)
      (h : normalSlice O T a (γL t)=normalSlice Q S b v),
      TransverseSphereIntersections.MeetTransverseAt
        (normalSlice O T a) (normalSlice Q S b) (γL t) v h →
      (normalBallMatrix b).det≠0 ∧
      (tubeAmbientMatrix Q S b v).det≠0 ∧
      (sourceArcMatrix E t).det≠0 ∧
      forwardNormalDeterminant E t=
        (normalBallMatrix b).det * (tubeAmbientMatrix Q S b v).det *
          (actualJointMatrix E t v h).det * (sourceArcMatrix E t).det ∧
      actualMeetingCoefficient E t v h=
        integerSign (forwardNormalDeterminant E t) * integerSign (normalBallMatrix b).det *
          integerSign (tubeAmbientMatrix Q S b v).det * integerSign (sourceArcMatrix E t).det := actual_native_meeting_endpoint_sign_comparison

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actual_native_meeting_endpoint_sign_comparison
