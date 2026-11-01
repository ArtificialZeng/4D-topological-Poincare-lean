import MetricGlobalCorrection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMetricGlobalOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ManifoldRelativeImmersion TransverseSphereIntersections ActualIntersectionSign ActualSheetCoefficients
open ActualWhitneyMeetingEndpointSignComparison
open ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
open ActualWholeWhitneyBoundarySection (forwardNormalDeterminant EndpointCompatibility)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Genuine old second-tube orientation constancy supplies the actual NEW endpoint correction equality. -/
theorem global_metric_correction_endpoints (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    globalMetricCorrection oX E 0=globalMetricCorrection oX E 1 ∧
    (globalMetricCorrection oX E 0=1 ∨ globalMetricCorrection oX E 0= -1) := by
  have h := nativeEndpointOrientationConstancyTarget_holds X oX r s O T Q S a b A γL γR E
  rw [metric_correction_eq_native oX E 0 (Or.inl rfl),metric_correction_eq_native oX E 1 (Or.inr rfl)]
  exact ⟨h.1,h.2.1⟩

/-- One common ACTUAL correction applies at the two physical endpoint meetings. -/
theorem common_metric_correction_conversion (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    globalMetricCorrection oX E 0*globalMetricCoefficient oX E t ht=
      integerSign (forwardNormalDeterminant E t) := by
  rcases ht with rfl|rfl
  · exact metric_correction_conversion oX E 0 (Or.inl rfl)
  · rw [(global_metric_correction_endpoints oX E).1]
    exact metric_correction_conversion oX E 1 (Or.inr rfl)

/-- Exact geometric cancellation criterion for the SAME actual collar. This is
an iff with a visible sum, and does not prove that the original incidence sum vanishes. -/
theorem compatibility_iff_global_metric_sum_zero
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (W : OpenWholeCollar O T Q S a b E) :
    EndpointCompatibility E ↔ globalMetricCoefficient oX E 0 (Or.inl rfl)+
      globalMetricCoefficient oX E 1 (Or.inr rfl)=0 := by
  have hu := (global_metric_correction_endpoints oX E).2
  have h0 := common_metric_correction_conversion oX E 0 (Or.inl rfl)
  have h1 := common_metric_correction_conversion oX E 1 (Or.inr rfl)
  have hs : integerSign (forwardNormalDeterminant E 0)*integerSign (forwardNormalDeterminant E 1)=
      globalMetricCoefficient oX E 0 (Or.inl rfl)*globalMetricCoefficient oX E 1 (Or.inr rfl) := by
    rw [←h0,←h1]
    rcases hu with h|h <;> rw [h] <;> ring
  rw [ActualWhitneyEndpointSignedMeeting.endpoint_compatibility_iff_actual_endpoint_product E W,
    ←integerSign_eq_neg_one_iff,integerSign_mul,hs]
  rcases global_metric_coefficient_unit oX E 0 (Or.inl rfl) with h0|h0 <;>
    rcases global_metric_coefficient_unit oX E 1 (Or.inr rfl) with h1|h1 <;> rw [h0,h1] <;> norm_num

end Poincare4D.ActualWhitneyMetricGlobalOrientation
#print axioms Poincare4D.ActualWhitneyMetricGlobalOrientation.compatibility_iff_global_metric_sum_zero
