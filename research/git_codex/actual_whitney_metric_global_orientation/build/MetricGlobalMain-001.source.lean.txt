import MetricGlobalConstancy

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
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

theorem metricGlobalOrientationTarget_holds : metricGlobalOrientationTarget := by
  intro X _ _ _ _ oX r s O T Q S a b A γL γR E W
  have hc := global_metric_correction_endpoints oX E
  refine ⟨hc.1,hc.2,?_,compatibility_iff_global_metric_sum_zero oX E W⟩
  intro t ht
  exact ⟨right_source_matrix_det_ne_zero E t ht,global_metric_coefficient_eq_native oX E t ht,
    metric_correction_eq_native oX E t ht,common_metric_correction_conversion oX E t ht⟩

/-- The exact frozen original target, with all real correction/vanishing boundaries retained. -/
theorem actual_whitney_metric_global_orientation : metricGlobalOrientationTarget :=
  metricGlobalOrientationTarget_holds

/-- Entire expanded frozen raw consumer, checked against the target by the final gate. -/
theorem actual_whitney_metric_global_orientation_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (_W : OpenWholeCollar O T Q S a b E),
    globalMetricCorrection oX E 0=globalMetricCorrection oX E 1 ∧
    (globalMetricCorrection oX E 0=1 ∨ globalMetricCorrection oX E 0= -1) ∧
    (∀ (t : ℝ) (ht : t=0 ∨ t=1),
      (rightSourceMatrix E t).det≠0 ∧
      globalMetricCoefficient oX E t ht=orientedEndpointCoefficient oX E t ∧
      globalMetricCorrection oX E t=correctedEndpointFactor oX E t ∧
      globalMetricCorrection oX E 0 * globalMetricCoefficient oX E t ht=
        integerSign (ActualWholeWhitneyBoundarySection.forwardNormalDeterminant E t)) ∧
    (ActualWholeWhitneyBoundarySection.EndpointCompatibility E ↔
      globalMetricCoefficient oX E 0 (Or.inl rfl)+globalMetricCoefficient oX E 1 (Or.inr rfl)=0) := actual_whitney_metric_global_orientation

end Poincare4D.ActualWhitneyMetricGlobalOrientation
#print axioms Poincare4D.ActualWhitneyMetricGlobalOrientation.actual_whitney_metric_global_orientation
