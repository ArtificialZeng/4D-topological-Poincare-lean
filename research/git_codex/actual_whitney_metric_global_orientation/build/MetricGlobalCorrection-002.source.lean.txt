import MetricGlobalCoefficients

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
open ActualWholeWhitneyBoundarySection (forwardNormalDeterminant)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Actual K/C/right-source metric correction converts the genuine global index to the forward sign. -/
theorem metric_correction_conversion (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    globalMetricCorrection oX E t*globalMetricCoefficient oX E t ht=
      integerSign (forwardNormalDeterminant E t) := by
  have htime : t∈Icc (0:ℝ) 1 := by rcases ht with rfl|rfl <;> constructor <;> norm_num
  have hk : (normalBallMatrix b).det≠0 := source_equiv_matrix_det_ne_zero (normalBallValueDerivative b)
  have hc : (tubeAmbientMatrix Q S b (γR t)).det≠0 := ambient_equiv_matrix_det_ne_zero (tubeAmbientEquiv Q S b (γR t))
  have hp := sourceArcMatrix_det_ne_zero E t htime
  have hr := right_source_matrix_det_ne_zero E t ht
  have ha := nativeOrientationCorrection_sq oX (A.arcs.leftExtension t)
  have hs := integerSign_solve_corrections _ _ _ _ _ hk hc hp
    (actual_meeting_determinant_identity E t (γR t) (endpointMeeting E t ht))
  unfold globalMetricCorrection globalMetricCoefficient
  change (nativeOrientationCorrection oX (A.arcs.leftExtension t)*integerSign (normalBallMatrix b).det*
      integerSign (tubeAmbientMatrix Q S b (γR t)).det*integerSign (rightSourceMatrix E t).det)*
    (nativeOrientationCorrection oX (A.arcs.leftExtension t)*integerSign (actualJointMatrix E t (γR t) (endpointMeeting E t ht)).det*
      integerSign (sourceArcMatrix E t).det*integerSign (rightSourceMatrix E t).det)=_
  rw [hs]
  calc
    _=integerSign (forwardNormalDeterminant E t)*
      (nativeOrientationCorrection oX (A.arcs.leftExtension t)*nativeOrientationCorrection oX (A.arcs.leftExtension t))*
      (integerSign (normalBallMatrix b).det*integerSign (normalBallMatrix b).det)*
      (integerSign (tubeAmbientMatrix Q S b (γR t)).det*integerSign (tubeAmbientMatrix Q S b (γR t)).det)*
      (integerSign (sourceArcMatrix E t).det*integerSign (sourceArcMatrix E t).det)*
      (integerSign (rightSourceMatrix E t).det*integerSign (rightSourceMatrix E t).det) := by ring
    _= _ := by rw [ha,integerSign_self_mul hk,integerSign_self_mul hc,integerSign_self_mul hp,integerSign_self_mul hr]; ring

/-- The explicit NEW correction is exactly the existing genuine old correction at actual endpoints. -/
theorem metric_correction_eq_native (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    globalMetricCorrection oX E t=correctedEndpointFactor oX E t := by
  have hn : correctedEndpointFactor oX E t*globalMetricCoefficient oX E t ht=
      integerSign (forwardNormalDeterminant E t) := by
    rw [global_metric_coefficient_eq_native]
    exact corrected_endpoint_coefficient_conversion oX E t ht
  have he : globalMetricCorrection oX E t*globalMetricCoefficient oX E t ht=
      correctedEndpointFactor oX E t*globalMetricCoefficient oX E t ht :=
    (metric_correction_conversion oX E t ht).trans hn.symm
  have hu := global_metric_coefficient_sq oX E t ht
  calc
    globalMetricCorrection oX E t=globalMetricCorrection oX E t*
        (globalMetricCoefficient oX E t ht*globalMetricCoefficient oX E t ht) := by rw [hu,mul_one]
    _=(globalMetricCorrection oX E t*globalMetricCoefficient oX E t ht)*globalMetricCoefficient oX E t ht := by ring
    _=(correctedEndpointFactor oX E t*globalMetricCoefficient oX E t ht)*globalMetricCoefficient oX E t ht := by rw [he]
    _=correctedEndpointFactor oX E t*(globalMetricCoefficient oX E t ht*globalMetricCoefficient oX E t ht) := by ring
    _=correctedEndpointFactor oX E t := by rw [hu,mul_one]

end Poincare4D.ActualWhitneyMetricGlobalOrientation
#print axioms Poincare4D.ActualWhitneyMetricGlobalOrientation.metric_correction_eq_native
