import MetricGlobalSourceMatrices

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
open ActualEndpointIntersectionCoefficients (originalJointDet originalLocalCoefficient originalLeftDerivative originalRightDerivative sheetMatrix)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Both source determinants connect the literal old native and new actual chart matrices. -/
theorem native_joint_det_eq_actual (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) :
    originalJointDet E t=(actualJointMatrix E t (γR t) (endpointMeeting E t ht)).det *
      (sourceArcMatrix E t).det * (rightSourceMatrix E t).det := by
  unfold originalJointDet
  rw [←left_framed_matrix_eq_native E t,←right_framed_matrix_eq_native E t ht,
    framed_sheet_matrix,framed_sheet_matrix,jointMatrix_source_det]
  change (actualJointMatrix E t (γR t) (endpointMeeting E t ht)).det *
    ((sourceArcMatrix E t).det*(rightSourceMatrix E t).det)=_
  ring

/-- No new regularity/frame certificate is input: the actual original joint determinant is nonzero. -/
theorem right_source_matrix_det_ne_zero (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) : (rightSourceMatrix E t).det≠0 := by
  have hn := (ActualEndpointIntersectionCoefficients.originalEndpointIntersectionTarget_holds A γL γR E t ht).2.2.2.1
  rw [native_joint_det_eq_actual E t ht] at hn
  intro hz
  exact hn (by rw [hz,mul_zero])

/-- Actual coefficient convention comparison; neither source correction is silently dropped. -/
theorem native_coefficient_eq_actual (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) :
    originalLocalCoefficient E t=
      actualMeetingCoefficient E t (γR t) (endpointMeeting E t ht) *
        integerSign (sourceArcMatrix E t).det * integerSign (rightSourceMatrix E t).det := by
  change integerSign (originalJointDet E t)=_
  rw [native_joint_det_eq_actual E t ht,integerSign_mul,integerSign_mul]
  rfl

/-- The globally corrected actual chart coefficient is the existing genuine original oriented index. -/
theorem global_metric_coefficient_eq_native (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    globalMetricCoefficient oX E t ht=orientedEndpointCoefficient oX E t := by
  unfold globalMetricCoefficient orientedEndpointCoefficient
  rw [native_coefficient_eq_actual E t ht]
  ring

/-- True ±1 comes from actual endpoint transversality and genuine orientation, not assigned labels. -/
theorem global_metric_coefficient_unit (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    globalMetricCoefficient oX E t ht=1 ∨ globalMetricCoefficient oX E t ht= -1 := by
  rw [global_metric_coefficient_eq_native]
  have hu := (ActualEndpointIntersectionCoefficients.originalEndpointIntersectionTarget_holds A γL γR E t ht).2.2.2.2.2.2.2
  unfold orientedEndpointCoefficient nativeOrientationCorrection
  split_ifs <;> rcases hu with h|h <;> simp [h]

theorem global_metric_coefficient_sq (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    globalMetricCoefficient oX E t ht*globalMetricCoefficient oX E t ht=1 := by
  rcases global_metric_coefficient_unit oX E t ht with h|h <;> rw [h] <;> norm_num

end Poincare4D.ActualWhitneyMetricGlobalOrientation
#print axioms Poincare4D.ActualWhitneyMetricGlobalOrientation.global_metric_coefficient_eq_native
