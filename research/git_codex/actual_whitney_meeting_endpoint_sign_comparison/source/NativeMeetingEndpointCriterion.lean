import NativeMeetingSignMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open TransverseSphereIntersections ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualSheetCoefficients ActualIntersectionSign
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualLowerWhitneyRepresentative ActualWhitneyEndpointSignedMeeting PrescribedCornerNormalFrame
open ActualOneCornerLowerCoefficient ActualWholeWhitneyBoundarySection ActualTransverseSphereCornerChart
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Actual local coefficient, with every actual tube/normal/source orientation correction. -/
def correctedMeetingSign (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (v : CellBoundary 3)
    (h : normalSlice O T a (γL t)=normalSlice Q S b v) : ℤ :=
  actualMeetingCoefficient E t v h * integerSign (normalBallMatrix b).det *
    integerSign (tubeAmbientMatrix Q S b v).det * integerSign (sourceArcMatrix E t).det

/-- The corrected coefficient is genuinely the actual forward normal determinant sign. -/
theorem correctedMeetingSign_eq (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (htime : t∈Icc (0:ℝ) 1) (v : CellBoundary 3)
    (h : normalSlice O T a (γL t)=normalSlice Q S b v) :
    correctedMeetingSign E t v h=integerSign (forwardNormalDeterminant E t) := by
  have hk : (normalBallMatrix b).det≠0 := source_equiv_matrix_det_ne_zero (normalBallValueDerivative b)
  have hc : (tubeAmbientMatrix Q S b v).det≠0 := ambient_equiv_matrix_det_ne_zero (tubeAmbientEquiv Q S b v)
  have hp := sourceArcMatrix_det_ne_zero E t htime
  have he := integerSign_solve_corrections _ _ _ _ _ hk hc hp
    (actual_meeting_determinant_identity E t v h)
  change integerSign (actualJointMatrix E t v h).det * integerSign (normalBallMatrix b).det *
    integerSign (tubeAmbientMatrix Q S b v).det * integerSign (sourceArcMatrix E t).det = _
  rw [he]
  calc
    _=integerSign (forwardNormalDeterminant E t)*
      (integerSign (normalBallMatrix b).det*integerSign (normalBallMatrix b).det)*
      (integerSign (tubeAmbientMatrix Q S b v).det*integerSign (tubeAmbientMatrix Q S b v).det)*
      (integerSign (sourceArcMatrix E t).det*integerSign (sourceArcMatrix E t).det) := by ring
    _= _ := by rw [integerSign_self_mul hk,integerSign_self_mul hc,integerSign_self_mul hp]; ring

theorem integerSign_eq_neg_one_iff (x : ℝ) : integerSign x=(-1:ℤ) ↔ x<0 := by
  rcases lt_trichotomy x 0 with hn|hz|hp
  · simp [integerSign,sign_neg hn,hn]
  · subst x; simp [integerSign]
  · simp [integerSign,sign_pos hp,not_lt.mpr hp.le]

/-- Necessary AND sufficient exact original endpoint coefficient criterion for the
same actual corner compatibility. This does not assert the criterion is satisfied. -/
theorem endpoint_compatibility_iff_corrected_meeting_product
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (W : OpenWholeCollar O T Q S a b E)
    (v0 v1 : CellBoundary 3)
    (h0 : normalSlice O T a (γL 0)=normalSlice Q S b v0)
    (h1 : normalSlice O T a (γL 1)=normalSlice Q S b v1) :
    EndpointCompatibility E ↔
      correctedMeetingSign E 0 v0 h0 * correctedMeetingSign E 1 v1 h1=(-1:ℤ) := by
  rw [endpoint_compatibility_iff_actual_endpoint_product E W,
    correctedMeetingSign_eq E 0 (by constructor <;> norm_num),
    correctedMeetingSign_eq E 1 (by constructor <;> norm_num),←integerSign_mul,
    integerSign_eq_neg_one_iff]

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.endpoint_compatibility_iff_corrected_meeting_product
