import OriginalEndpointIntersection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointIntersectionCoefficients
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualEndpointWhitneyDeterminants


open ActualIntersectionSign (localSign_eq_one_or_neg_one)


/-- A real nonzero quantity has a computed sign whose square is one. -/
theorem integerSign_sq_of_ne_zero {x : ℝ} (hx : x≠0) : integerSign x * integerSign x = 1 := by
  rcases hx.lt_or_gt with hn | hp
  · simp [integerSign,sign_neg hn]
  · simp [integerSign,sign_pos hp]

theorem integerSign_eq_neg_one_iff (x : ℝ) : integerSign x = -1 ↔ x<0 := by
  rcases lt_trichotomy x 0 with hn | hz | hp
  · simp [integerSign,sign_neg hn,hn]
  · subst x
    simp [integerSign]
  · simp [integerSign,sign_pos hp,not_lt_of_ge hp.le]

attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Computed conversion factor; neither determinant is silently assigned +1. -/
def endpointOrientationFactor (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℤ :=
  integerSign (originalPairOrientation E t) * integerSign (originalRightNormalDet E t)

theorem endpointOrientationFactor_sq (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) : endpointOrientationFactor E t * endpointOrientationFactor E t = 1 := by
  have h := originalEndpointIntersectionTarget_holds A γL γR E t ht
  have hp := integerSign_sq_of_ne_zero h.2.1
  have hr := integerSign_sq_of_ne_zero h.2.2.1
  unfold endpointOrientationFactor
  calc
    _ = (integerSign (originalPairOrientation E t) * integerSign (originalPairOrientation E t)) *
        (integerSign (originalRightNormalDet E t) * integerSign (originalRightNormalDet E t)) := by ring
    _ = 1 := by rw [hp,hr,mul_one]

/-- Exact normalized-tube/true joint coefficient conversion at the original
intersection, retaining both computed orientation factors. -/
theorem actual_endpoint_coefficient_conversion
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    originalLocalCoefficient E t * endpointOrientationFactor E t = integerSign (endpointDelta E t) := by
  have h := originalEndpointIntersectionTarget_holds A γL γR E t ht
  have hs := h.2.2.2.2.2.2.1
  have hr := integerSign_sq_of_ne_zero h.2.2.1
  unfold endpointOrientationFactor
  calc
    _ = (originalLocalCoefficient E t * integerSign (originalPairOrientation E t)) *
        integerSign (originalRightNormalDet E t) := by ring
    _ = (integerSign (originalRightNormalDet E t) * integerSign (endpointDelta E t)) *
        integerSign (originalRightNormalDet E t) := by rw [hs]
    _ = integerSign (endpointDelta E t) *
        (integerSign (originalRightNormalDet E t) * integerSign (originalRightNormalDet E t)) := by ring
    _ = integerSign (endpointDelta E t) := by rw [hr,mul_one]

/-- This is the exact remaining local conversion required when pairing
opposite real coefficients: the two computed orientation factors remain. -/
theorem endpoint_opposite_iff_corrected_coefficients
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    endpointDelta E 0 * endpointDelta E 1 < 0 ↔
      (originalLocalCoefficient E 0 * endpointOrientationFactor E 0) *
      (originalLocalCoefficient E 1 * endpointOrientationFactor E 1) = -1 := by
  rw [actual_endpoint_coefficient_conversion E 0 (Or.inl rfl),
    actual_endpoint_coefficient_conversion E 1 (Or.inr rfl),←integerSign_mul]
  exact (integerSign_eq_neg_one_iff _).symm

/-- Genuine sheet-difference derivative matrix with the even two-dimensional
minus sign, for the exact actual native derivatives used above. -/
theorem original_difference_derivative_det
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    (ActualIntersectionSign.derivativeMatrix
      (ActualIntersectionSign.differenceDerivative
        (ActualIntersectionSign.coordinateDerivative (originalLeftDerivative E t))
        (ActualIntersectionSign.coordinateDerivative (originalRightDerivative E t)))).det =
      originalJointDet E t := by
  rw [ActualIntersectionSign.differenceDerivative_matrix,ActualIntersectionSign.jointMatrix_neg_second_det]
  rfl

end Poincare4D.ActualEndpointIntersectionCoefficients
#print axioms Poincare4D.ActualEndpointIntersectionCoefficients.actual_endpoint_coefficient_conversion
#print axioms Poincare4D.ActualEndpointIntersectionCoefficients.endpoint_opposite_iff_corrected_coefficients
