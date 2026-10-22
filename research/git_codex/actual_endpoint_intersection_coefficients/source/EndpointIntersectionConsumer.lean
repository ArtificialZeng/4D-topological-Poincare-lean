import EndpointOrientationFactors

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


/-- Expanded exact generic raw contract. -/
theorem expanded_normal_intersection_factorization :
  ∀ (L R : E2 →L[ℝ] E4) (NT NS : E4 →L[ℝ] E2),
    Injective L → Injective R → Injective (NT.prod NS) →
    (∀ v, NT (L v)=0) → (∀ v, NS (R v)=0) →
    (ActualIntersectionSign.derivativeMatrix ((pairedCoordinates NT NS).comp (jointCoordinates L R))).det =
      (readingMatrix NT R).det * (readingMatrix NS L).det ∧
    (ActualIntersectionSign.derivativeMatrix (pairedCoordinates NT NS)).det * (ActualIntersectionSign.jointMatrix (sheetMatrix L) (sheetMatrix R)).det =
      (readingMatrix NT R).det * (readingMatrix NS L).det ∧
    (ActualIntersectionSign.derivativeMatrix (pairedCoordinates NT NS)).det ≠ 0 ∧
    (readingMatrix NT R).det ≠ 0 ∧ (readingMatrix NS L).det ≠ 0 ∧
    (ActualIntersectionSign.jointMatrix (sheetMatrix L) (sheetMatrix R)).det ≠ 0 ∧
    ActualIntersectionSign.localSign (sheetMatrix L) (sheetMatrix R) *
      integerSign (ActualIntersectionSign.derivativeMatrix (pairedCoordinates NT NS)).det =
      integerSign (readingMatrix NT R).det * integerSign (readingMatrix NS L).det :=
  normalIntersectionFactorizationTarget_holds

attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}


/-- Expanded exact original endpoint raw contract. -/
theorem expanded_original_endpoint_intersection :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ), t=0 ∨ t=1 →
    normalSlice O T a (γL t) = normalSlice Q S b (γR t) ∧
    originalPairOrientation E t ≠ 0 ∧ originalRightNormalDet E t ≠ 0 ∧ originalJointDet E t ≠ 0 ∧
    (readingMatrix (originalSecondNormal E t) (originalLeftDerivative E t)).det = endpointDelta E t ∧
    originalPairOrientation E t * originalJointDet E t = originalRightNormalDet E t * endpointDelta E t ∧
    originalLocalCoefficient E t * integerSign (originalPairOrientation E t) =
      integerSign (originalRightNormalDet E t) * integerSign (endpointDelta E t) ∧
    (originalLocalCoefficient E t = 1 ∨ originalLocalCoefficient E t = -1)
 :=
  originalEndpointIntersectionTarget_holds

/-- Original A-only producer retains the actual same selected curves and W.
No orientation conversion factor or intersection sign is supplied as input. -/
theorem original_endpoint_intersection_coefficients (A : TubeArcData O T Q S a b) :
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      (∀ t,normalSlice O T a (γL t)=A.arcs.leftExtension t) ∧
      (∀ t,normalSlice Q S b (γR t)=A.arcs.rightExtension t) ∧
      (∀ t : ℝ, t=0 ∨ t=1 →
        normalSlice O T a (γL t)=normalSlice Q S b (γR t) ∧
        originalPairOrientation E t ≠ 0 ∧ originalRightNormalDet E t ≠ 0 ∧
        originalJointDet E t ≠ 0 ∧
        originalPairOrientation E t * originalJointDet E t = originalRightNormalDet E t * endpointDelta E t ∧
        (originalLocalCoefficient E t=1 ∨ originalLocalCoefficient E t= -1) ∧
        originalLocalCoefficient E t * endpointOrientationFactor E t = integerSign (endpointDelta E t)) ∧
      (SingleSignPositiveCorners W ↔
        (originalLocalCoefficient E 0 * endpointOrientationFactor E 0) *
        (originalLocalCoefficient E 1 * endpointOrientationFactor E 1) = -1) := by
  obtain ⟨γL,γR,E,W,hleft,hright,_hupper,_hgeometry⟩ :=
    originalOpenEdgeGeometryTarget_holds O T Q S a b A
  refine ⟨γL,γR,E,W,hleft,hright,?_,?_⟩
  · intro t ht
    have h := originalEndpointIntersectionTarget_holds A γL γR E t ht
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2,
      actual_endpoint_coefficient_conversion E t ht⟩
  · exact (actual_single_sign_iff_opposite_endpoint_determinants W).trans
      (endpoint_opposite_iff_corrected_coefficients E)

/-- Direct SAME-W compatibility criterion in computed real intersection
coefficients. It exposes the exact two-endpoint conversion factors. -/
theorem same_whitney_corners_iff_corrected_intersection_coefficients
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) :
    SingleSignPositiveCorners W ↔
      (originalLocalCoefficient E 0 * endpointOrientationFactor E 0) *
      (originalLocalCoefficient E 1 * endpointOrientationFactor E 1) = -1 :=
  (actual_single_sign_iff_opposite_endpoint_determinants W).trans
    (endpoint_opposite_iff_corrected_coefficients E)

/-- When the actual computed real coefficients are already an opposite pair,
the exact remaining local condition is equality of the computed conversion
factors at the two endpoints. This equality is exposed, not assumed proved. -/
theorem opposite_coefficients_endpoint_criterion
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (hpair : originalLocalCoefficient E 0 * originalLocalCoefficient E 1 = -1) :
    (endpointDelta E 0 * endpointDelta E 1 < 0 ↔
      endpointOrientationFactor E 0 = endpointOrientationFactor E 1) := by
  rw [endpoint_opposite_iff_corrected_coefficients E]
  have hh : (originalLocalCoefficient E 0 * endpointOrientationFactor E 0) *
      (originalLocalCoefficient E 1 * endpointOrientationFactor E 1) =
      -(endpointOrientationFactor E 0 * endpointOrientationFactor E 1) := by
    calc
      _ = (originalLocalCoefficient E 0 * originalLocalCoefficient E 1) *
          (endpointOrientationFactor E 0 * endpointOrientationFactor E 1) := by ring
      _ = _ := by rw [hpair,neg_one_mul]
  rw [hh]
  have hsq := endpointOrientationFactor_sq E 1 (Or.inr rfl)
  constructor
  · intro hn
    have hp : endpointOrientationFactor E 0 * endpointOrientationFactor E 1 = 1 := by linarith
    calc
      endpointOrientationFactor E 0 = endpointOrientationFactor E 0 *
          (endpointOrientationFactor E 1 * endpointOrientationFactor E 1) := by rw [hsq,mul_one]
      _ = (endpointOrientationFactor E 0 * endpointOrientationFactor E 1) * endpointOrientationFactor E 1 := by ring
      _ = endpointOrientationFactor E 1 := by rw [hp,one_mul]
  · intro he
    rw [he,hsq]


end Poincare4D.ActualEndpointIntersectionCoefficients
#print axioms Poincare4D.ActualEndpointIntersectionCoefficients.original_endpoint_intersection_coefficients
#print axioms Poincare4D.ActualEndpointIntersectionCoefficients.same_whitney_corners_iff_corrected_intersection_coefficients
