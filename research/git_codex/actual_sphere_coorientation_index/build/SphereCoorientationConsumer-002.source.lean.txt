import ActualSphereCoorientation
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereCoorientationIndex
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal
open WholeWhitneyCollar ActualEndpointWhitneyDeterminants ActualEndpointIntersectionCoefficients
open ActualTransverseSphereCornerChart NormalTubeParallelTransversality TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
variable {r q : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct q ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall q)

/-- Expanded raw consumer with the computed factor and actual native derivative
readings visible in its type. Regularity is required only at s and t. -/
theorem expanded_actual_coorientation_consumer
    (γ η : ℝ → CellBoundary 3) (s t : ℝ) (v : CellBoundary 3)
    (h : normalSlice O T a (γ s) = normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) (γ s) v h)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (hη : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η)
    (hp : γ s = η t) (hrγ : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s))
    (hrη : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t)) :
    let F := (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γ s))).comp
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γ s))
    let k := changeA (ambientVelocity γ s) (ambientVelocity η t)^2 +
      changeB (γ s).val (ambientVelocity γ s) (ambientVelocity η t)^2
    0<k ∧
    normalDet (F (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1)) (F (canonicalNativeNormal γ s)) ≠ 0 ∧
    normalDet (F (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t 1)) (F (canonicalNativeNormal η t)) ≠ 0 ∧
    normalDet (F (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t 1)) (F (canonicalNativeNormal η t)) =
      k * normalDet (F (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1)) (F (canonicalNativeNormal γ s)) ∧
    integerSign (normalDet (F (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t 1)) (F (canonicalNativeNormal η t))) =
      integerSign (normalDet (F (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1)) (F (canonicalNativeNormal γ s))) := by
  exact actualSphereCoorientationTarget_holds O T Q S a b γ η s t v h ht hγ hη hp hrγ hrη

theorem actual_cooriented_index_unit
    (γ : ℝ → CellBoundary 3) (s : ℝ) (v : CellBoundary 3)
    (h : normalSlice O T a (γ s) = normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) (γ s) v h)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hrγ : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s)) :
    actualCoorientedArcIndex O T Q S a γ s = 1 ∨ actualCoorientedArcIndex O T Q S a γ s = -1 := by
  have hz := (actualSphereCoorientationTarget_holds O T Q S a b γ γ s s v h ht hγ hγ rfl hrγ hrγ).2.1
  rcases lt_or_gt_of_ne hz with hn | hp
  · right
    simp [actualCoorientedArcIndex,integerSign,sign_neg hn]
  · left
    simp [actualCoorientedArcIndex,integerSign,sign_pos hp]
end Poincare4D.ActualSphereCoorientationIndex
