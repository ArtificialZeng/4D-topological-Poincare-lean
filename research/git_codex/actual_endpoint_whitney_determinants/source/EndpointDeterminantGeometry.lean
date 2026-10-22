import EndpointNormalAlgebra

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointWhitneyDeterminants
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualZeroCornerLowerDeterminant ActualZeroCornerSignConstancy
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- An internal linear consequence of the actual paired normal injectivity.
The raw endpoint theorem below supplies that injectivity from original
transversality, not from a desired determinant/sign assumption. -/
theorem endpointDelta_ne_zero_of_actual_pair
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1)
    (hp : Injective
      ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a (γL t))).prod
        (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL t))))) :
    endpointDelta E t ≠ 0 := by
  let L : E2 →L[ℝ] (EuclideanSpace ℝ (Fin 4)) := mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)
  let NT : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] E2 := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a (γL t))
  let NS : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] E2 := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL t))
  have hzero : ∀ v, NT (L v)=0 := by
    intro v
    change L v ∈ (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T)
      (normalSlice O T a (γL t))).ker
    rw [ambientNormal_ker_eq_slice_range]
    exact ⟨v,rfl⟩
  have hNS : Injective (NS.comp L) := second_reading_injective_of_pair L NT NS
    (normalSlice_derivative_injective O T a (γL t)) hp hzero
  have hγ := actual_ribbon_curve_smooth E.edges.F.P
  have hi := CanonicalSphereArcNormal.canonicalNativeNormal_independent γL hγ
    (same_original_left_gamma_regular A E t ht)
  have hmap := hi.map' (NS.comp L).toLinearMap
    (LinearMap.ker_eq_bot.mpr hNS)
  have hfirst : NS (L (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)) = forwardNormalReading E t := by
    change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL t))
      ((mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t))
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)) = _
    rw [same_original_left_arc_velocity A E t,E.edges.F.left_arc t]
    rfl
  have hsecond : NS (L (CanonicalSphereArcNormal.canonicalNativeNormal γL t)) =
      canonicalSecondNormalReading E t := by
    change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL t))
      (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t) = _
    rw [E.edges.F.left_arc t]
    rfl
  have he : (NS.comp L).toLinearMap ∘
      ![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1,CanonicalSphereArcNormal.canonicalNativeNormal γL t] =
      ![forwardNormalReading E t,canonicalSecondNormalReading E t] := by
    funext i
    fin_cases i
    · exact hfirst
    · exact hsecond
  apply normalDet_ne_zero_of_independent
  convert hmap using 1
  exact he.symm

/-- TRUE original endpoint determinants are nonzero from the existing
transverse meetings and original closed-interval rank only. -/
theorem actual_endpoint_determinants_ne_zero
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    endpointDelta E 0 ≠ 0 ∧ endpointDelta E 1 ≠ 0 := by
  constructor
  · apply endpointDelta_ne_zero_of_actual_pair E 0 (by constructor <;> norm_num)
    have hb : normalSlice O T a (γL 0) = normalSlice O T a A.u₀ :=
      (E.edges.F.left_arc 0).trans A.left_zero
    rw [hb]
    exact paired_normal_linear_injective O T Q S a b A.u₀ A.v₀ A.meet₀ A.transverse₀
  · apply endpointDelta_ne_zero_of_actual_pair E 1 (by constructor <;> norm_num)
    have hb : normalSlice O T a (γL 1) = normalSlice O T a A.u₁ :=
      (E.edges.F.left_arc 1).trans A.left_one
    rw [hb]
    exact paired_normal_linear_injective O T Q S a b A.u₁ A.v₁ A.meet₁ A.transverse₁

end Poincare4D.ActualEndpointWhitneyDeterminants
#print axioms Poincare4D.ActualEndpointWhitneyDeterminants.actual_endpoint_determinants_ne_zero
