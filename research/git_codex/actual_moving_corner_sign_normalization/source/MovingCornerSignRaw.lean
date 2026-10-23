import MovingCornerSignMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualMovingCornerSignNormalization
open CleanArcRealization WhitneyBoundaryRealization

/-- A single identity or normal reflection, fixing every real source parameter,
normalizes both actual corner volumes. Only the moving source changes, on its
actual transported open smooth domain. The disk and stationary source do not. -/
theorem moving_corner_sign_normalization :
  ∀ (δ χ σ : Plane → FourSpace) (Uχ : Set Plane),
    IsOpen Uχ →
    (∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Uχ) →
    ContDiffOn ℝ ∞ χ Uχ →
    0 < volumeCovector (boundaryColumns δ χ (-1))
        (fderiv ℝ σ (-1 : Plane) Complex.I) *
      volumeCovector (boundaryColumns δ χ 1)
        (fderiv ℝ σ (1 : Plane) Complex.I) →
    ∃ R : Plane ≃L[ℝ] Plane,
      (R = ContinuousLinearEquiv.refl ℝ Plane ∨ R = Complex.conjCLE) ∧
      (∀ t : ℝ, R (t : Plane) = (t : Plane)) ∧
      IsOpen (R ⁻¹' Uχ) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ R ⁻¹' Uχ) ∧
      ContDiffOn ℝ ∞ (χ ∘ R) (R ⁻¹' Uχ) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, LinearIndependent ℝ (boundaryColumns δ χ t) →
        LinearIndependent ℝ (boundaryColumns δ (χ ∘ R) t)) ∧
      0 < volumeCovector (boundaryColumns δ (χ ∘ R) (-1))
        (fderiv ℝ σ (-1 : Plane) Complex.I) ∧
      0 < volumeCovector (boundaryColumns δ (χ ∘ R) 1)
        (fderiv ℝ σ (1 : Plane) Complex.I) :=
  movingCornerSignNormalization

end Poincare4D.ActualMovingCornerSignNormalization

#print axioms Poincare4D.ActualMovingCornerSignNormalization.movingCornerSignNormalization
#print axioms Poincare4D.ActualMovingCornerSignNormalization.moving_corner_sign_normalization
