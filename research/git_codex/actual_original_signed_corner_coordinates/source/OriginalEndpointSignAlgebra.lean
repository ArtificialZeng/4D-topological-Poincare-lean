import OriginalComplexJointAlgebra
import CoorientedBoundaryCore
import CornerNormalGauge

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open CleanArcRealization WhitneyBoundaryRealization ActualIntersectionSign

/-- Swapping two two-dimensional sheet blocks preserves their intersection
sign. This is the actual ordered determinant, not a convention on labels. -/
theorem intersectionDet_symm (L R : ℂ →L[ℝ] FourSpace) :
    intersectionDet L R = intersectionDet R L := by
  rw [intersectionDet_eq_jointMatrix,intersectionDet_eq_jointMatrix]
  exact jointMatrix_swap_det _ _

/-- Independent fixed-chart orientation factors cancel at the two endpoints. -/
theorem negative_product_of_actual_factors
    {i₀ i₁ l₀ l₁ r₀ r₁ f₀ f₁ d₀ d₁ : ℝ}
    (h₀ : i₀*(4*l₀*r₀)=f₀*d₀) (h₁ : i₁*(4*l₁*r₁)=f₁*d₁)
    (hl : 0<l₀*l₁) (hr : 0<r₀*r₁) (hf : 0<f₀*f₁)
    (hd : d₀*d₁<0) : i₀*i₁<0 := by
  have hc : 0 < (4*l₀*r₀)*(4*l₁*r₁) := by
    calc
      0 < 16*((l₀*l₁)*(r₀*r₁)) := mul_pos (by norm_num) (mul_pos hl hr)
      _ = (4*l₀*r₀)*(4*l₁*r₁) := by ring
  have he : (i₀*i₁)*((4*l₀*r₀)*(4*l₁*r₁)) = (f₀*f₁)*(d₀*d₁) := by
    calc
      _ = (i₀*(4*l₀*r₀))*(i₁*(4*l₁*r₁)) := by ring
      _ = (f₀*d₀)*(f₁*d₁) := by rw [h₀,h₁]
      _ = (f₀*f₁)*(d₀*d₁) := by ring
  have hn : (i₀*i₁)*((4*l₀*r₀)*(4*l₁*r₁)) < 0 := by
    rw [he]; exact mul_neg_of_pos_of_neg hf hd
  by_contra hbad
  have hnon := mul_nonneg (le_of_not_gt hbad) hc.le
  exact (not_lt_of_ge hnon) hn

end Poincare4D.ActualOriginalSignedCornerCoordinates
