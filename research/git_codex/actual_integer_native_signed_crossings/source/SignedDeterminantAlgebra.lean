import IntegerSignedCrossingTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerSignedCrossing
open WholeWhitneyCollar ActualMatchedWhitneyCollar ActualCollarImmersionBridge
open ActualBoundaryTwistStrip ActualGlobalBoundaryTwistInsertion ActualNativeTwistFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

theorem normalDet_linear_complex (L : ℂ →L[ℝ] E2) (z w : ℂ) :
    normalDet (L z) (L w)=(z.re*w.im-z.im*w.re)*normalDet (L 1) (L Complex.I) := by
  have h (a : ℂ) : L a=a.re • L 1+a.im • L Complex.I := by
    have ha : a=a.re • (1 : ℂ)+a.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [ha]
    rw [map_add,map_smul,map_smul]
  rw [h z,h w]
  simp [normalDet]
  ring

/-- DS-212's true source derivative in the original complex orientation. -/
theorem source_derivative_coordinates (τ ε : ℝ) (q w : ActualBoundaryTwistStrip.Plane) :
    planeCoordinates (fderiv ℝ (sourceMap τ ε) q w)=
      (ε*w.1,ε^2*q.2*deriv edgeScale (time τ ε q)*w.1+
        ε*edgeScale (time τ ε q)*w.2) := by
  have hc := planeCoordinates.hasFDerivAt.comp q
    ((sourceMap_smooth τ ε).differentiable (by simp) q).hasFDerivAt
  have he : planeCoordinates ∘ sourceMap τ ε=oldSource τ ε := by
    funext v
    simp [sourceMap]
  rw [he] at hc
  exact (DFunLike.congr_fun hc.fderiv w).symm.trans
    ((ActualSourceOrientation.actualSourceOrientationTarget_holds τ ε q).1 w)

theorem source_normal_det (L : ℂ →L[ℝ] E2) (τ ε : ℝ) (q : ActualBoundaryTwistStrip.Plane) :
    normalDet (L (fderiv ℝ (sourceMap τ ε) q (1,0)))
      (L (fderiv ℝ (sourceMap τ ε) q (0,1)))=
      (ε^2*edgeScale (time τ ε q))*normalDet (L 1) (L Complex.I) := by
  rw [normalDet_linear_complex]
  have h1 := source_derivative_coordinates τ ε q (1,0)
  have h2 := source_derivative_coordinates τ ε q (0,1)
  change ((fderiv ℝ (sourceMap τ ε) q (1,0)).re,
    (fderiv ℝ (sourceMap τ ε) q (1,0)).im)=_ at h1
  change ((fderiv ℝ (sourceMap τ ε) q (0,1)).re,
    (fderiv ℝ (sourceMap τ ε) q (0,1)).im)=_ at h2
  have h1r := congrArg Prod.fst h1
  have h1i := congrArg Prod.snd h1
  have h2r := congrArg Prod.fst h2
  have h2i := congrArg Prod.snd h2
  simp only [mul_one,mul_zero,add_zero,zero_add] at h1r h1i h2r h2i
  rw [h1r,h1i,h2r,h2i]
  ring
end Poincare4D.ActualIntegerSignedCrossing
