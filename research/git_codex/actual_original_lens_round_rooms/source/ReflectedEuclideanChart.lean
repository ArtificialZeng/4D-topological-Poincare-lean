import LensEuclideanOrientation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms

/-- The actual reflected affine diffeomorphism, with a genuine inverse. -/
def reflectedDiff (q : ℂ) : ℂ ≃ₘ[ℝ] ℂ :=
  Complex.conjCLE.toDiffeomorph.trans (affineDiff q 1 one_ne_zero)

theorem reflectedDiff_apply (q u : ℂ) : reflectedDiff q u = q + star u := by
  change q + (1 : ℝ) • star u = _
  simp

theorem reflectedDiff_inv (q z : ℂ) : (reflectedDiff q).symm z = star (z - q) := by
  change star ((1 : ℝ)⁻¹ • (z - q)) = _
  simp

theorem conjCLM_det : Complex.conjCLE.toContinuousLinearMap.det = -1 := by
  change LinearMap.det (Complex.conjCLE : ℂ →ₗ[ℝ] ℂ) = -1
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

def euclideanReflectedChart (q : ℂ) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ :=
  ((euclideanCoordinates.symm.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph).trans
    (reflectedDiff q).toPartialDiffeomorph).trans
      euclideanCoordinates.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph

theorem euclideanReflectedChart_apply (q : ℂ) (u : EuclideanSpace ℝ (Fin 2)) :
    euclideanReflectedChart q u = euclideanCoordinates (q + star (euclideanCoordinates.symm u)) := by
  change euclideanCoordinates (reflectedDiff q (euclideanCoordinates.symm u)) = _
  rw [reflectedDiff_apply]

theorem euclideanReflectedChart_source (q : ℂ) : (euclideanReflectedChart q).source = univ := by
  ext x
  change ((True ∧ True) ∧ True) ↔ True
  tauto

theorem euclideanReflectedChart_derivative (q : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (euclideanReflectedChart q)
      (euclideanCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (Complex.conjCLE.toContinuousLinearMap.comp
          euclideanCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap)) x := by
  have hf := (Complex.conjCLE.hasFDerivAt (x := euclideanCoordinates.symm x)).const_add q
  have hc := euclideanCoordinates.toContinuousLinearEquiv.hasFDerivAt.comp x
    (hf.comp x euclideanCoordinates.symm.toContinuousLinearEquiv.hasFDerivAt)
  convert hc using 1
  funext u
  exact euclideanReflectedChart_apply q u

theorem euclideanReflectedChart_det (q : ℂ) :
    (fderiv ℝ (euclideanReflectedChart q) 0).det = -1 := by
  rw [(euclideanReflectedChart_derivative q 0).fderiv, euclidean_conjugate_det, conjCLM_det]

theorem actual_chart_orientation_product (p : ℂ) (R : ℝ) (hR : 0 < R)
    (hp : p ∈ sourceStrip) :
    0 < (fderiv ℝ (euclideanStripChart p R (ne_of_gt hR)) 0).det *
      (fderiv ℝ (euclideanReflectedChart (R • stripF p)) 0).det := by
  rw [euclideanReflectedChart_det]
  exact mul_pos_of_neg_of_neg (euclidean_chart_det_negative p R hR hp) (by norm_num)

theorem actual_chart_centers (p : ℂ) (R : ℝ) (hR : R ≠ 0) :
    euclideanStripChart p R hR 0 = euclideanCoordinates (R • stripF p) ∧
    euclideanReflectedChart (R • stripF p) 0 = euclideanCoordinates (R • stripF p) := by
  constructor
  · rw [euclideanStripChart_apply]; simp
  · rw [euclideanReflectedChart_apply]; simp
end Poincare4D.ActualOriginalLensRoundRooms
