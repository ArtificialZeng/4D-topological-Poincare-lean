import LensStripDerivative
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms

theorem stripDerivative_re (z v : ℂ) : (stripDerivative z v).re = 2 * v.re := by
  simp [stripDerivative, Complex.equivRealProdCLM_symm_apply]

theorem stripDerivative_im_I (z : ℂ) :
    (stripDerivative z Complex.I).im = -4 / Real.sqrt (lensQ z.re) := by
  simp [stripDerivative, sqrtDerivative, qDerivative, inverseSqrtDerivative,
    Complex.equivRealProdCLM_symm_apply, div_eq_mul_inv]
  by_cases hn : Real.sqrt (lensQ z.re) = 0
  · simp [hn]
  · field_simp

/-- The exact first row and lower-right entry in the real `(1,I)` basis. -/
theorem strip_derivative_matrix {z : ℂ} (hz : z ∈ sourceStrip) :
    LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((fderiv ℝ stripF z) : ℂ →ₗ[ℝ] ℂ) =
        !![2, 0; (stripDerivative z 1).im, -4 / Real.sqrt (lensQ z.re)] := by
  rw [(hasFDerivAt_stripF hz).fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
      stripDerivative_re, stripDerivative_im_I]

theorem strip_fderiv_det {z : ℂ} (hz : z ∈ sourceStrip) :
    (fderiv ℝ stripF z).det = -8 / Real.sqrt (lensQ z.re) := by
  change LinearMap.det ((fderiv ℝ stripF z) : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, strip_derivative_matrix hz,
    Matrix.det_fin_two]
  simp
  ring

theorem strip_fderiv_det_negative {z : ℂ} (hz : z ∈ sourceStrip) :
    (fderiv ℝ stripF z).det < 0 := by
  rw [strip_fderiv_det hz]
  exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (lensQ_pos hz))
end Poincare4D.ActualOriginalLensRoundRooms
