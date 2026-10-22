import FramingNaturalityTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualFramingCoordinateNaturality

/-- Actual determinant in the oriented real basis (1,I). -/
theorem real_det_formula (A : ℂ ≃L[ℝ] ℂ) :
    LinearMap.det (A : ℂ→ₗ[ℝ]ℂ)=
      (A 1).re*(A Complex.I).im-(A Complex.I).re*(A 1).im := by
  rw [←LinearMap.det_toMatrix Complex.basisOneI (A : ℂ→ₗ[ℝ]ℂ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr]

theorem real_det_ne_zero (A : ℂ ≃L[ℝ] ℂ) :
    LinearMap.det (A : ℂ→ₗ[ℝ]ℂ)≠0 := by
  rw [←LinearEquiv.coe_det A.toLinearEquiv]
  exact Units.ne_zero _

theorem first_column_ne_zero (A : ℂ ≃L[ℝ] ℂ) : A 1≠0 :=
  fun h=>one_ne_zero (A.injective (h.trans (map_zero A).symm))

theorem real_linear_expansion (A : ℂ ≃L[ℝ] ℂ) (z : ℂ) :
    A z=z.re • A 1+z.im • A Complex.I := by
  have hz : z=z.re • (1 : ℂ)+z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    A z=A (z.re • (1 : ℂ)+z.im • Complex.I) := congrArg A hz
    _=z.re • A 1+z.im • A Complex.I := by rw [map_add,map_smul,map_smul]

theorem real_linear_normal_form (A : ℂ ≃L[ℝ] ℂ) (z : ℂ) :
    A z=A 1*((z.re : ℂ)+(A Complex.I/A 1)*(z.im : ℂ)) := by
  rw [real_linear_expansion]
  simp only [Complex.real_smul]
  field_simp [first_column_ne_zero A]

theorem normalized_imag_eq_det_div (A : ℂ ≃L[ℝ] ℂ) :
    (A Complex.I/A 1).im=LinearMap.det (A : ℂ→ₗ[ℝ]ℂ)/Complex.normSq (A 1) := by
  rw [Complex.div_im,real_det_formula]
  ring

theorem normalized_imag_ne_zero (A : ℂ ≃L[ℝ] ℂ) : (A Complex.I/A 1).im≠0 := by
  rw [normalized_imag_eq_det_div]
  exact div_ne_zero (real_det_ne_zero A) (Complex.normSq_pos.mpr (first_column_ne_zero A)).ne'

theorem determinant_positive_iff_imag_positive (A : ℂ ≃L[ℝ] ℂ) :
    0<LinearMap.det (A : ℂ→ₗ[ℝ]ℂ) ↔ 0<(A Complex.I/A 1).im := by
  rw [normalized_imag_eq_det_div]
  exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr (first_column_ne_zero A))).symm

end Poincare4D.ActualFramingCoordinateNaturality
#print axioms Poincare4D.ActualFramingCoordinateNaturality.real_linear_normal_form
#print axioms Poincare4D.ActualFramingCoordinateNaturality.normalized_imag_ne_zero
