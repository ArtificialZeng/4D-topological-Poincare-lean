import TriangularIsotopyTarget

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.ActualTriangularPlumbingIsotopy
open ActualGlobalPlumbingCompatibility

theorem normal_det_ne_zero (C : TriangularChange) : normalDet C ≠ 0 :=
  C.B.toLinearEquiv.isUnit_det'.ne_zero

/-- The actual real determinant in the ordered basis (1,I), with all four
Fin 2 entries retained. This is not an unrelated sign label. -/
theorem complex_det_formula (B : ℂ ≃L[ℝ] ℂ) :
    LinearMap.det B.toLinearEquiv.toLinearMap =
      (B 1).re * (B Complex.I).im - (B Complex.I).re * (B 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr]

theorem reflection_symm (C : TriangularChange) : (reflection C).symm = reflection C := by
  unfold reflection
  split_ifs <;> rfl

theorem reflection_involution (C : TriangularChange) (z : ℂ) :
    reflection C (reflection C z) = z := by
  simpa only [reflection_symm] using (reflection C).symm_apply_apply z

theorem reflection_positive (C : TriangularChange) (h : 0 < normalDet C) :
    reflection C = ContinuousLinearEquiv.refl ℝ ℂ := if_pos h

theorem reflection_negative (C : TriangularChange) (h : normalDet C < 0) :
    reflection C = Complex.conjCLE := if_neg (not_lt.mpr h.le)

end Poincare4D.ActualTriangularPlumbingIsotopy
