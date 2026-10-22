import ActualDeterminant

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.ActualTriangularPlumbingIsotopy
open ActualGlobalPlumbingCompatibility

def qrA (C : TriangularChange) : ℝ := ‖C.B 1‖
def qrAngle (C : TriangularChange) : ℝ := Complex.arg (C.B 1)
def qrRotation (C : TriangularChange) : ℂ := Complex.exp ((qrAngle C : ℂ) * Complex.I)
def qrQ (C : TriangularChange) : ℂ := C.B Complex.I / qrRotation C
def qrS (C : TriangularChange) : ℝ := (qrQ C).re
def qrT (C : TriangularChange) : ℝ := (qrQ C).im

theorem qrA_positive (C : TriangularChange) : 0 < qrA C := by
  apply norm_pos_iff.mpr
  exact fun h => one_ne_zero (C.B.injective (h.trans C.B.map_zero.symm))

theorem qrRotation_ne_zero (C : TriangularChange) : qrRotation C ≠ 0 := Complex.exp_ne_zero _

theorem qrRotation_unit (C : TriangularChange) :
    (qrRotation C).re^2 + (qrRotation C).im^2 = 1 := by
  have hn : ‖qrRotation C‖ = 1 := by simp [qrRotation,Complex.norm_exp]
  have hs := Complex.normSq_eq_norm_sq (qrRotation C)
  rw [hn] at hs
  simpa [Complex.normSq_apply,pow_two] using hs

theorem qr_first_column (C : TriangularChange) :
    C.B 1 = qrRotation C * (qrA C : ℂ) := by
  simpa only [qrRotation,qrAngle,qrA,mul_comm] using (Complex.norm_mul_exp_arg_mul_I (C.B 1)).symm

theorem qr_second_column (C : TriangularChange) :
    C.B Complex.I = qrRotation C * qrQ C := by
  unfold qrQ
  exact (mul_div_cancel₀ _ (qrRotation_ne_zero C)).symm

/-- Exact real Fin 2 determinant of the ORIGINAL B, in its actual QR data. -/
theorem determinant_qr (C : TriangularChange) : normalDet C = qrA C * qrT C := by
  unfold normalDet qrT
  rw [complex_det_formula,qr_first_column,qr_second_column]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  calc
    _ = qrA C * ((qrRotation C).re^2 + (qrRotation C).im^2) * (qrQ C).im := by ring
    _ = qrA C * (qrQ C).im := by rw [qrRotation_unit]; ring

theorem qrT_ne_zero (C : TriangularChange) : qrT C ≠ 0 := by
  intro h
  apply normal_det_ne_zero C
  rw [determinant_qr,h,mul_zero]

theorem qrT_positive_iff (C : TriangularChange) : 0 < qrT C ↔ 0 < normalDet C := by
  rw [determinant_qr]
  exact (mul_pos_iff_of_pos_left (qrA_positive C)).symm

theorem qrT_negative_iff (C : TriangularChange) : qrT C < 0 ↔ normalDet C < 0 := by
  rw [determinant_qr]
  constructor
  · intro h
    exact mul_neg_of_pos_of_neg (qrA_positive C) h
  · intro h
    by_contra hn
    exact (not_le_of_gt h) (mul_nonneg (qrA_positive C).le (le_of_not_gt hn))

end Poincare4D.ActualTriangularPlumbingIsotopy
