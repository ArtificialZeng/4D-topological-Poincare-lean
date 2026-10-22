import NormalPlaneEquiv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
namespace Poincare4D.ActualTriangularPlumbingIsotopy
open ActualGlobalPlumbingCompatibility

def signedUnit (C : TriangularChange) : ℝ := if 0 < normalDet C then 1 else -1
def pathA (C : TriangularChange) (t : ℝ) : ℝ := (1-Real.smoothTransition t)*qrA C+Real.smoothTransition t
def pathS (C : TriangularChange) (t : ℝ) : ℝ := (1-Real.smoothTransition t)*qrS C
def pathT (C : TriangularChange) (t : ℝ) : ℝ :=
  (1-Real.smoothTransition t)*qrT C+Real.smoothTransition t*signedUnit C
def pathRotation (C : TriangularChange) (t : ℝ) : ℂ :=
  Complex.exp (((1-Real.smoothTransition t)*qrAngle C : ℝ) * Complex.I)

theorem positive_blend (a t : ℝ) (ha : 0 < a) :
    0 < (1-Real.smoothTransition t)*a+Real.smoothTransition t := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  by_cases he : Real.smoothTransition t = 1
  · simp [he]
  · have hp : 0 < (1-Real.smoothTransition t)*a :=
      mul_pos (sub_pos.mpr (lt_of_le_of_ne h1 he)) ha
    linarith

theorem pathA_positive (C : TriangularChange) (t : ℝ) : 0 < pathA C t :=
  positive_blend _ _ (qrA_positive C)

theorem pathT_ne_zero (C : TriangularChange) (t : ℝ) : pathT C t ≠ 0 := by
  unfold pathT signedUnit
  by_cases hd : 0 < normalDet C
  · rw [ite_eq_left hd,mul_one]
    exact ne_of_gt (positive_blend _ _ ((qrT_positive_iff C).mpr hd))
  · rw [ite_eq_right hd]
    have hn : normalDet C < 0 := lt_of_le_of_ne (le_of_not_gt hd) (normal_det_ne_zero C)
    have ht := (qrT_negative_iff C).mpr hn
    have hp := positive_blend (-qrT C) t (neg_pos.mpr ht)
    nlinarith

theorem pathRotation_ne_zero (C : TriangularChange) (t : ℝ) : pathRotation C t ≠ 0 := Complex.exp_ne_zero _

def normalPath (C : TriangularChange) (t : ℝ) : ℂ ≃L[ℝ] ℂ :=
  normalEquiv (pathA C t) (pathS C t) (pathT C t) (pathRotation C t)
    (ne_of_gt (pathA_positive C t)) (pathT_ne_zero C t) (pathRotation_ne_zero C t)

theorem normalPath_joint_smooth (C : TriangularChange) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => normalPath C p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => (normalPath C p.1).symm p.2) := by
  apply normalEquiv_joint_smooth
  · unfold pathA
    exact ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      Real.smoothTransition.contDiff
  · unfold pathS
    exact (contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const
  · unfold pathT
    exact ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  · unfold pathRotation
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const)).mul contDiff_const)

theorem original_qr_formula (C : TriangularChange) (w : ℂ) :
    C.B w = qrRotation C *
      (((qrA C*w.re+qrS C*w.im : ℝ) : ℂ) + ((qrT C*w.im : ℝ) : ℂ)*Complex.I) := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simpa [Complex.real_smul] using (Complex.re_add_im w).symm
  have hq : qrQ C = (qrS C : ℂ) + (qrT C : ℂ)*Complex.I := (Complex.re_add_im _).symm
  calc
    C.B w = C.B (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg C.B hw
    _ = w.re • C.B 1 + w.im • C.B Complex.I := by rw [map_add,map_smul,map_smul]
    _ = _ := by
      rw [qr_first_column,qr_second_column,hq]
      simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
      ring

theorem normalPath_before (C : TriangularChange) (t : ℝ) (ht : t ≤ 0) : normalPath C t = C.B := by
  apply ContinuousLinearEquiv.ext
  funext w
  rw [normalPath,normalEquiv_apply]
  simp only [pathA,pathS,pathT,pathRotation,Real.smoothTransition.zero_of_nonpos ht,
    sub_zero,one_mul,zero_mul,add_zero]
  exact (original_qr_formula C w).symm

theorem normalPath_after (C : TriangularChange) (t : ℝ) (ht : 1 ≤ t) :
    normalPath C t = reflection C := by
  apply ContinuousLinearEquiv.ext
  funext w
  rw [normalPath,normalEquiv_apply]
  simp only [pathA,pathS,pathT,pathRotation,Real.smoothTransition.one_of_one_le ht,
    sub_self,zero_mul,zero_add,one_mul,Complex.ofReal_zero,Complex.exp_zero]
  unfold signedUnit reflection
  split_ifs <;> apply Complex.ext <;> simp

end Poincare4D.ActualTriangularPlumbingIsotopy
