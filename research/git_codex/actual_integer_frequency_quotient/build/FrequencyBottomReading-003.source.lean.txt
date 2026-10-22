import IntegerFrequencyQuotientMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualIntegerFrequencyQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch

/-- Universal e1 reading of the frozen Householder formula. The shear fixes e1. -/
theorem reading_e1_formula (m : ℤ) (q : Plane) :
    multiReading m q ClosedBoundaryTwistPatch.e1 = Complex.equivRealProdCLM.symm
      (-aCoeff m q*bCoeff m q/(lengthV m q*(lengthV m q+dCoeff m q)),
       -1+aCoeff m q^2/(lengthV m q*(lengthV m q+dCoeff m q))) := by
  change Complex.equivRealProdCLM.symm
    ((normalReflect m q (shear m q ClosedBoundaryTwistPatch.e1)) 2,
     -(normalReflect m q (shear m q ClosedBoundaryTwistPatch.e1)) 1)=_
  apply congrArg Complex.equivRealProdCLM.symm
  ext <;> simp [normalReflect,shear,ActualWholePatchQuotient.reflect,
    ActualWholePatchQuotient.poleFunctional,ActualWholePatchQuotient.poleVector,
    ClosedBoundaryTwistPatch.e1,ActualWholePatchQuotient.e0,smul_eq_mul,
    div_eq_mul_inv,mul_inv_rev] <;> ring

theorem bottom_coefficients (m : ℤ) (u : ℝ) :
    aCoeff m (u,0)=Real.sin (angle_m m u) ∧
    bCoeff m (u,0)=Real.cos (angle_m m u) ∧
    dCoeff m (u,0)= -Real.sin (angle_m m u)/2 := by
  rw [a_formula,b_formula,d_formula]
  simp [amplitude_low (by norm_num : (0:ℝ)≤1/2),
    amplitude_deriv_low (by norm_num : (0:ℝ)<1/2)]

theorem bottom_length (m : ℤ) (u : ℝ) : lengthV m (u,0)=bottomLength m u := by
  obtain ⟨ha,hb,hd⟩ := bottom_coefficients m u
  unfold lengthV bottomLength
  rw [ha,hb,hd]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq (angle_m m u)]

theorem bottom_length_pos (m : ℤ) (u : ℝ) : 0<bottomLength m u := by
  rw [←bottom_length]
  exact lengthV_pos m (u,0)

theorem bottom_denominator_pos (m : ℤ) (u : ℝ) : 0<bottomDenominator m u := by
  have hh := pole_clearance m (u,0) (le_refl 0)
  rw [bottom_length,(bottom_coefficients m u).2.2] at hh
  exact mul_pos (bottom_length_pos m u) (by linarith)

theorem bottom_reading_formula (m : ℤ) (u : ℝ) :
    multiReading m (u,0) ClosedBoundaryTwistPatch.e1=bottomReading m u := by
  obtain ⟨ha,hb,hd⟩ := bottom_coefficients m u
  rw [reading_e1_formula,ha,hb,hd,bottom_length]
  unfold bottomReading bottomDenominator
  congr 1 <;> congr 1 <;> ring

theorem bottom_e1_not_range (m : ℤ) (u : ℝ) :
    ClosedBoundaryTwistPatch.e1∉(fderiv ℝ (multiPatch m) (u,0)).range := by
  rintro ⟨w,hw⟩
  change fderiv ℝ (multiPatch m) (u,0) w=ClosedBoundaryTwistPatch.e1 at hw
  rw [multi_fderiv m (u,0) w] at hw
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h3 := congrFun hw 3
  simp only [ClosedBoundaryTwistPatch.e1,Matrix.cons_val_zero] at h0
  have hw0 : w.1=0 := h0
  simp [hw0,amplitude_low (by norm_num : (0:ℝ)≤1/2),
    amplitude_deriv_low (by norm_num : (0:ℝ)<1/2),ClosedBoundaryTwistPatch.e1] at h1 h3
  rcases h3 with hs | hwz <;> simp_all

theorem bottom_reading_nonzero (m : ℤ) (u : ℝ) : bottomReading m u≠0 := by
  intro hz
  apply bottom_e1_not_range m u
  rw [←multiReading_kernel m (u,0) (le_refl 0)]
  change multiReading m (u,0) ClosedBoundaryTwistPatch.e1=0
  rw [bottom_reading_formula,hz]
end Poincare4D.ActualIntegerFrequencyQuotient
