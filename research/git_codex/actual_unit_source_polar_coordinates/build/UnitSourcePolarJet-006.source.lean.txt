import UnitSourcePolarTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourcePolarCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

def sourceLinear (theta0 : Circle) (q : Plane) : ℂ :=
  (theta0 : ℂ)*(Complex.I*(q.1 : ℂ)-(q.2 : ℂ))
def sourceLinearInverse (theta0 : Circle) (z : ℂ) : Plane :=
  ((z/(theta0 : ℂ)).im,-(z/(theta0 : ℂ)).re)
lemma sourceLinear_left (theta0 : Circle) (q : Plane) :
    sourceLinearInverse theta0 (sourceLinear theta0 q)=q := by
  ext <;> simp [sourceLinearInverse,sourceLinear,mul_div_cancel_left₀,theta0.coe_ne_zero]
lemma sourceLinear_right (theta0 : Circle) (z : ℂ) :
    sourceLinear theta0 (sourceLinearInverse theta0 z)=z := by
  change (theta0 : ℂ)*(Complex.I*((z/(theta0 : ℂ)).im : ℂ)-
    (-(z/(theta0 : ℂ)).re : ℝ))=z
  rw [Complex.ofReal_neg,sub_neg_eq_add,mul_comm Complex.I,add_comm,
    Complex.re_add_im,mul_div_cancel₀ _ theta0.coe_ne_zero]
def sourceCLE (theta0 : Circle) : Plane ≃L[ℝ] ℂ :=
  ({ toFun := sourceLinear theta0
     invFun := sourceLinearInverse theta0
     left_inv := sourceLinear_left theta0
     right_inv := sourceLinear_right theta0
     map_add' := by intro p q; simp [sourceLinear,mul_add]; ring
     map_smul' := by intro r q; simp [sourceLinear,Complex.real_smul,Complex.ofReal_mul]; ring
   } : Plane ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv
lemma sourceCLE_apply (theta0 : Circle) (q : Plane) :
    sourceCLE theta0 q=sourceLinear theta0 q := rfl
lemma source_polar_center (theta0 : Circle) : sourcePolar theta0 sourceCenter=(theta0 : ℂ) := by
  simp [sourcePolar,sourceCenter]
lemma source_polar_smooth (theta0 : Circle) : ContDiff ℝ ∞ (sourcePolar theta0) := by
  have h1 : ContDiff ℝ ∞ (fun q : Plane => (q.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : Plane => (q.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.mul ((contDiff_const.mul (h1.sub contDiff_const)).cexp)).mul
    (contDiff_const.sub h2)
lemma source_polar_derivative (theta0 : Circle) :
    HasFDerivAt (sourcePolar theta0) (sourceCLE theta0 : Plane →L[ℝ] ℂ) sourceCenter := by
  let D1 : Plane →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let D2 : Plane →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h1 : HasFDerivAt (fun q : Plane => (q.1 : ℂ)) D1 sourceCenter :=
    Complex.ofRealCLM.hasFDerivAt.comp sourceCenter hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : Plane => (q.2 : ℂ)) D2 sourceCenter :=
    Complex.ofRealCLM.hasFDerivAt.comp sourceCenter hasFDerivAt_snd
  have hh := ((((h1.sub_const (1/2)).const_mul Complex.I).cexp).const_mul (theta0 : ℂ)).mul
    (h2.const_sub 1)
  have hEq : ((↑theta0 * Complex.exp (Complex.I * ((sourceCenter.1 : ℂ) - 1/2))) • -D2 +
      (1-(sourceCenter.2 : ℂ)) • (theta0 : ℂ) •
        Complex.exp (Complex.I*((sourceCenter.1 : ℂ)-1/2)) • Complex.I • D1) =
      (sourceCLE theta0 : Plane →L[ℝ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [sourceCLE_apply,sourceLinear,sourceCenter,D1,D2]
    ring
  rw [hEq] at hh
  exact hh
lemma source_polar_norm (theta0 : Circle) (q : Plane) (hq : q.2<1) :
    ‖sourcePolar theta0 q‖=1-q.2 := by
  rw [sourcePolar,norm_mul,norm_mul,Circle.norm_coe,one_mul]
  have he : ‖Complex.exp (Complex.I*((q.1 : ℂ)-1/2))‖=1 := by
    rw [Complex.norm_exp]
    simp
  rw [he,one_mul]
  rw [show (1 : ℂ)-(q.2 : ℂ)=((1-q.2 : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hq)]
end Poincare4D.ActualUnitSourcePolarCoordinates
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.source_polar_derivative
