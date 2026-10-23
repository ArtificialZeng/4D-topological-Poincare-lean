import SeamParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedSeamImmersion
open Set GlobalSelfPlumbing
open ActualCorrectedMarkSmoothLiftNext ActualCorrectedMarkSmoothLiftProof
open scoped ContDiff

def phaseCylinder (R : ℝ) (p : ℝ × ℂ) : ℂ × ℂ :=
  (R • (Circle.exp (2*Real.pi*p.1) : ℂ),p.2)

theorem phaseCylinder_contDiff (R : ℝ) : ContDiff ℝ ∞ (phaseCylinder R) :=
  ((contDiff_circleExp (contDiff_const.mul contDiff_fst)).const_smul R).prodMk contDiff_snd

theorem phase_derivative {b : ℝ × ℂ → ℝ} {p : ℝ × ℂ}
    (hb : DifferentiableAt ℝ b p) (v : ℝ × ℂ) :
    fderiv ℝ (fun x => (Circle.exp (b x) : ℂ)) p v =
      (Circle.exp (b p) : ℂ)*((fderiv ℝ b p v : ℂ)*Complex.I) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp p hb.hasFDerivAt).mul_const Complex.I).cexp
  simp only [Circle.coe_exp]
  have he := congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℂ => L v) h.fderiv
  simpa [Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using he

theorem phaseCylinder_derivative_kernel (R : ℝ) (hR : R ≠ 0) (p v : ℝ × ℂ)
    (hv : fderiv ℝ (phaseCylinder R) p v = 0) : v = 0 := by
  have hb : ContDiff ℝ ∞ (fun x : ℝ × ℂ => 2*Real.pi*x.1) := contDiff_const.mul contDiff_fst
  have he := (contDiff_circleExp hb).differentiable (by simp) p
  have hscaled : DifferentiableAt ℝ (fun x : ℝ × ℂ => R • (Circle.exp (2*Real.pi*x.1) : ℂ)) p := by
    simpa only [Pi.smul_def] using he.const_smul R
  change fderiv ℝ (fun x : ℝ × ℂ => (R • (Circle.exp (2*Real.pi*x.1) : ℂ),x.2)) p v=0 at hv
  rw [hscaled.fderiv_prodMk differentiableAt_snd] at hv
  have hfirst := congrArg Prod.fst hv
  have hsecond := congrArg Prod.snd hv
  have hsder := he.hasFDerivAt.const_smul R
  simp only [Pi.smul_def] at hsder
  change fderiv ℝ (fun x : ℝ × ℂ => R • (Circle.exp (2*Real.pi*x.1) : ℂ)) p v=0 at hfirst
  rw [hsder.fderiv] at hfirst
  change R • (fderiv ℝ (fun x : ℝ × ℂ => (Circle.exp (2*Real.pi*x.1) : ℂ)) p v)=0 at hfirst
  have hphase := (smul_eq_zero.mp hfirst).resolve_left hR
  rw [phase_derivative (hb.differentiable (by simp) p)] at hphase
  have hcircle : (Circle.exp (2*Real.pi*p.1) : ℂ) ≠ 0 := by
    intro h
    have hnorm := Circle.norm_coe (Circle.exp (2*Real.pi*p.1))
    rw [h,norm_zero] at hnorm
    norm_num at hnorm
  have hangle := congrArg Complex.im ((mul_eq_zero.mp hphase).resolve_left hcircle)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
    Complex.ofReal_im,Complex.I_re,mul_zero,add_zero,Complex.zero_im] at hangle
  have hd : fderiv ℝ (fun x : ℝ × ℂ => 2*Real.pi*x.1) p =
      (2*Real.pi) • (ContinuousLinearMap.fst ℝ ℝ ℂ) :=
    ((2*Real.pi) • (ContinuousLinearMap.fst ℝ ℝ ℂ)).fderiv
  rw [hd] at hangle
  change 2*Real.pi*v.1=0 at hangle
  have hv1 : v.1=0 := (mul_eq_zero.mp hangle).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hv2 : v.2=0 := by
    change (fderiv ℝ (Prod.snd : ℝ × ℂ → ℂ) p) v = 0 at hsecond
    rw [fderiv_snd] at hsecond
    exact hsecond
  exact Prod.ext hv1 hv2

theorem phaseCylinder_derivative_injective (R : ℝ) (hR : R ≠ 0) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (phaseCylinder R) p) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply phaseCylinder_derivative_kernel R hR p (x-y)
  rw [map_sub,hxy,sub_self]

theorem lift_derivative_injective (m : ℤ) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (lift m) p) :=
  derivative_injective_of_leftInverse (contDiff_lift m) (contDiff_lift (-m)) (lift_neg_lift m) p

theorem child_physical_immersion {n : ℕ} (sign : Fin n → Bool) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (physical sign) p) := by
  change Function.Injective (fderiv ℝ
    (phaseCylinder (FiniteKinkPorts.outerRadius n) ∘ lift (FiniteCorrectedOuterMark.correction sign)) p)
  rw [fderiv_comp p ((phaseCylinder_contDiff _).differentiable (by simp) _)
    ((contDiff_lift _).differentiable (by simp) p)]
  exact (phaseCylinder_derivative_injective _ (FiniteKinkPorts.outerRadius_pos n).ne' _).comp
    (lift_derivative_injective _ p)

end Poincare4D.ActualCorrectedSeamImmersion
