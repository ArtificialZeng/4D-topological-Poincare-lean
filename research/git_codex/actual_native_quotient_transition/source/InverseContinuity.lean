import NativeContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualNativeQuotientTransition
open ActualFramingCoordinateNaturality

def complexPair (p : ℝ×ℝ) : ℂ := Complex.equivRealProdCLM.symm p

theorem inverse_formula (A : ℂ≃L[ℝ]ℂ) (z : ℂ) :
    A.symm z=complexPair
      ((z.re*(A Complex.I).im-(A Complex.I).re*z.im)/LinearMap.det (A : ℂ→ₗ[ℝ]ℂ),
       ((A 1).re*z.im-z.re*(A 1).im)/LinearMap.det (A : ℂ→ₗ[ℝ]ℂ)) := by
  have h := A.apply_symm_apply z
  rw [real_linear_expansion] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hr hi
  apply Complex.ext
  · change (A.symm z).re=_
    simp only [complexPair,Complex.equivRealProdCLM_symm_apply,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero]
    apply (eq_div_iff (real_det_ne_zero A)).mpr
    rw [real_det_formula]
    nlinarith [congrArg (fun x : ℝ=>x*(A Complex.I).im) hr,congrArg (fun x : ℝ=>x*(A Complex.I).re) hi]
  · change (A.symm z).im=_
    simp only [complexPair,Complex.equivRealProdCLM_symm_apply,Complex.add_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,add_zero]
    apply (eq_div_iff (real_det_ne_zero A)).mpr
    rw [real_det_formula]
    nlinarith [congrArg (fun x : ℝ=>x*(A 1).im) hr,congrArg (fun x : ℝ=>x*(A 1).re) hi]

theorem inverse_family_continuous {Y : Type} [TopologicalSpace Y]
    (L : Y→ℂ≃L[ℝ]ℂ) (h : Continuous (fun p : Y × ℂ =>L p.1 p.2)) :
    Continuous (fun p : Y × ℂ =>(L p.1).symm p.2) := by
  have ha : Continuous (fun y=>L y 1) := h.comp (continuous_id.prodMk continuous_const)
  have hb : Continuous (fun y=>L y Complex.I) := h.comp (continuous_id.prodMk continuous_const)
  have har := Complex.continuous_re.comp ha
  have hai := Complex.continuous_im.comp ha
  have hbr := Complex.continuous_re.comp hb
  have hbi := Complex.continuous_im.comp hb
  let D := fun y=>(L y 1).re*(L y Complex.I).im-(L y Complex.I).re*(L y 1).im
  have hD : Continuous D := (har.mul hbi).sub (hbr.mul hai)
  have hne : ∀ y,D y≠0 := fun y=>by simpa only [D,←real_det_formula] using real_det_ne_zero (L y)
  have h1 : Continuous (fun p : Y × ℂ =>
      (p.2.re*(L p.1 Complex.I).im-(L p.1 Complex.I).re*p.2.im)/D p.1) :=
    ((Complex.continuous_re.comp continuous_snd).mul (hbi.comp continuous_fst) |>.sub
      ((hbr.comp continuous_fst).mul (Complex.continuous_im.comp continuous_snd))).div
      (hD.comp continuous_fst) (fun p=>hne p.1)
  have h2 : Continuous (fun p : Y × ℂ =>
      ((L p.1 1).re*p.2.im-p.2.re*(L p.1 1).im)/D p.1) :=
    ((har.comp continuous_fst).mul (Complex.continuous_im.comp continuous_snd) |>.sub
      ((Complex.continuous_re.comp continuous_snd).mul (hai.comp continuous_fst))).div
      (hD.comp continuous_fst) (fun p=>hne p.1)
  have hc := Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)
  apply hc.congr
  intro p
  simpa only [Function.comp_apply,complexPair,real_det_formula,D] using (inverse_formula (L p.1) p.2).symm
end Poincare4D.ActualNativeQuotientTransition
