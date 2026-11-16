import SBA5R4LocalStrict
/- Flat-cutoff argument follows the read-only PCTS edge analysis, generalized
   to boundary points by separating the local/regDepth smoothness premises. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient)

theorem endpoint_cutoff_zero (j : Bool) {η : ℝ} (hη : 0 < η) (q : Ambient)
    (hx : |q.1.re-jTau j| = η) : jCut η (q.1.re-jTau j) = 0 := by
  have ht : 2-2*|q.1.re-jTau j|/η = 0 := by rw [hx]; field_simp; ring
  rw [jCut,ht]
  exact Real.smoothTransition.zero_of_nonpos (le_refl 0)

theorem endpoint_cutoff_smooth (j : Bool) {η : ℝ} (hη : 0 < η) (q : Ambient)
    (hx : |q.1.re-jTau j| = η) : ContDiffAt ℝ ∞ (fun x : Ambient => jCut η (x.1.re-jTau j)) q := by
  have hn : q.1.re-jTau j ≠ 0 := by intro h; rw [h,abs_zero] at hx; linarith
  have hX : ContDiffAt ℝ ∞ (fun x : Ambient => x.1.re-jTau j) q :=
    contDiff_re_fst.contDiffAt.sub contDiffAt_const
  exact Real.smoothTransition.contDiffAt.comp q
    (contDiffAt_const.sub ((contDiffAt_const.mul (hX.abs hn)).div_const η))

theorem endpoint_cutoff_hasFDeriv_zero (j : Bool) {η : ℝ} (hη : 0 < η) (q : Ambient)
    (hx : |q.1.re-jTau j| = η) :
    HasFDerivAt (fun x : Ambient => jCut η (x.1.re-jTau j)) (0 : Ambient →L[ℝ] ℝ) q := by
  have hv := endpoint_cutoff_zero j hη q hx
  have hmin : IsLocalMin (fun x : Ambient => jCut η (x.1.re-jTau j)) q := by
    change ∀ᶠ x in 𝓝 q, jCut η (q.1.re-jTau j) ≤ jCut η (x.1.re-jTau j)
    exact Filter.Eventually.of_forall (fun x => by rw [hv]; exact Real.smoothTransition.nonneg _)
  have hd := ((endpoint_cutoff_smooth j hη q hx).differentiableAt (by simp)).hasFDerivAt
  rw [hmin.fderiv_eq_zero] at hd
  exact hd

theorem redesign_correction_formula (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) :
    jLocalR2 negative j lam η = jLocalR negative j lam -
      (fun x : Ambient => (((jCut η (x.1.re-jTau j)*(regDepth lam (-x.1.im) x.2+x.1.im) : ℝ) : ℂ),(0 : ℂ))) := by
  funext x
  apply Prod.ext
  · apply Complex.ext <;> simp [jLocalR2] <;> ring
  · simp [jLocalR2]

theorem endpoint_redesign_smooth (negative j : Bool) (lam : ℝ → ℝ) {η : ℝ}
    (hη : 0 < η) (q : Ambient) (hx : |q.1.re-jTau j| = η)
    (hl : ContDiffAt ℝ ∞ (jLocalR negative j lam) q)
    (hr : ContDiffAt ℝ ∞ (fun x : Ambient => regDepth lam (-x.1.im) x.2) q) :
    ContDiffAt ℝ ∞ (jLocalR2 negative j lam η) q := by
  have hm := (endpoint_cutoff_smooth j hη q hx).mul (hr.add contDiff_im_fst.contDiffAt)
  have hc := (Complex.ofRealCLM.contDiff.contDiffAt.comp q hm).prodMk
    (show ContDiffAt ℝ ∞ (fun _ : Ambient => (0 : ℂ)) q from contDiffAt_const)
  rw [redesign_correction_formula]
  exact hl.sub hc

theorem endpoint_redesign_derivative_eq (negative j : Bool) (lam : ℝ → ℝ) {η : ℝ}
    (hη : 0 < η) (q : Ambient) (hx : |q.1.re-jTau j| = η)
    (hl : DifferentiableAt ℝ (jLocalR negative j lam) q)
    (hr : DifferentiableAt ℝ (fun x : Ambient => regDepth lam (-x.1.im) x.2) q) :
    fderiv ℝ (jLocalR2 negative j lam η) q = fderiv ℝ (jLocalR negative j lam) q := by
  have hd := hr.add (contDiff_im_fst.differentiable (by simp) q)
  have hc := endpoint_cutoff_hasFDeriv_zero j hη q hx
  have hm := hc.mul hd.hasFDerivAt
  have hv := endpoint_cutoff_zero j hη q hx
  simp only [hv,zero_smul,smul_zero,add_zero] at hm
  have hcorr : HasFDerivAt (fun x : Ambient =>
      (((jCut η (x.1.re-jTau j)*(regDepth lam (-x.1.im) x.2+x.1.im) : ℝ) : ℂ),(0 : ℂ)))
      (0 : Ambient →L[ℝ] Ambient) q := by
    have hh := (Complex.ofRealCLM.hasFDerivAt.comp q hm).prodMk (hasFDerivAt_const (0 : ℂ) q)
    convert hh using 1 <;> ext x <;> simp
  have hh := hl.hasFDerivAt.sub hcorr
  rw [← redesign_correction_formula] at hh
  simpa only [sub_zero] using hh.fderiv
end Poincare4D.SBA5.R4
