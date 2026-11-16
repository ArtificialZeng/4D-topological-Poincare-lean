import PCTSEdgeSmooth

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

/-- The cutoff has zero differential at its zero boundary. This uses Fermat's
local-minimum theorem, so no one-sided eventual equality is incorrectly assumed. -/
theorem edge_cutoff_hasFDeriv_zero (j : Bool) {η : ℝ} (hη : 0 < η) (q : Ambient)
    (hx : |q.1.re-jTau j| = η) :
    HasFDerivAt (fun x : Ambient => jCut η (x.1.re-jTau j)) (0 : Ambient →L[ℝ] ℝ) q := by
  have hn : q.1.re-jTau j ≠ 0 := by
    intro he
    rw [he,abs_zero] at hx
    linarith
  have hv : jCut η (q.1.re-jTau j) = 0 := jCut_far hη hx.ge
  have hmin : IsLocalMin (fun x : Ambient => jCut η (x.1.re-jTau j)) q := by
    change ∀ᶠ x in 𝓝 q, jCut η (q.1.re-jTau j) ≤ jCut η (x.1.re-jTau j)
    exact Filter.Eventually.of_forall (fun x => by rw [hv]; exact Real.smoothTransition.nonneg _)
  have hd := ((edge_jCut_smooth j η q hn).differentiableAt (by simp)).hasFDerivAt
  rw [hmin.fderiv_eq_zero] at hd
  exact hd

/-- The ACTUAL redesigned and local port-polar formulas have identical differentials
at |X|=eta. Their equality is only pointwise/jet equality here, not neighborhood equality. -/
theorem edge_jLocalR2_fderiv_eq (negative j : Bool) (lam : ℝ → ℝ) {δ κ η : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ (1/4) κ) (hη : 0 < η) (q : Ambient)
    (hn : q.1.im < 0) (hx : |q.1.re-jTau j| = η) :
    fderiv ℝ (jLocalR2 negative j lam η) q = fderiv ℝ (jLocalR negative j lam) q := by
  have hreg : 0 < regDepth lam (-q.1.im) q.2 := by
    unfold regDepth
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (lam ‖q.2‖)]
  have hd : ContDiffAt ℝ ∞ (fun x : Ambient => regDepth lam (-x.1.im) x.2+x.1.im) q :=
    ((cda_regDepth hδ hp hreg).comp q contDiff_toCollar.contDiffAt).add contDiff_im_fst.contDiffAt
  have hc := edge_cutoff_hasFDeriv_zero j hη q hx
  have hmul := hc.mul ((hd.differentiableAt (by simp)).hasFDerivAt)
  have hv : jCut η (q.1.re-jTau j) = 0 := jCut_far hη hx.ge
  simp only [hv,zero_smul,smul_zero,add_zero] at hmul
  have hcorr : HasFDerivAt (fun x : Ambient =>
      (((jCut η (x.1.re-jTau j)*(regDepth lam (-x.1.im) x.2+x.1.im) : ℝ) : ℂ),(0 : ℂ)))
      (0 : Ambient →L[ℝ] Ambient) q := by
    have hh := (Complex.ofRealCLM.hasFDerivAt.comp q hmul).prodMk (hasFDerivAt_const (0 : ℂ) q)
    convert hh using 1 <;> ext x <;> simp
  have hl := ((edge_jLocalR_smooth negative j lam hδ hp q hn).differentiableAt (by simp)).hasFDerivAt
  have hh := hl.sub hcorr
  have he : jLocalR2 negative j lam η = jLocalR negative j lam -
      (fun x : Ambient => (((jCut η (x.1.re-jTau j)*(regDepth lam (-x.1.im) x.2+x.1.im) : ℝ) : ℂ), (0 : ℂ))) := by
    funext x
    apply Prod.ext
    · apply Complex.ext <;> simp [jLocalR2] <;> ring
    · simp [jLocalR2]
  rw [he]
  simpa only [sub_zero] using hh.fderiv

end PCTS
end Poincare4D.ParentCollarLead
