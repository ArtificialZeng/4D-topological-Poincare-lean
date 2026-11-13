import PCJDepthControl2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- Exact global function identity in a form suitable for Frechet composition. -/
theorem pcj_local_substitution2 (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) :
    jLocalR2 negative j lam η = fun q => pcjLocalJet2 negative j (pcjProfileLift2 lam q) +
      (regDepth lam (-q.1.im) q.2 + q.1.im - pcjLowering j lam η q) • (((1 : ℂ), 0) : ℂ × ℂ) := by
  funext q
  rw [pcj_local_jet_identity2]
  apply congrArg (fun z : ℂ × ℂ => pcjLocalJet2 negative j (pcjProfileLift2 lam q) + z)
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [pcjLowering] <;> ring

theorem pcj_fderiv_local_substitution2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative) (v : ℂ × ℂ) :
    fderiv ℝ (jLocalR2 negative j lam η) q v =
      fderiv ℝ (pcjLocalJet2 negative j) (pcjProfileLift2 lam q)
        (v, fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v) +
      (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + v.1.im -
        fderiv ℝ (pcjLowering j lam η) q v) • (((1 : ℂ), 0) : ℂ × ℂ) := by
  have hRp : pcjJetReg2 (pcjProfileLift2 lam q) = pcjRegPoint lam q := by
    rw [pcjJetReg2_apply]
    rfl
  have hH := ((pcj_cda_local_jet2 negative j (by rw [hRp]; exact hg)).differentiableAt (by simp)).hasFDerivAt
  have hWC := pcj_cda_regDepth hδ hp hW
  have hWF := (hWC.differentiableAt (by simp)).hasFDerivAt
  have hP := (hasFDerivAt_id (𝕜 := ℝ) q).prodMk hWF
  change HasFDerivAt (pcjProfileLift2 lam) _ q at hP
  have hIm : HasFDerivAt (fun p : ℂ × ℂ => p.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    Complex.imCLM.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
  have hphi : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q :=
    (pcj_contDiff_jCut hη).contDiffAt.comp q (contDiff_re_fst.contDiffAt.sub contDiffAt_const)
  have hLow : ContDiffAt ℝ ∞ (pcjLowering j lam η) q := by
    unfold pcjLowering
    simpa only [sub_neg_eq_add] using hphi.mul
      (hWC.add contDiff_im_fst.contDiffAt)
  have hb := (hWF.add hIm).sub (hLow.differentiableAt (by simp)).hasFDerivAt
  have hd := (hH.comp q hP).add (hb.smul_const (((1 : ℂ), 0) : ℂ × ℂ))
  change HasFDerivAt (fun p : ℂ × ℂ => pcjLocalJet2 negative j (pcjProfileLift2 lam p) +
    (regDepth lam (-p.1.im) p.2 + p.1.im - pcjLowering j lam η p) • (((1 : ℂ), 0) : ℂ × ℂ)) _ q at hd
  rw [pcj_local_substitution2, hd.fderiv]
  simp

def pcjLocalD2 (negative j : Bool) (u : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((⟨-jSide j * (2 * jRL negative) * v.1.re + u * v.1.im, v.1.im⟩ : ℂ),
    (⟨jSide j * v.2.re / 2, v.2.im⟩ : ℂ))

/-- Separate the new-jet error, normal profile derivative, and explicit cutoff cost. -/
theorem pcj_local_error_identity2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative) (v : ℂ × ℂ) :
    fderiv ℝ (jLocalR2 negative j lam η) q v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v =
      (fderiv ℝ (pcjLocalJet2 negative j) (pcjProfileLift2 lam q) - pcjJetA2 negative j)
        (v, fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v) +
      (-jCut η (q.1.re - jTau j) *
        (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im) -
        (regDepth lam (-q.1.im) q.2 - -q.1.im) *
          fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v) • (((1 : ℂ), 0) : ℂ × ℂ) := by
  rw [pcj_fderiv_local_substitution2 negative j hδ hη hp hW hg,
    pcj_fderiv_lowering hη hδ hp hW, sub_apply, pcjJetA2_apply]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [pcjLocalD2, pcjCutoffT2] <;> ring

/-- Quantitative actual-local comparison after the profile substitution. -/
theorem pcj_local_error_bound2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ ρ η ε c B : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hκ : κ ≤ c * η) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (hg : pcjRegPoint lam q ∈ goodL negative)
    (hjet : ‖fderiv ℝ (pcjLocalJet2 negative j) (pcjProfileLift2 lam q) - pcjJetA2 negative j‖ ≤ ε)
    (hcut : ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η)
    (v : ℂ × ℂ) :
    ‖fderiv ℝ (jLocalR2 negative j lam η) q v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v‖ ≤
      (ε * (1 + L) + L + 2 * B * c) * ‖v‖ := by
  have hW := pcj_regDepth_pos hp hq
  have hL := pcj_L_nonneg hp
  have hphi0 : 0 ≤ jCut η (q.1.re - jTau j) := Real.smoothTransition.nonneg _
  have hphi1 : jCut η (q.1.re - jTau j) ≤ 1 := Real.smoothTransition.le_one _
  have hdepth := pcj_depth_remainder2 hδ hp hW v
  have hcost := pcj_cutoff_cost hp hη hB hκ j q v hi hcut
  have hprof : |jCut η (q.1.re - jTau j) *
      (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im)| ≤ L * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg hphi0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hphi1).trans hdepth
  have hs : |-jCut η (q.1.re - jTau j) *
      (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im) -
      (regDepth lam (-q.1.im) q.2 - -q.1.im) *
        fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v| ≤
        (L + 2 * B * c) * ‖v‖ := by
    have ht := abs_add_le
      (-(jCut η (q.1.re - jTau j) * (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im)))
      (-((regDepth lam (-q.1.im) q.2 - -q.1.im) * fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v))
    simp only [abs_neg] at ht
    have hsum := ht.trans (add_le_add hprof hcost)
    rw [show L * ‖v‖ + 2 * B * c * ‖v‖ = (L + 2 * B * c) * ‖v‖ by ring] at hsum
    simpa only [neg_mul, sub_eq_add_neg] using hsum
  have hPv : ‖((v, fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v) : (ℂ × ℂ) × ℝ)‖ ≤ (1 + L) * ‖v‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by nlinarith [norm_nonneg v]) (pcj_depth_deriv_bound2 hδ hp hq hi v)
  rw [pcj_local_error_identity2 negative j hδ hη hp hW hg]
  calc
    _ ≤ ‖(fderiv ℝ (pcjLocalJet2 negative j) (pcjProfileLift2 lam q) - pcjJetA2 negative j)
        (v, fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v)‖ +
        ‖(-jCut η (q.1.re - jTau j) * (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im) -
          (regDepth lam (-q.1.im) q.2 - -q.1.im) * fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v) •
            (((1 : ℂ), 0) : ℂ × ℂ)‖ := norm_add_le _ _
    _ ≤ ε * ((1 + L) * ‖v‖) + (L + 2 * B * c) * ‖v‖ := by
      apply add_le_add
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hjet hPv (norm_nonneg _) hε)
      · simpa only [norm_smul, Real.norm_eq_abs, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] using hs
    _ = _ := by ring

end Poincare4D.ParentCollarLead
