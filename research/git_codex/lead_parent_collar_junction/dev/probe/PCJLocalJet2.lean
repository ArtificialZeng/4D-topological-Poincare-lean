import PCJStripModel2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- Separate regularization depth from true depth in a fixed smooth ambient jet. -/
def pcjJetReg2 : ((ℂ × ℂ) × ℝ) →L[ℝ] (ℂ × ℂ) :=
  let Q := ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ
  let τ := Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp Q)
  let W := ContinuousLinearMap.snd ℝ (ℂ × ℂ) ℝ
  (τ.smulRight (1 : ℂ) + W.smulRight (-Complex.I)).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp Q)

theorem pcjJetReg2_apply (p : (ℂ × ℂ) × ℝ) :
    pcjJetReg2 p = ((⟨p.1.1.re, -p.2⟩ : ℂ), p.1.2) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [pcjJetReg2]

/-- The square-root correction has vanishing first jet at true/regularized depth zero. -/
def pcjJetDelta2 (negative : Bool) (p : (ℂ × ℂ) × ℝ) : ℝ :=
  (Real.sqrt ((jBase negative (pcjJetReg2 p)).1 ^ 2 + p.1.1.im ^ 2) -
    Real.sqrt ((jBase negative (pcjJetReg2 p)).1 ^ 2 + p.2 ^ 2)) / 2

def pcjLocalJet2 (negative j : Bool) (p : (ℂ × ℂ) × ℝ) : ℂ × ℂ :=
  jLocal negative j (pcjJetReg2 p) +
    ((⟨pcjJetDelta2 negative p, pcjJetDelta2 negative p + p.2 + p.1.1.im⟩ : ℂ), 0)

/-- Exact formula at every profile value, including the cutoff strip. -/
theorem pcj_local_jet_identity2 (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) :
    jLocalR2 negative j lam η q =
      pcjLocalJet2 negative j (q, regDepth lam (-q.1.im) q.2) +
        ((⟨(1 - jCut η (q.1.re - jTau j)) * (regDepth lam (-q.1.im) q.2 + q.1.im), 0⟩ : ℂ), 0) := by
  have hsqrt (r s : ℝ) : Real.sqrt (r ^ 2 + s ^ 2) = Real.sqrt (s ^ 2 + r ^ 2) := by rw [add_comm]
  cases j <;> refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals
    simp [jLocalR2, jLocalR, pcjLocalJet2, pcjJetDelta2, pcjJetReg2_apply,
      jLocal_eq, jBase, jS, collarRadius1, collarRadius2, hsqrt] <;> ring

/-- The lifted local jet is smooth near the compact slice independently of every profile. -/
theorem pcj_cda_local_jet2 (negative j : Bool) {p : (ℂ × ℂ) × ℝ}
    (hg : pcjJetReg2 p ∈ goodL negative) : ContDiffAt ℝ ∞ (pcjLocalJet2 negative j) p := by
  have hR : ContDiffAt ℝ ∞ pcjJetReg2 p := pcjJetReg2.contDiff.contDiffAt
  have hB := (cda_jBase negative hg).comp p hR
  have hσ := hB.fst
  have hi : ContDiffAt ℝ ∞ (fun z : (ℂ × ℂ) × ℝ => z.1.1.im) p :=
    contDiff_im_fst.contDiffAt.comp p contDiff_fst.contDiffAt
  have hW : ContDiffAt ℝ ∞ (fun z : (ℂ × ℂ) × ℝ => z.2) p := contDiff_snd.contDiffAt
  have hD : ContDiffAt ℝ ∞ (pcjJetDelta2 negative) p :=
    ((cda_sqrt_sum' hi hσ hg.1).sub (cda_sqrt_sum' hW hσ hg.1)).div_const 2
  have hL := (cda_jLocal negative j hg).comp p hR
  have hcorr := (cda_complexMk hD ((hD.add hW).add hi)).prodMk
    (contDiffAt_const (c := (0 : ℂ)))
  exact hL.add hcorr

end Poincare4D.ParentCollarLead
