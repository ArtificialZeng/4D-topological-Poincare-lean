import PCJSmooth

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- Exact blend derivative, without a one-parameter-model substitution. -/
theorem pcj_fderiv_blend (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative)
    (hb : q ∈ goodB j) :
    fderiv ℝ (jPolarR2 negative j lam η) q =
      fderiv ℝ (jLocalR2 negative j lam η) q +
        (jWeightR j lam q • (fderiv ℝ (jOut negative j) q - fderiv ℝ (jLocalR2 negative j lam η) q) +
          (fderiv ℝ (jWeightR j lam) q).smulRight (jOut negative j q - jLocalR2 negative j lam η q)) := by
  have hl := (pcj_cda_jLocalR2 negative j hη hδ hp hW hg).differentiableAt (by simp)
  have ho := (cda_jOut negative j hb).differentiableAt (by simp)
  have hw := (pcj_cda_jWeightR (j := j) hδ hp hW).differentiableAt (by simp)
  exact (hl.hasFDerivAt.add (hw.hasFDerivAt.smul (ho.hasFDerivAt.sub hl.hasFDerivAt))).fderiv

/-- The full lowering term, including its normal-disk dependence. -/
def pcjLowering (j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) : ℝ :=
  jCut η (q.1.re - jTau j) * (regDepth lam (-q.1.im) q.2 - -q.1.im)

theorem pcj_fderiv_lowering {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ × ℂ) :
    fderiv ℝ (pcjLowering j lam η) q v =
      jCut η (q.1.re - jTau j) *
        (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + v.1.im) +
      (regDepth lam (-q.1.im) q.2 - -q.1.im) *
        fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v := by
  have hc : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q :=
    (pcj_contDiff_jCut hη).contDiffAt.comp q (contDiff_re_fst.contDiffAt.sub contDiffAt_const)
  have hw := (pcj_cda_regDepth hδ hp hW).differentiableAt (by simp)
  have hd : HasFDerivAt (fun p : ℂ × ℂ => -p.1.im)
      (-Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    (Complex.imCLM.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).neg
  have he := (hc.differentiableAt (by simp)).hasFDerivAt.mul (hw.hasFDerivAt.sub hd)
  have hx := congrArg (fun A : (ℂ × ℂ) →L[ℝ] ℝ => A v) he.fderiv
  change fderiv ℝ (pcjLowering j lam η) q v = _ at hx
  simpa [mul_add] using hx

end Poincare4D.ParentCollarLead
