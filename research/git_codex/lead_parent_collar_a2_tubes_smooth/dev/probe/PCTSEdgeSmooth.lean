import PCTSEdgePreflight

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open BoundaryPeriodicLocal (epsilon phaseConstant leftParameter rightParameter)
open GlobalSelfPlumbing (Ambient)

/-- Direct smoothness of the actual local port-polar formula at negative depth.
No junction-box certificate or pinned local-phase membership is needed. -/
theorem edge_jLocalR_smooth (negative j : Bool) (lam : ℝ → ℝ) {δ κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ (1/4) κ) (q : Ambient) (hn : q.1.im < 0) :
    ContDiffAt ℝ ∞ (jLocalR negative j lam) q := by
  let d := fun x : Ambient => regDepth lam (-x.1.im) x.2
  let B := fun x : Ambient => collarBase negative (d x)
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2*x.1.re),x.2.re)
  have hd0 : 0 < d q := by
    unfold d regDepth
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (lam ‖q.2‖)]
  have hd : ContDiffAt ℝ ∞ d q :=
    (cda_regDepth hδ hp hd0).comp q contDiff_toCollar.contDiffAt
  have hB : ContDiffAt ℝ ∞ B q := by
    have hInput : ContDiffAt ℝ ∞ (fun x : Ambient => ((x.1.re,x.2),d x)) q :=
      contDiff_toCollar.contDiffAt.fst.prodMk hd
    have hh := (cda_cB negative (p := ((q.1.re,q.2),d q)) hd0.ne').comp q hInput
    simpa only [Function.comp_def,cB,cS] using hh
  have hD : ContDiffAt ℝ ∞ (fun x : Ambient => -x.1.im) q := contDiff_im_fst.contDiffAt.neg
  have hV : ContDiffAt ℝ ∞ (fun x : Ambient => x.2.im) q := contDiff_im_snd.contDiffAt
  have hr₁ := cda_collarRadius1 hD hB.fst (neg_pos.mpr hn).ne'
  have hr₂ := cda_collarRadius2 hD hB.fst (neg_pos.mpr hn).ne'
  have hw := cda_smoothWeight hd hB.fst hd0.ne'
  cases j
  · have ha : ContDiffAt ℝ ∞ (fun x : Ambient => (B x).2+epsilon negative*smoothWeight (d x) (B x).1*x.2.im) q :=
      hB.snd.add ((contDiffAt_const.mul hw).mul hV)
    exact (cda_complexMk hr₁ hr₂).prodMk (cda_complexMk ha hV)
  · have ha : ContDiffAt ℝ ∞ (fun x : Ambient => -(B x).2+epsilon negative*phaseConstant negative+
        epsilon negative*(1-smoothWeight (d x) (B x).1)*x.2.im+(if negative then 2*Real.pi else 0)) q :=
      ((hB.snd.neg.add contDiffAt_const).add
        ((contDiffAt_const.mul (contDiffAt_const.sub hw)).mul hV)).add contDiffAt_const
    exact (cda_complexMk hr₂ hr₁).prodMk (cda_complexMk ha hV)

/-- The radial cutoff is smooth whenever the signed phase displacement is nonzero. -/
theorem edge_jCut_smooth (j : Bool) (η : ℝ) (q : Ambient) (hx : q.1.re-jTau j ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Ambient => jCut η (x.1.re-jTau j)) q := by
  have hX : ContDiffAt ℝ ∞ (fun x : Ambient => x.1.re-jTau j) q :=
    contDiff_re_fst.contDiffAt.sub contDiffAt_const
  exact Real.smoothTransition.contDiffAt.comp q
    (contDiffAt_const.sub ((contDiffAt_const.mul (hX.abs hx)).div_const η))

/-- The single redesigned formula is directly smooth across |X|=eta, even though
that boundary is excluded from the analytic junction certificate. -/
theorem edge_jLocalR2_smooth (negative j : Bool) (lam : ℝ → ℝ) {δ κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ (1/4) κ) (η : ℝ) (q : Ambient)
    (hn : q.1.im < 0) (hx : q.1.re-jTau j ≠ 0) :
    ContDiffAt ℝ ∞ (jLocalR2 negative j lam η) q := by
  have hl := edge_jLocalR_smooth negative j lam hδ hp q hn
  have hreg : 0 < regDepth lam (-q.1.im) q.2 := by
    unfold regDepth
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (lam ‖q.2‖)]
  have hd := (cda_regDepth hδ hp hreg).comp q contDiff_toCollar.contDiffAt
  have hD : ContDiffAt ℝ ∞ (fun x : Ambient => -x.1.im) q := contDiff_im_fst.contDiffAt.neg
  have hr := Complex.reCLM.contDiff.contDiffAt.comp q hl.fst
  have hi := Complex.imCLM.contDiff.contDiffAt.comp q hl.fst
  exact (cda_complexMk (hr.sub ((edge_jCut_smooth j η q hx).mul (hd.sub hD))) hi).prodMk hl.snd

end PCTS
end Poincare4D.ParentCollarLead
