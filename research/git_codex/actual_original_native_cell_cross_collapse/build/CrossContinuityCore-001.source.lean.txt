import CrossWeightCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval

lemma cross_norm_le (p : ℂ × ℂ) : ‖crossRetraction p‖≤‖p‖ := by
  simp only [Prod.norm_def]
  exact max_le_max (cross_norm_decreases p).1 (cross_norm_decreases p).2

lemma cross_continuous_at_zero : ContinuousAt crossRetraction (0 : ℂ × ℂ) := by
  apply Metric.continuousAt_iff.mpr
  intro eps heps
  refine ⟨eps,heps,?_⟩
  intro p hp
  have h : ‖p‖<eps := by simpa only [dist_zero_right] using hp
  simpa only [cross_zero,dist_zero_right] using (cross_norm_le p).trans_lt h

lemma cross_weight_continuous_at {A : Type} [TopologicalSpace A] {f g : A → ℝ} {p : A}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hne : max (f p) (g p)≠0) :
    ContinuousAt (fun q => crossWeight (f q) (g q)) p := by
  exact continuousAt_const.min (continuousAt_const.max ((continuousAt_const.mul (hf.sub hg)).div (hf.max hg) hne))

lemma cross_continuous_at {p : ℂ × ℂ} (hne : p≠0) : ContinuousAt crossRetraction p := by
  have hden : max ‖p.1‖ ‖p.2‖≠0 := by
    simpa only [Prod.norm_def] using norm_ne_zero_iff.mpr hne
  have hden' : max ‖p.2‖ ‖p.1‖≠0 := by rw [max_comm];exact hden
  have hx : ContinuousAt (fun q : ℂ × ℂ => ‖q.1‖) p := continuous_fst.norm.continuousAt
  have hy : ContinuousAt (fun q : ℂ × ℂ => ‖q.2‖) p := continuous_snd.norm.continuousAt
  exact ((cross_weight_continuous_at hx hy hden).smul continuous_fst.continuousAt).prodMk
    ((cross_weight_continuous_at hy hx hden').smul continuous_snd.continuousAt)

lemma cross_retraction_continuous : Continuous crossRetraction := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p=0
  · subst p
    exact cross_continuous_at_zero
  · exact cross_continuous_at hp

lemma cross_homotopy_continuous : Continuous crossHomotopy := by
  unfold crossHomotopy
  exact ((continuous_const.sub continuous_fst).smul continuous_snd).add
    (continuous_fst.smul (cross_retraction_continuous.comp continuous_snd))

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.cross_retraction_continuous
