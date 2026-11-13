import HGCoreGlue

/-! The model cocore is a genuine Euclidean ball of a fixed positive radius. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

def hg_cocoreHeight (r : ℝ) : ℝ := -r ^ 2 - 1 + 2 * beta (2 * r ^ 2)

lemma hg_cocoreHeight_continuous : Continuous hg_cocoreHeight := by
  unfold hg_cocoreHeight beta
  exact (by fun_prop : Continuous (fun r : ℝ => -r ^ 2 - 1)).add
    (continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop)))

lemma hg_cocoreHeight_strictAnti : StrictAntiOn hg_cocoreHeight (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have hs : a ^ 2 < b ^ 2 := by nlinarith
  have hbeta := hg_beta_antitone (show 2 * a ^ 2 ≤ 2 * b ^ 2 by linarith)
  unfold hg_cocoreHeight
  linarith

lemma hg_cocoreHeight_zero : hg_cocoreHeight 0 = 1 := by
  norm_num [hg_cocoreHeight, hg_beta_eq_one (by norm_num : (0 : ℝ) ≤ 1)]

lemma hg_cocore_radius_exists : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ hg_cocoreHeight r = 0 := by
  have h1 : hg_cocoreHeight 1 ≤ 0 := by
    have hb : beta 2 ≤ 1 := Real.smoothTransition.le_one _
    norm_num [hg_cocoreHeight] at *
    linarith
  have h0 : 0 ≤ hg_cocoreHeight 0 := by rw [hg_cocoreHeight_zero]; norm_num
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hg_cocoreHeight_continuous.continuousOn ⟨h1, h0⟩
  have hp : 0 < r := by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, hg_cocoreHeight_zero] at he
      norm_num at he
    · exact h
  exact ⟨r, hp, hr.2, he⟩

lemma hg_cocoreHeight_nonneg_iff {r : ℝ} (hr : 0 < r) (hz : hg_cocoreHeight r = 0)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hg_cocoreHeight s ↔ s ≤ r := by
  constructor
  · intro h
    by_contra hn
    have hlt := hg_cocoreHeight_strictAnti hr.le hs (lt_of_not_ge hn)
    linarith
  · intro h
    rcases h.eq_or_lt with he | hlt
    · simpa [he, hz]
    · have hh := hg_cocoreHeight_strictAnti hs hr.le hlt
      linarith

lemma hg_modelCocore_ball {r : ℝ} (hr : 0 < r) (hz : hg_cocoreHeight r = 0)
    (p : Placement) (k : ℕ) :
    modelCocore p k = modelDomain p k ∩ {w : MS k | w.1 = 0 ∧ ‖w.2‖ ≤ r} := by
  ext w
  simp only [modelCocore, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨hd, hx, hm⟩
    refine ⟨hd, hx, ?_⟩
    apply (hg_cocoreHeight_nonneg_iff hr hz (norm_nonneg w.2)).mp
    simpa [hg_cocoreHeight, mu1, mu0, hx] using hm
  · rintro ⟨hd, hx, hm⟩
    refine ⟨hd, hx, ?_⟩
    have hh := (hg_cocoreHeight_nonneg_iff hr hz (norm_nonneg w.2)).mpr hm
    simpa [hg_cocoreHeight, mu1, mu0, hx] using hh

end Poincare4D.H1.Handle
