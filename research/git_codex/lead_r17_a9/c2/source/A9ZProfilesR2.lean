import A9ZSupportR2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open GlobalSelfPlumbing (normalRadius)
open ThreeStageSmoothAtlas (stD hasDerivAt_st stD_nonneg)

/-- Smooth radial scale `s(u)`: linear `u / u₃` on `(-∞, 7/8]` and identically `1` on `[u₃, ∞)`. -/
def collarScaleProf (r D₀ u : ℝ) : ℝ :=
  let β := Real.smoothTransition ((u - 7 / 8) / (profU3 r D₀ - 7 / 8))
  (1 - β) * (u / profU3 r D₀) + β

/-- Combined outside normal radius `h(u) = s(u) * (normalRadius - D(u))`. -/
def collarHeightProf (r D₀ u : ℝ) : ℝ :=
  collarScaleProf r D₀ u * (normalRadius - collarDepthProf r D₀ u)

/-- Local-arc radius multipliers `s₁(u, τ), s₂(u, τ)`. -/
def s1Prof (r D₀ u τ : ℝ) : ℝ := (1 - chi1 τ) * collarScaleProf r D₀ u + chi1 τ
def s2Prof (r D₀ u τ : ℝ) : ℝ := (1 - chi2 τ) * collarScaleProf r D₀ u + chi2 τ

section ScaleProfile
variable {r D₀ : ℝ} (hr : 0 < r) (hD₀ : 0 < D₀) (hDr : D₀ ≤ r / 32)
include hr hD₀ hDr

theorem contDiff_collarScaleProf : ContDiff ℝ ∞ (collarScaleProf r D₀) := by
  unfold collarScaleProf
  have hβ : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition ((u - 7 / 8) / (profU3 r D₀ - 7 / 8))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.sub hβ).mul (contDiff_id.div_const _)).add hβ

theorem collarScaleProf_eq_of_le {u : ℝ} (hu : u ≤ 7 / 8) :
    collarScaleProf r D₀ u = u / profU3 r D₀ := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  unfold collarScaleProf
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

theorem collarScaleProf_zero : collarScaleProf r D₀ 0 = 0 := by
  rw [collarScaleProf_eq_of_le hr hD₀ hDr (by norm_num), zero_div]

theorem collarScaleProf_eq_one {u : ℝ} (hu : profU3 r D₀ ≤ u) : collarScaleProf r D₀ u = 1 := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  unfold collarScaleProf
  have hge : 1 ≤ (u - 7 / 8) / (profU3 r D₀ - 7 / 8) := by rw [one_le_div (by linarith)]; linarith
  rw [Real.smoothTransition.one_of_one_le hge]; ring

theorem hasDerivAt_collarScaleProf (u : ℝ) :
    HasDerivAt (collarScaleProf r D₀)
      (stD ((u - 7 / 8) / (profU3 r D₀ - 7 / 8)) / (profU3 r D₀ - 7 / 8) * (1 - u / profU3 r D₀) +
        (1 - Real.smoothTransition ((u - 7 / 8) / (profU3 r D₀ - 7 / 8))) / profU3 r D₀) u := by
  have hlin : HasDerivAt (fun x : ℝ => (x - 7 / 8) / (profU3 r D₀ - 7 / 8))
      (1 / (profU3 r D₀ - 7 / 8)) u := by
    simpa using ((hasDerivAt_id u).sub_const (7 / 8)).div_const (profU3 r D₀ - 7 / 8)
  have hβ : HasDerivAt (fun x : ℝ => Real.smoothTransition ((x - 7 / 8) / (profU3 r D₀ - 7 / 8)))
      (stD ((u - 7 / 8) / (profU3 r D₀ - 7 / 8)) * (1 / (profU3 r D₀ - 7 / 8))) u :=
    (hasDerivAt_st _).comp u hlin
  have hlin2 : HasDerivAt (fun x : ℝ => x / profU3 r D₀) (1 / profU3 r D₀) u := by
    simpa using (hasDerivAt_id u).div_const (profU3 r D₀)
  unfold collarScaleProf
  exact (((hβ.const_sub 1).mul hlin2).add hβ).congr_deriv (by ring)

theorem deriv_collarScaleProf_nonneg {u : ℝ} (_hu : u ≤ 1) : 0 ≤ deriv (collarScaleProf r D₀) u := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  have hu3 : 0 < profU3 r D₀ := by linarith
  rcases le_or_gt u (profU3 r D₀) with h | h
  · rw [(hasDerivAt_collarScaleProf hr hD₀ hDr u).deriv]
    have hden : 0 < profU3 r D₀ - 7 / 8 := by linarith
    have h1 : 0 ≤ stD ((u - 7 / 8) / (profU3 r D₀ - 7 / 8)) := stD_nonneg _
    have h2 : 0 ≤ 1 - u / profU3 r D₀ := sub_nonneg.mpr ((div_le_one hu3).mpr h)
    have h3 : 0 ≤ 1 - Real.smoothTransition ((u - 7 / 8) / (profU3 r D₀ - 7 / 8)) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    positivity
  · have hev : collarScaleProf r D₀ =ᶠ[𝓝 u] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with x hx; exact collarScaleProf_eq_one hr hD₀ hDr hx.le
    rw [hev.deriv_eq, deriv_const]

theorem deriv_collarScaleProf_pos {u : ℝ} (hu : u < profU3 r D₀) : 0 < deriv (collarScaleProf r D₀) u := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  have hu3 : 0 < profU3 r D₀ := by linarith
  have hden : 0 < profU3 r D₀ - 7 / 8 := by linarith
  rw [(hasDerivAt_collarScaleProf hr hD₀ hDr u).deriv]
  have h1 : 0 ≤ stD ((u - 7 / 8) / (profU3 r D₀ - 7 / 8)) := stD_nonneg _
  have h2 : 0 ≤ 1 - u / profU3 r D₀ := sub_nonneg.mpr ((div_le_one hu3).mpr hu.le)
  have hlt : (u - 7 / 8) / (profU3 r D₀ - 7 / 8) < 1 := by rw [div_lt_one hden]; linarith
  have h3 : 0 < 1 - Real.smoothTransition ((u - 7 / 8) / (profU3 r D₀ - 7 / 8)) :=
    sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one hlt)
  have hterm1 : 0 ≤ stD ((u - 7 / 8) / (profU3 r D₀ - 7 / 8)) / (profU3 r D₀ - 7 / 8) *
      (1 - u / profU3 r D₀) := by positivity
  have hterm2 : 0 < (1 - Real.smoothTransition ((u - 7 / 8) / (profU3 r D₀ - 7 / 8))) / profU3 r D₀ :=
    div_pos h3 hu3
  linarith

theorem collarScaleProf_bounds {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    0 ≤ collarScaleProf r D₀ u ∧ collarScaleProf r D₀ u ≤ 1 := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  have hu3 : 0 < profU3 r D₀ := by linarith
  rcases le_or_gt u (profU3 r D₀) with h | h
  · unfold collarScaleProf
    have hβ0 := Real.smoothTransition.nonneg ((u - 7 / 8) / (profU3 r D₀ - 7 / 8))
    have hβ1 := Real.smoothTransition.le_one ((u - 7 / 8) / (profU3 r D₀ - 7 / 8))
    have hq0 : 0 ≤ u / profU3 r D₀ := div_nonneg hu0 hu3.le
    have hq1 : u / profU3 r D₀ ≤ 1 := (div_le_one hu3).mpr h
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [collarScaleProf_eq_one hr hD₀ hDr h.le]; exact ⟨zero_le_one, le_rfl⟩

theorem collarScaleProf_ge_ratio {u : ℝ} (hu : u ≤ profU3 r D₀) :
    u / profU3 r D₀ ≤ collarScaleProf r D₀ u := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  have hu3 : 0 < profU3 r D₀ := by linarith
  unfold collarScaleProf
  have hβ0 := Real.smoothTransition.nonneg ((u - 7 / 8) / (profU3 r D₀ - 7 / 8))
  have hq1 : u / profU3 r D₀ ≤ 1 := (div_le_one hu3).mpr hu
  nlinarith

theorem collarScaleProf_pos {u : ℝ} (hu0 : 0 < u) (_hu1 : u ≤ 1) : 0 < collarScaleProf r D₀ u := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  rcases le_or_gt u (profU3 r D₀) with h | h
  · exact lt_of_lt_of_le (div_pos hu0 (by linarith)) (collarScaleProf_ge_ratio hr hD₀ hDr h)
  · rw [collarScaleProf_eq_one hr hD₀ hDr h.le]; exact zero_lt_one

theorem collarScaleProf_monotoneOn : MonotoneOn (collarScaleProf r D₀) (Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (contDiff_collarScaleProf hr hD₀ hDr).continuous.continuousOn
    (fun _u _ => (hasDerivAt_collarScaleProf hr hD₀ hDr _u).differentiableAt.differentiableWithinAt)
    (fun _u hu => deriv_collarScaleProf_nonneg hr hD₀ hDr (interior_subset hu).2)

theorem collarScaleProf_strictMonoOn : StrictMonoOn (collarScaleProf r D₀) (Icc 0 (profU3 r D₀)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (contDiff_collarScaleProf hr hD₀ hDr).continuous.continuousOn
    fun u hu => by
      rw [interior_Icc] at hu
      exact deriv_collarScaleProf_pos hr hD₀ hDr hu.2

theorem collarScaleProf_ge_15_16 {u : ℝ} (hu : profU2 r D₀ ≤ u) (hu1 : u ≤ 1) :
    (15 / 16 : ℝ) < collarScaleProf r D₀ u := by
  obtain ⟨h2l, h23, _, hrat⟩ := profU_bounds hr hD₀ hDr
  have hle := collarScaleProf_monotoneOn hr hD₀ hDr ⟨by linarith, (h23.trans (profU_bounds hr hD₀ hDr).2.2.1).le⟩
    ⟨by linarith, hu1⟩ hu
  exact lt_of_lt_of_le hrat ((collarScaleProf_ge_ratio hr hD₀ hDr h23.le).trans hle)

theorem contDiff_collarHeightProf : ContDiff ℝ ∞ (collarHeightProf r D₀) :=
  (contDiff_collarScaleProf hr hD₀ hDr).mul (contDiff_const.sub (contDiff_collarDepthProf hr hD₀ hDr))

theorem collarHeightProf_zero : collarHeightProf r D₀ 0 = 0 := by
  unfold collarHeightProf; rw [collarScaleProf_zero hr hD₀ hDr, zero_mul]

theorem collarHeightProf_one : collarHeightProf r D₀ 1 = normalRadius := by
  obtain ⟨_, _, h31, _⟩ := profU_bounds hr hD₀ hDr
  unfold collarHeightProf
  rw [collarScaleProf_eq_one hr hD₀ hDr h31.le, collarDepthProf_one, sub_zero, one_mul]

theorem deriv_collarHeightProf_pos {u : ℝ} (hDsmall : 2 * D₀ < normalRadius)
    (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 < deriv (collarHeightProf r D₀) u := by
  obtain ⟨_, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  have hdS := hasDerivAt_collarScaleProf hr hD₀ hDr u
  have hdD := hasDerivAt_collarDepthProf hr hD₀ hDr u
  have hdH : HasDerivAt (collarHeightProf r D₀)
      (deriv (collarScaleProf r D₀) u * (normalRadius - collarDepthProf r D₀ u) +
        collarScaleProf r D₀ u * collarDepthIntegrand r D₀ u) u := by
    unfold collarHeightProf; rw [hdS.deriv]
    exact (hdS.mul (hdD.const_sub normalRadius)).congr_deriv (by ring)
  rw [hdH.deriv]
  have hND : 0 < normalRadius - collarDepthProf r D₀ u := by
    linarith [(collarDepthProf_bounds hr hD₀ hDr hu1).2]
  have hs0 : 0 < collarScaleProf r D₀ u := collarScaleProf_pos hr hD₀ hDr hu0 hu1
  have hdS0 : 0 ≤ deriv (collarScaleProf r D₀) u := deriv_collarScaleProf_nonneg hr hD₀ hDr hu1
  have hI0 : 0 ≤ collarDepthIntegrand r D₀ u := collarDepthIntegrand_nonneg hr D₀ u
  rcases lt_or_ge u (profU3 r D₀) with h | h
  · have hpos := deriv_collarScaleProf_pos hr hD₀ hDr h; nlinarith
  · have hpos := collarDepthIntegrand_pos hr hD₀ hDr (lt_of_lt_of_le h23 h); nlinarith

theorem collarHeightProf_strictMonoOn (hDsmall : 2 * D₀ < normalRadius) :
    StrictMonoOn (collarHeightProf r D₀) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (contDiff_collarHeightProf hr hD₀ hDr).continuous.continuousOn
    fun u hu => by rw [interior_Icc] at hu; exact deriv_collarHeightProf_pos hr hD₀ hDr hDsmall hu.1 hu.2.le

theorem collarHeightProf_bounds (hDsmall : 2 * D₀ < normalRadius) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < collarHeightProf r D₀ u ∧ collarHeightProf r D₀ u < normalRadius := by
  have hm := collarHeightProf_strictMonoOn hr hD₀ hDr hDsmall
  refine ⟨?_, ?_⟩
  · rw [← collarHeightProf_zero hr hD₀ hDr]; exact hm ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu1.le⟩ hu0
  · rw [← collarHeightProf_one hr hD₀ hDr]; exact hm ⟨hu0.le, hu1.le⟩ ⟨zero_le_one, le_rfl⟩ hu1

theorem s1Prof_bounds {u τ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    collarScaleProf r D₀ u ≤ s1Prof r D₀ u τ ∧ s1Prof r D₀ u τ ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := collarScaleProf_bounds hr hD₀ hDr hu0 hu1
  obtain ⟨hc0, hc1⟩ := chi1_bounds τ
  unfold s1Prof; exact ⟨by nlinarith, by nlinarith⟩

theorem s2Prof_bounds {u τ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    collarScaleProf r D₀ u ≤ s2Prof r D₀ u τ ∧ s2Prof r D₀ u τ ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := collarScaleProf_bounds hr hD₀ hDr hu0 hu1
  obtain ⟨hc0, hc1⟩ := chi2_bounds τ
  unfold s2Prof; exact ⟨by nlinarith, by nlinarith⟩

end ScaleProfile
end Poincare4D.A9Y
