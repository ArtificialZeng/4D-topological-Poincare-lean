import B2SUpperModelLift

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace Poincare4D.B2S.UpperProfile

/-- The decreasing cutoff of the reference profile, in the original affine convention. -/
def cut (lo hi t : ℝ) : ℝ := Real.smoothTransition (1 - (t - lo) / (hi - lo))

theorem contDiff_cut (lo hi : ℝ) : ContDiff ℝ ∞ (cut lo hi) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const _))

theorem cut_nonneg (lo hi t : ℝ) : 0 ≤ cut lo hi t := Real.smoothTransition.nonneg _

theorem cut_eq_one {lo hi t : ℝ} (h : lo < hi) (ht : t ≤ lo) : cut lo hi t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have hh : (t - lo) / (hi - lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith)

theorem cut_eq_zero {lo hi t : ℝ} (h : lo < hi) (ht : hi ≤ t) : cut lo hi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have hh : 1 ≤ (t - lo) / (hi - lo) := (le_div_iff₀ (by linarith)).2 (by linarith)
    linarith)

theorem cut_antitone {lo hi : ℝ} (h : lo < hi) : Antitone (cut lo hi) := by
  intro s t hst
  apply Real.smoothTransition.monotone
  have hh : (s - lo) / (hi - lo) ≤ (t - lo) / (hi - lo) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith

def gain (D ρ : ℝ) : ℝ := ρ / Real.sqrt (D - ρ ^ 2) + 1

def profile (D ρ a σ : ℝ) : ℝ :=
  Real.sqrt (D - σ ^ 2) + gain D ρ * (a - σ) * cut (a / 2) a σ

def slope (D a : ℝ) : ℝ := min 1 (a / (2 * Real.sqrt D))

theorem slope_pos {D a : ℝ} (hD : 0 < D) (ha : 0 < a) : 0 < slope D a :=
  lt_min one_pos (div_pos ha (mul_pos (by norm_num) (Real.sqrt_pos.2 hD)))

theorem profile_sqrt_branch {D ρ a σ : ℝ} (ha : 0 < a) (hσ : a ≤ σ) :
    profile D ρ a σ = Real.sqrt (D - σ ^ 2) := by
  rw [profile, cut_eq_zero (by linarith : a / 2 < a) hσ, mul_zero, add_zero]

theorem profile_smooth_at {D ρ a σ : ℝ} (hσ : σ ^ 2 < D) :
    ContDiffAt ℝ ∞ (profile D ρ a) σ := by
  unfold profile
  refine ContDiffAt.add ?_ ?_
  · exact ContDiffAt.sqrt (contDiffAt_const.sub (contDiffAt_id.pow 2)) (sub_pos.2 hσ).ne'
  · exact (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).mul (contDiff_cut _ _).contDiffAt

theorem hasDerivAt_profile {D ρ a σ : ℝ} (hσ : σ ^ 2 < D) :
    HasDerivAt (profile D ρ a)
      (-(σ / Real.sqrt (D - σ ^ 2)) +
        (gain D ρ * (-1) * cut (a / 2) a σ +
          gain D ρ * (a - σ) * deriv (cut (a / 2) a) σ)) σ := by
  have hroot : HasDerivAt (fun t : ℝ => Real.sqrt (D - t ^ 2))
      (-(σ / Real.sqrt (D - σ ^ 2))) σ := by
    have hh : HasDerivAt (fun t : ℝ => D - t ^ 2) (-(2 * σ)) σ := by
      simpa using ((hasDerivAt_id σ).pow 2).const_sub D
    have hs := hh.sqrt (sub_pos.2 hσ).ne'
    refine hs.congr_deriv ?_
    field_simp
  have hprod : HasDerivAt (fun t : ℝ => gain D ρ * (a - t)) (gain D ρ * (-1)) σ :=
    ((hasDerivAt_id σ).const_sub a).const_mul (gain D ρ)
  exact hroot.add (hprod.mul (((contDiff_cut (a / 2) a).differentiable (by simp) σ).hasDerivAt))

theorem profile_deriv_le_neg_slope {D ρ a σ : ℝ}
    (hρ : 0 ≤ ρ) (hρD : ρ ^ 2 < D) (ha : 0 < a) (hleft : -ρ ≤ σ) (hσ : σ ^ 2 < D) :
    deriv (profile D ρ a) σ ≤ -slope D a := by
  have hD : 0 < D := (sq_nonneg ρ).trans_lt hρD
  have hs : 0 < Real.sqrt (D - σ ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hσ)
  have hsr : 0 < Real.sqrt (D - ρ ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hρD)
  have h1 : 1 ≤ gain D ρ := by unfold gain; linarith [div_nonneg hρ hsr.le]
  have hkg : 0 ≤ gain D ρ := zero_le_one.trans h1
  have hlo : a / 2 < a := by linarith
  have hc' := (cut_antitone hlo).deriv_nonpos (x := σ)
  have hc := cut_nonneg (a / 2) a σ
  rw [(hasDerivAt_profile (ρ := ρ) (a := a) hσ).deriv]
  by_cases hsmall : σ ≤ a / 2
  · rw [cut_eq_one hlo hsmall]
    have ht : gain D ρ * (a - σ) * deriv (cut (a / 2) a) σ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hkg (by linarith)) hc'
    have hhead : -(σ / Real.sqrt (D - σ ^ 2)) ≤ ρ / Real.sqrt (D - ρ ^ 2) := by
      by_cases hσ0 : 0 ≤ σ
      · exact (neg_nonpos.mpr (div_nonneg hσ0 hs.le)).trans (div_nonneg hρ hsr.le)
      · have hsq : σ ^ 2 ≤ ρ ^ 2 := by
          have h1 := mul_nonneg (show 0 ≤ ρ + σ by linarith) (show 0 ≤ ρ - σ by linarith)
          nlinarith
        have hroot : Real.sqrt (D - ρ ^ 2) ≤ Real.sqrt (D - σ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        rw [← neg_div]
        exact (div_le_div_of_nonneg_right (by linarith) hs.le).trans
          (div_le_div_of_nonneg_left hρ hsr hroot)
    have hm : slope D a ≤ 1 := min_le_left _ _
    dsimp [gain] at *
    linarith
  · have hhead : a / (2 * Real.sqrt D) ≤ σ / Real.sqrt (D - σ ^ 2) := by
      have hroot : Real.sqrt (D - σ ^ 2) ≤ Real.sqrt D := Real.sqrt_le_sqrt (by linarith [sq_nonneg σ])
      calc
        a / (2 * Real.sqrt D) = (a / 2) / Real.sqrt D := by ring
        _ ≤ (a / 2) / Real.sqrt (D - σ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hs hroot
        _ ≤ σ / Real.sqrt (D - σ ^ 2) := div_le_div_of_nonneg_right (le_of_not_ge hsmall) hs.le
    have hm : slope D a ≤ a / (2 * Real.sqrt D) := min_le_right _ _
    by_cases hlarge : a < σ
    · have hev : cut (a / 2) a =ᶠ[𝓝 σ] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds hlarge] with t ht
        exact cut_eq_zero hlo ht.le
      have hz : deriv (cut (a / 2) a) σ = 0 := by rw [hev.deriv_eq]; simp
      rw [hz, cut_eq_zero hlo hlarge.le]
      linarith
    · have ht : gain D ρ * (a - σ) * deriv (cut (a / 2) a) σ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hkg (sub_nonneg.mpr (le_of_not_gt hlarge))) hc'
      have hneg : 0 ≤ gain D ρ * cut (a / 2) a σ := mul_nonneg hkg hc
      linarith

/-- The square-root branch retains the literal Morse factor of two. -/
theorem profile_calibrates_height {p q ε ρ s : ℝ}
    (hε : 0 < ε) (hs : s ≤ q - ε) :
    profile (2 * (q - p)) ρ (Real.sqrt (2 * ε)) (Real.sqrt (2 * (q - s))) =
      Real.sqrt (2 * (s - p)) := by
  have hq : 0 ≤ 2 * (q - s) := by linarith
  rw [profile_sqrt_branch (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by linarith)),
    Real.sq_sqrt hq]
  congr 1
  ring

end Poincare4D.B2S.UpperProfile
