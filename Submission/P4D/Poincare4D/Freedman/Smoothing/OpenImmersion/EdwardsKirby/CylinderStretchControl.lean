import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderStretch
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section

/-! Quantitative control of the actual Edwards--Kirby PL stretch.
The global Lipschitz constant is one, including both break points. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization.CylinderStretch

private theorem omega0_eq_max_min (t : ℝ) :
    omega0 t = max t (min (t + 8) ((t + 112) / 25)) := by
  by_cases h0 : t ≤ a0
  · have hm : t + 8 ≤ (t + 112) / 25 := by dsimp [a0] at h0; linarith
    rw [omega0_low h0, min_eq_left hm, max_eq_right (by linarith)]
  · by_cases h1 : t ≤ b1
    · have hm : (t + 112) / 25 ≤ t + 8 := by dsimp [a0] at h0; linarith
      have ht : t ≤ (t + 112) / 25 := by dsimp [b1] at h1; linarith
      rw [omega0_middle (le_of_not_ge h0) h1, min_eq_right hm, max_eq_right ht]
    · have ht : (t + 112) / 25 ≤ t := by dsimp [b1] at h1; linarith
      rw [omega0_high (le_of_not_ge h1), max_eq_left ((min_le_right _ _).trans ht)]

/-- The actual piecewise-linear stretch does not increase distance. -/
theorem lipschitzWith_omega0 : LipschitzWith 1 (omega0 : ℝ → ℝ) := by
  have hl : LipschitzWith 1 (fun t : ℝ => t + 8) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show s + 8 - (t + 8) = s - t by ring]
  have hm : LipschitzWith 1 (fun t : ℝ => (t + 112) / 25) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show (s + 112) / 25 - (t + 112) / 25 = (s - t) / 25 by ring, abs_div]
    norm_num
    linarith [abs_nonneg (s - t)]
  have h : LipschitzWith 1 (fun t : ℝ => max t (min (t + 8) ((t + 112) / 25))) := by
    simpa using LipschitzWith.id.max (hl.min hm)
  have heq : (fun t : ℝ => max t (min (t + 8) ((t + 112) / 25))) =
      (omega0 : ℝ → ℝ) := funext (fun t => (omega0_eq_max_min t).symm)
  rwa [heq] at h

theorem omega0_abs_sub_le (s t : ℝ) : |omega0 s - omega0 t| ≤ |s - t| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    lipschitzWith_omega0.dist_le_mul s t

end EdwardsKirbyPeriodization.CylinderStretch
