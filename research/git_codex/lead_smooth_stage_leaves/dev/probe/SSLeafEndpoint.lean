import SmoothStageTargets
noncomputable section
open Complex
namespace Poincare4D.SSLeafPow
example {u : ℂ} (h : |u.arg| = 3 * Real.pi / 4) :
    |(u ^ (2 / 3 : ℂ)).arg| = Real.pi / 2 := by
  have hp := Real.pi_pos
  have hn : u ≠ 0 := by
    intro hz
    simp only [hz, arg_zero, abs_zero] at h
    linarith
  have hb := abs_le.mp (le_of_eq h)
  have hi : (log u * (2 / 3 : ℂ)).im = u.arg * (2 / 3) := by
    simp [mul_im, log_im]
    <;> ring
  have hl : -Real.pi < (log u * (2 / 3 : ℂ)).im := by rw [hi]; linarith [hb.1]
  have hr : (log u * (2 / 3 : ℂ)).im ≤ Real.pi := by rw [hi]; linarith [hb.2]
  have ha : (u ^ (2 / 3 : ℂ)).arg = u.arg * (2 / 3) := by
    rw [cpow_def_of_ne_zero hn, ← log_im, log_exp hl hr, hi]
  rw [ha, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), h]
  ring
end Poincare4D.SSLeafPow
