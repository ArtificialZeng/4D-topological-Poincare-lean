import TwoRadiusCore
import RadialThreshold
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoRadiusRadial

/-- The genuine two-radius plane homeomorphism, with no homeomorphism producer input. -/
theorem twoRadiusRadialTarget_holds : twoRadiusRadialTarget :=
  twoRadiusRadial_of_threshold Poincare4D.RadialThreshold.radialThresholdTarget_holds

theorem twoRadiusRadial_expanded :
    ∀ (b a B A : ℝ), 0 < b → b < a → 0 < B → B < A →
    ∃ ψ : ℂ ≃ₜ ℂ,
      ψ 0 = 0 ∧
      ψ '' Metric.closedBall 0 b = Metric.closedBall 0 B ∧
      ψ '' Metric.closedBall 0 a = Metric.closedBall 0 A ∧
      (∀ z : ℂ, ψ (star z) = star (ψ z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ b → ψ z = (B / b) • z) :=
  twoRadiusRadialTarget_holds

/-- Exact radial supplier for the SAME original compact normal radius r/2 and cut radius a. -/
theorem exists_original_plumbing_radial (r a : ℝ) (hr : 0 < r) (hra : r / 2 < a) :
    ∃ ψ : ℂ ≃ₜ ℂ,
      ψ 0 = 0 ∧
      ψ '' Metric.closedBall 0 a = Metric.closedBall 0 (1 / 4 : ℝ) ∧
      ψ '' Metric.closedBall 0 (r / 2) = Metric.closedBall 0 (1 / 8 : ℝ) ∧
      (∀ z : ℂ, ψ (star z) = star (ψ z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ r / 2 → ψ z = ((1 / 8 : ℝ) / (r / 2)) • z) := by
  obtain ⟨ψ,h0,hb,ha,hc,hl⟩ :=
    twoRadiusRadialTarget_holds (r/2) a (1/8) (1/4) (by linarith) hra (by norm_num) (by norm_num)
  exact ⟨ψ,h0,ha,hb,hc,hl⟩

end Poincare4D.TwoRadiusRadial
