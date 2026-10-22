import TwoRadiusFinal
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoRadiusRadial
/-- Strengthening needed to glue the actual radial map to the exterior pointwise. -/
def twoRadiusBoundaryTarget : Prop :=
  ∀ (b a B A : ℝ), 0 < b → b < a → 0 < B → B < A →
    ∃ ψ : ℂ ≃ₜ ℂ,
      ψ 0 = 0 ∧
      ψ '' Metric.closedBall 0 b = Metric.closedBall 0 B ∧
      ψ '' Metric.closedBall 0 a = Metric.closedBall 0 A ∧
      (∀ z : ℂ, ψ (star z) = star (ψ z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ b → ψ z = (B / b) • z) ∧
      (∀ z : ℂ, ‖z‖ = a → ψ z = (A / a) • z)
end Poincare4D.TwoRadiusRadial
