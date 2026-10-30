import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Defs

noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoRadiusRadial

/-- One actual plane homeomorphism acts on BOTH plumbing coordinates. -/
def twoRadiusRadialTarget : Prop :=
  ∀ (b a B A : ℝ), 0 < b → b < a → 0 < B → B < A →
    ∃ ψ : ℂ ≃ₜ ℂ,
      ψ 0 = 0 ∧
      ψ '' Metric.closedBall 0 b = Metric.closedBall 0 B ∧
      ψ '' Metric.closedBall 0 a = Metric.closedBall 0 A ∧
      (∀ z : ℂ, ψ (star z) = star (ψ z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ b → ψ z = (B / b) • z)

end Poincare4D.TwoRadiusRadial
