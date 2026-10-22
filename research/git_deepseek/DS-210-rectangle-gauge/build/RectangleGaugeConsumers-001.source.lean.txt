import RectangleGaugeCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical
namespace Poincare4D.RectangleRadialExcision

theorem rectangleGaugeTarget_expanded :
  ∀ (τ : ℝ), 0 < τ → τ < 1 →
    (∀ z : Circle, 0 < gauge τ z) ∧
    Continuous (radius τ) ∧
    (∀ (z : Circle) (s : ℝ), 0 ≤ s →
      center τ + (s : ℂ) * (z : ℂ) ∈ rectangle ↔ s * gauge τ z ≤ 1) :=
  rectangleGaugeTarget_holds

#print axioms rectangleGaugeTarget_expanded
end Poincare4D.RectangleRadialExcision
