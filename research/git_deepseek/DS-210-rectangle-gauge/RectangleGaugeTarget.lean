import RectangleRadialTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical
namespace Poincare4D.RectangleRadialExcision

/-- Only the three scalar gauge clauses. All geometry uses the unchanged DS209 definitions. -/
def rectangleGaugeTarget : Prop :=
  ∀ (τ : ℝ), 0 < τ → τ < 1 →
    (∀ z : Circle, 0 < gauge τ z) ∧
    Continuous (radius τ) ∧
    (∀ (z : Circle) (s : ℝ), 0 ≤ s →
      center τ + (s : ℂ) * (z : ℂ) ∈ rectangle ↔ s * gauge τ z ≤ 1)

#check @rectangleGaugeTarget
#print axioms rectangleGaugeTarget
-- These exact imported elementary APIs are checked with the frozen target.
#check max_le_iff
#check le_max_left
#check le_max_right
#check div_le_iff₀
#check le_div_iff₀
#check mul_le_mul_of_nonneg_left
#check Continuous.max
#check Continuous.inv₀
#check continuous_subtype_val
#check Complex.continuous_re
#check Complex.continuous_im
#check Circle.coe_ne_zero
end Poincare4D.RectangleRadialExcision
