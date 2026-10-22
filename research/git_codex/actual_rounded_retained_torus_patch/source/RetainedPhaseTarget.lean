import RetainedClock

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedRetainedTorus
open Set Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

/-- The actual circle-valued angular parameter, retaining the given rotation. -/
def circleClock (β:Circle) (θ:ℝ→ℝ) (h:ℝ) : Circle := β * Circle.exp (θ h)

/-- A genuine native angular local coordinate. No global angle inverse is
asserted, and the only derivative premise is the actual scalar clock derivative. -/
def nativeCircleClockTarget : Prop :=
  ∀ (β:Circle) (θ:ℝ→ℝ), ContDiff ℝ ∞ θ →
    ContMDiff 𝓘(ℝ,ℝ) circleModel ∞ (circleClock β θ) ∧
    ∀ h:ℝ, deriv θ h ≠ 0 →
      Function.Injective (mfderiv 𝓘(ℝ,ℝ) circleModel (circleClock β θ) h) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) circleModel ∞ (circleClock β θ) h
end Poincare4D.ActualRoundedRetainedTorus
