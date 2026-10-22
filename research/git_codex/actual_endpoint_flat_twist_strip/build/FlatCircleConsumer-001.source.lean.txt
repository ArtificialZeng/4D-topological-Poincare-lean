import FlatCircle
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip ActualIntegerFramingObstruction
/-- Expanded optional target: genuine circle map, actual parameter formula, explicit homotopy, integer zero. -/
theorem circle_raw_consumer : ∃ c : C(Circle,Punctured),
  (∀ z, (c z).val=circleValue z) ∧
  (∀ u, (c (circleParameter (flatTime u : Turns))).val=
    ((bottomClass u).1 : ℂ)+Complex.I*((bottomClass u).2 : ℂ)) ∧
  ∃ H : c.Homotopy (ContinuousMap.const Circle positiveI),
    (∀ (t : unitInterval) (z : Circle), (H (t,z)).val=
      (((1-(t:ℝ))*(z:ℂ).re : ℝ):ℂ)+Complex.I*(((1-(t:ℝ))*(z:ℂ).im^2/2+(t:ℝ) : ℝ):ℂ)) ∧
    integerWinding c=0 := circleNullTarget_holds
end Poincare4D.EndpointFlatTwistStrip
