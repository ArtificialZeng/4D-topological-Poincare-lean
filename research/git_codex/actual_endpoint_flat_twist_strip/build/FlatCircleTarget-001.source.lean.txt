import EndpointFlatMain
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip ActualIntegerFramingObstruction

def circleValue (z : Circle) : ℂ := ((z:ℂ).re : ℂ)+Complex.I*((z:ℂ).im^2/2 : ℝ)
def positiveI : Punctured := ⟨Complex.I,Complex.I_ne_zero⟩
/-- Optional exact circle descent of the computed bottom class, with explicit contraction. -/
def circleNullTarget : Prop := ∃ c : C(Circle,Punctured),
  (∀ z, (c z).val=circleValue z) ∧
  (∀ u, (c (circleParameter (flatTime u : Turns))).val=
    ((bottomClass u).1 : ℂ)+Complex.I*((bottomClass u).2 : ℂ)) ∧
  ∃ H : c.Homotopy (ContinuousMap.const Circle positiveI),
    (∀ (t : unitInterval) (z : Circle), (H (t,z)).val=
      (((1-(t:ℝ))*(z:ℂ).re : ℝ):ℂ)+Complex.I*(((1-(t:ℝ))*(z:ℂ).im^2/2+(t:ℝ) : ℝ):ℂ)) ∧
    integerWinding c=0
end Poincare4D.EndpointFlatTwistStrip
