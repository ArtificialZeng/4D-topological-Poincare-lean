import SourcePowerCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualWindingSourcePower
open ActualIntegerFramingObstruction
/-- Raw all-integer source covering; this is not a geometric twisting producer. -/
theorem raw_integer_power_winding (c : C(Circle,Punctured)) (m : ℤ) :
    integerWinding (c.comp ⟨fun z=>z^m,continuous_zpow m⟩)=m*integerWinding c :=
  sourcePowerTarget_holds c m
#print axioms raw_integer_power_winding
end Poincare4D.ActualWindingSourcePower
