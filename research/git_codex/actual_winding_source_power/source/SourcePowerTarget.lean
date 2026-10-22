import WindingTwists
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualWindingSourcePower
open ActualIntegerFramingObstruction

def sourcePower (m : ℤ) : C(Circle,Circle) := ⟨fun z=>z^m,continuous_zpow m⟩
/-- The actual SAME original loop composed with the literal integer power covering. -/
def sourcePowerTarget : Prop := ∀ (c : C(Circle,Punctured)) (m : ℤ),
  integerWinding (c.comp (sourcePower m))=m*integerWinding c
end Poincare4D.ActualWindingSourcePower
