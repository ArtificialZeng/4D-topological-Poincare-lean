import LoopMultiplication
import ConjugateWinding
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualLoopRatioWinding
open ActualIntegerFramingObstruction ActualWindingTwistAdditivity

/-- Literal NEW/OLD division of the original nonzero complex-valued loops. -/
def loopQuotient (c' c : C(Circle,Punctured)) : C(Circle,Punctured) :=
  ⟨fun u => ⟨(c' u).val/(c u).val,div_ne_zero (c' u).property (c u).property⟩,
    ((continuous_subtype_val.comp c'.continuous).div
      (continuous_subtype_val.comp c.continuous) (fun u => (c u).property)).subtype_mk _⟩

def unitLoop : C(Circle,Punctured) := ContinuousMap.const Circle ⟨1,one_ne_zero⟩

/-- No winding-success premise or new winding definition. The constant clause
must REUSE the existing exact constant-loop theorem, not reprove covering lifts. -/
def loopRatioWindingTarget : Prop :=
  (∀ (c' c : C(Circle,Punctured)) (u : Circle),
    (loopQuotient c' c u).val=(c' u).val/(c u).val) ∧
  (∀ c' c : C(Circle,Punctured),
    integerWinding (loopQuotient c' c)=integerWinding c'-integerWinding c) ∧
  (∀ c : C(Circle,Punctured),loopQuotient c c=unitLoop) ∧
  (∀ a : Punctured,integerWinding (ContinuousMap.const Circle a)=0) ∧
  (∀ (c' c : C(Circle,Punctured)) (u : Circle),
    c' u=c u → (loopQuotient c' c u).val=1)

#print axioms loopRatioWindingTarget
#check @integerWinding_loopProduct
#check @Poincare4D.ActualFramingCoordinateNaturality.integerWinding_const
#check @loopProduct_value
#check @div_mul_cancel₀
#check @ContinuousMap.ext
end Poincare4D.ActualLoopRatioWinding
