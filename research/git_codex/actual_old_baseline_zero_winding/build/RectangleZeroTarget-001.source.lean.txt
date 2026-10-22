import RectangleBasics
import LoopRatioCore

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Classical

namespace Poincare4D.ActualOldBaselineZeroWinding
open ActualIntegerFramingObstruction ActualLoopRatioWinding

/-- Frozen target: actual extension over the literal complex rectangle removes denominator winding. -/
def rectangleExtensionWindingTarget : Prop :=
  (∀ (A : C(RectangleRadialExcision.rectangle, Punctured))
      (j : C(Circle, RectangleRadialExcision.rectangle)),
    integerWinding (A.comp j) = 0) ∧
  (∀ (A : C(RectangleRadialExcision.rectangle, Punctured))
      (j : C(Circle, RectangleRadialExcision.rectangle))
      (B : C(Circle, Punctured)),
    integerWinding (loopQuotient B (A.comp j)) = integerWinding B)

end Poincare4D.ActualOldBaselineZeroWinding
