import MultifrequencyWindingCore
import ClockWinding
import WindingComposition
import IntegerFrequencyBoundaryMain
import WholeBoundaryIndexFinal
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualIntegerWholeBoundaryIndex
open ActualIntegerFramingObstruction RectangleRadialExcision ActualIntegerFrequencyQuotient
open ActualTwistWholeBoundaryIndex
/-- Same genuine radial boundary for all integers, with actual derivative-quotient values. -/
def integerWholeBoundaryIndexTarget : Prop :=
  ∀ (τ:ℝ), 0<τ → τ<1 →
  ∃ b:Circle ≃ₜ frontier RectangleRadialExcision.rectangle,
    (∀ z,(b z).val=boundaryPoint τ z) ∧
    ∀ m:ℤ, ∃ c:C(Circle,Punctured),
      (∀ z,(c z).val=multiReading m (planeOf (b z).val) ClosedBoundaryTwistPatch.e1) ∧
      integerWinding c= -m
end Poincare4D.ActualIntegerWholeBoundaryIndex
