import IntegerWholeBoundaryCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualIntegerWholeBoundaryIndex
open ActualIntegerFramingObstruction RectangleRadialExcision ActualIntegerFrequencyQuotient
open ActualTwistWholeBoundaryIndex
/-- Original radial parametrization, actual normal quotient and all integer frequencies. -/
theorem original_integer_whole_boundary_consumer :
  ∀ (τ:ℝ), 0<τ → τ<1 →
  ∃ b:Circle ≃ₜ frontier RectangleRadialExcision.rectangle,
    (∀ z,(b z).val=boundaryPoint τ z) ∧
    ∀ m:ℤ, ∃ c:C(Circle,Punctured),
      (∀ z,(c z).val=multiReading m (planeOf (b z).val) ClosedBoundaryTwistPatch.e1) ∧
      integerWinding c= -m := integerWholeBoundaryIndexTarget_holds
#print axioms original_integer_whole_boundary_consumer
end Poincare4D.ActualIntegerWholeBoundaryIndex
