import SourceReversalCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualSourceLoopReversal
open ActualIntegerFramingObstruction

/-- Literal raw consumer: SOURCE inversion; no target conjugation occurs. -/
theorem sourceReversalTarget_expanded :
  ∀ c : C(Circle,Punctured),
    integerWinding (⟨fun u : Circle => c (u⁻¹),c.continuous.comp continuous_inv⟩ :
      C(Circle,Punctured))= -integerWinding c :=
  sourceReversalTarget_holds

#print axioms sourceReversalTarget_expanded
end Poincare4D.ActualSourceLoopReversal
