import ConjugateWinding
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualSourceLoopReversal
open ActualIntegerFramingObstruction

/-- Reverse the SOURCE circle, leaving every target value unaltered. -/
def sourceReverseLoop (c : C(Circle,Punctured)) : C(Circle,Punctured) :=
  c.comp ⟨fun u : Circle => u⁻¹,continuous_inv⟩

/-- Exact single obligation. This is different from u -> conjugate(c u). -/
def sourceReversalTarget : Prop :=
  ∀ c : C(Circle,Punctured),integerWinding (sourceReverseLoop c)= -integerWinding c

#print axioms sourceReversalTarget
#check @realArgument_independent
#check @realArgument_phase
#check @realArgument_endpoint
#check @circleParameter
#check @AddCircle.homeomorphCircle
#check @AddCircle.coe_sub
#check @AddCircle.coe_add
#check @ContinuousMap.comp
#check @continuous_inv
#check @Poincare4D.ActualFramingCoordinateNaturality.integerWinding_conjugateLoop
end Poincare4D.ActualSourceLoopReversal
