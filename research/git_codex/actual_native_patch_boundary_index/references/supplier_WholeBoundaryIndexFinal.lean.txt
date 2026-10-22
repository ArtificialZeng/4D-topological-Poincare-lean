import WholeBoundaryIndexCore
import RectangleGaugeCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualTwistWholeBoundaryIndex
open RectangleExcisionTakeover RectangleRadialExcision

/-- The DS210 frozen grammar puts the implication inside the iff. At a
nonnegative radius this is exactly the scalar input of radial excision. -/
theorem scalarInput_produced (τ : ℝ) (h0 : 0 < τ) (h1 : τ < 1) : ScalarInput τ := by
  obtain ⟨hp,hc,hr⟩ := rectangleGaugeTarget_holds τ h0 h1
  refine ⟨hp,hc,?_⟩
  intro z s hs
  exact ⟨fun hm => (hr z s).mp (fun _ => hm),fun hm => (hr z s).mpr hm hs⟩

/-- No unproved input: both actual derivative-quotient frontier indices, with
one literal radial parametrization of the complete original rectangle. -/
theorem twistWholeBoundaryIndexTarget_holds : twistWholeBoundaryIndexTarget :=
  conditionalWholeBoundaryIndexTarget_holds scalarInput_produced

#print axioms scalarInput_produced
#print axioms twistWholeBoundaryIndexTarget_holds
end Poincare4D.ActualTwistWholeBoundaryIndex
