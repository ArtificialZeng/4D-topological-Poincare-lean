import ActualWhitneyCircleConsumer
import WhitneyCircleResident

set_option autoImplicit false

namespace Poincare4D.ActualWhitneyCircle
universe u

/-- Consume the exact frozen raw target, without adding a success premise. -/
theorem rawWhitneyCircleConsumer : whitneyCircleCoreTarget.{u} :=
  whitneyCircleCoreTarget_holds

end Poincare4D.ActualWhitneyCircle

set_option pp.universes true in
#check @Poincare4D.ActualWhitneyCircle.actual_component_whitney_circle_core
#print Poincare4D.ActualWhitneyCircle.whitneyCircleCoreTarget
#print Poincare4D.ActualWhitneyCircle.whitneyCircleFillingTarget
#print Poincare4D.ActualWhitneyCircle.boundaryFrameExtensionTarget
#print axioms Poincare4D.ActualWhitneyCircle.rawWhitneyCircleConsumer
