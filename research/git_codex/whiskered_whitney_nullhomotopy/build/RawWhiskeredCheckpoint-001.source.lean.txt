import SimplyConnectedSourceComparison

set_option autoImplicit false
namespace Poincare4D.WhiskeredWhitney
universe u v w
theorem genericWhiskeredRawConsumer : genericWhiskeredSourceTarget.{u,v,w} :=
  genericWhiskeredSourceTarget_holds
end Poincare4D.WhiskeredWhitney

#print Poincare4D.WhiskeredWhitney.SheetWhiskers
#print Poincare4D.WhiskeredWhitney.whiskeredIntersectionLabel
#print Poincare4D.WhiskeredWhitney.genericWhiskeredSourceTarget
#print axioms Poincare4D.WhiskeredWhitney.genericWhiskeredRawConsumer
