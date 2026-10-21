import ActualDETSphereConsumer

set_option autoImplicit false

namespace Poincare4D.ActualDETLevelComponent

/-- The raw target is consumed at its exact original type. -/
theorem rawDETComponentConsumer : actualDETComponentTarget :=
  actualDETComponentTarget_holds

end Poincare4D.ActualDETLevelComponent

set_option pp.universes true in
#check @Poincare4D.ActualDETLevelComponent.actual_component_environment
set_option pp.universes true in
#check @Poincare4D.ActualDETLevelComponent.original_indexTwo_belt_component
set_option pp.universes true in
#check @Poincare4D.ActualDETLevelComponent.original_indexThree_attaching_component
#print axioms Poincare4D.ActualDETLevelComponent.rawDETComponentConsumer
