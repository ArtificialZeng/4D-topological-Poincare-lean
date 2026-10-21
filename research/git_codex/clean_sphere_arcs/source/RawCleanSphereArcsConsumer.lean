import NativeCleanSphereArcsConsumer

set_option autoImplicit false
namespace Poincare4D.CleanSphereArcs
universe u

theorem sphereArcRawConsumer : sphereFiniteAvoidanceTarget :=
  sphereFiniteAvoidanceTarget_holds

/-- The exact assigned raw Target, without any clean-arc input. -/
theorem cleanSphereArcsRawConsumer : cleanSphereSheetArcsTarget.{u} :=
  cleanSphereSheetArcsTarget_holds

end Poincare4D.CleanSphereArcs

#print Poincare4D.CleanSphereArcs.cleanSphereSheetArcsTarget
#print Poincare4D.CleanSphereArcs.SphereSheetArcConclusion
set_option pp.universes true in
#check @Poincare4D.CleanSphereArcs.native_clean_sphere_whitney_core
#print axioms Poincare4D.CleanSphereArcs.cleanSphereArcsRawConsumer
