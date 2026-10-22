import RetainedCoverage
import RetainedLocalChart
import NativeRetainedCylinderMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedRetainedTorus

/-- Original torus-point retention, with the actual source cylinder supplier
discharged. The raw inputs have no successful source chart or clock premise. -/
theorem originalRetainedTorusTarget_holds : originalRetainedTorusTarget :=
  originalRetainedTorus_from_native_cylinder
    ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds

/-- The same original sphere map on an ENTIRE native smooth cylinder chart,
with every point a local diffeomorphism. This is not merely C0 coverage. -/
theorem originalParametrizedPatchTarget_holds : originalParametrizedPatchTarget :=
  originalParametrizedPatch_from_native_cylinder
    ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds
end Poincare4D.ActualRoundedRetainedTorus
#print axioms Poincare4D.ActualRoundedRetainedTorus.originalRetainedTorusTarget_holds
#print axioms Poincare4D.ActualRoundedRetainedTorus.originalParametrizedPatchTarget_holds
