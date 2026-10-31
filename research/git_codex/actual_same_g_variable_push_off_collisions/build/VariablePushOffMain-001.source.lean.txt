import VariablePushOffCount

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffCollisions
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGPushOffCells

theorem variablePushOffCollisionsFromDataTarget_holds : variablePushOffCollisionsFromDataTarget := by
  intro X _ _ _ _ cap S P G D h δ A
  exact ⟨{
    collision_iff := variable_collision_iff A
    source_exact := variable_source_exact A
    source_disjoint := variable_source_disjoint A
    zero_cap_injective := zero_cap_injective A
    physical_exact := variable_physical_exact A
    physical_disjoint := variable_physical_disjoint A
    source_finite := variable_source_finite A
    physical_finite := variable_physical_finite A
    source_count := variable_source_count A
    physical_count := variable_physical_count A }⟩

/-- The real global packet is supplied internally, while the primitive field
constraints remain explicit. This does not assert that an original whole
field with prescribed Gamma boundary data has already been constructed. -/
theorem sameGVariablePushOffCollisionsTarget_holds : sameGVariablePushOffCollisionsTarget := by
  intro X _ _ _ _ cap S hS P G
  obtain ⟨D⟩ := sameGGlobalPushOffTarget_holds X cap S hS P G
  exact ⟨D,variablePushOffCollisionsFromDataTarget_holds X cap S P G D⟩

end Poincare4D.ActualSameGVariablePushOffCollisions
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variablePushOffCollisionsFromDataTarget_holds
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.sameGVariablePushOffCollisionsTarget_holds
