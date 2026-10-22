import CanonicalMarkedClosedTarget
import ActualOriginalLensRooms
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalMarkedFiniteComparison
/-- The actual proved original room producer discharges the last named geometry input. -/
theorem canonicalMarkedFiniteClosedTarget_holds : canonicalMarkedFiniteClosedTarget := by
  exact canonicalMarkedFiniteTarget_holds
    ActualOriginalLensRoundRooms.originalLensRoundRoomsTarget_holds
#print axioms canonicalMarkedFiniteClosedTarget_holds
end Poincare4D.ActualCanonicalMarkedFiniteComparison
