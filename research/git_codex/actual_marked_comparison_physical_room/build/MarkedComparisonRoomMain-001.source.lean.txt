import MarkedComparisonRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedComparisonPhysicalRoom

theorem markedComparisonRoomTarget_holds : markedComparisonRoomTarget := by
  intro X _ _ _ _ cap P G c β M hsource
  exact markedComparisonRoom_exists cap P G c β M hsource

end Poincare4D.ActualMarkedComparisonPhysicalRoom
#print axioms Poincare4D.ActualMarkedComparisonPhysicalRoom.markedComparisonRoomTarget_holds
