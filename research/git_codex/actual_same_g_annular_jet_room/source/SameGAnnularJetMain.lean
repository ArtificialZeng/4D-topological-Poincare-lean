import SameGAnnularJetCore
import AnnularJetMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGAnnularJetRoom
open ActualAnnularNormalJetIsotopy

/-- The generic success input is actually supplied; all remaining inputs are
the SAME existing original overlap and retained normalized free-map identity. -/
theorem sameGAnnularJetRoomTarget_holds : sameGAnnularJetRoomTarget :=
  sameGAnnularJetRoom_of_annular annularNormalJetTarget_holds

end Poincare4D.ActualSameGAnnularJetRoom
#print axioms Poincare4D.ActualSameGAnnularJetRoom.sameGAnnularJetRoomTarget_holds
