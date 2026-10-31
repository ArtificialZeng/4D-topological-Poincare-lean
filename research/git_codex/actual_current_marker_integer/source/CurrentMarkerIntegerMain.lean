import CurrentMarkerIntegerCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurrentMarkerInteger

theorem currentMarkerIntegerTarget_holds : currentMarkerIntegerTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov B W n κ sign aCut rCut haCut Rc Q hr M D K
  exact currentMarkerInteger_of_actual K

end Poincare4D.ActualCurrentMarkerInteger
#print axioms Poincare4D.ActualCurrentMarkerInteger.currentMarkerIntegerTarget_holds
