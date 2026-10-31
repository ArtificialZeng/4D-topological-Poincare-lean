import ProtectedAmbientCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGProtectedAmbientCollar

/-- The safe carrier and compact coordinate/ambient families are supplied by
actual producers. No successful protection or closed opposing image is assumed. -/
theorem protectedAmbientCollarTarget_holds : protectedAmbientCollarTarget := by
  intro X _ _ _ _ cap g C P G hfree c β a S R U Dov
  obtain ⟨W⟩ := protectedMarkedCarrierTarget_holds X cap g C P G c β a S R U Dov
  exact protectedAmbientCollar_of_carrier Dov hfree W

end Poincare4D.ActualSameGProtectedAmbientCollar
#print axioms Poincare4D.ActualSameGProtectedAmbientCollar.protectedAmbientCollarTarget_holds
