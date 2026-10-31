import ProtectedMarkedWholeCutCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedMarkedWholeCut
open ActualSameGProtectedAmbientCollar

/-- Both actual protection and actual uniform inverse control are supplied.
The old whole-cut callback is discharged by the original-only consumer. -/
theorem protectedMarkedWholeCutTarget_holds : protectedMarkedWholeCutTarget := by
  intro X _ _ _ _ cap g C P G hfree c β a S R U Dov n κ sign hSupply
  obtain ⟨B⟩ := protectedAmbientCollarTarget_holds X cap g C P G hfree c β a S R U Dov
  exact ⟨B,protectedMarkedWholeCutFactoryTarget_holds X cap g C P G c β a S R U
    Dov B n κ sign hSupply⟩

end Poincare4D.ActualProtectedMarkedWholeCut
#print axioms Poincare4D.ActualProtectedMarkedWholeCut.protectedMarkedWholeCutTarget_holds
