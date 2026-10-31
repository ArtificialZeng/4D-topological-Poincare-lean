import SameGMarkedCoordinateMain
import MarkedGaugeAmbientMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGMarkedRadialGauge

/-- Actual base localization, norm bounds, continuous scale, coordinate shell
and TOP chart extension are supplied internally on the SAME Dov. -/
theorem sameGMarkedRadialGaugeTarget_holds : sameGMarkedRadialGaugeTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov
  obtain ⟨D⟩ := markedCoordinateRadialGaugeTarget_holds X cap g C P G c β a S R U Dov
  exact ActualMarkedRadialGaugeAmbient.markedGaugeAmbientTarget_holds
    X cap g C P G c β a S R U Dov D

end Poincare4D.ActualSameGMarkedRadialGauge
#print axioms Poincare4D.ActualSameGMarkedRadialGauge.sameGMarkedRadialGaugeTarget_holds
