import SameGMarkedCoordinateCore
import MarkedRadialParametersMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGMarkedRadialGauge

/-- All bump/phase/positive-bound and actual shell inputs are supplied. -/
theorem markedCoordinateRadialGaugeTarget_holds : markedCoordinateRadialGaugeTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov
  obtain ⟨Q⟩ := ActualMarkedRadialGaugeParameters.markedRadialParametersTarget_holds
    X cap g C P G c β a S R U Dov
  exact markedCoordinateRadialGauge_of_parameters Dov Q

end Poincare4D.ActualSameGMarkedRadialGauge
#print axioms Poincare4D.ActualSameGMarkedRadialGauge.markedCoordinateRadialGaugeTarget_holds
