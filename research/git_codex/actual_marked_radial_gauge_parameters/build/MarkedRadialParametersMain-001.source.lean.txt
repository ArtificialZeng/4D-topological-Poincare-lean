import MarkedRadialParametersCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedRadialGaugeParameters
open Set Function Metric Topology
open ActualSameGMarkedRadialGauge

theorem markedRadialParametersTarget_holds : markedRadialParametersTarget := by
  intro X _ _ _ _ cap g C P G c beta a S R U Dov
  obtain ⟨base⟩ := markedGaugeBaseTarget_holds X cap g C P G c beta a S R U Dov
  obtain ⟨m,M,hm,_h_mM,hBound,hNorm⟩ :=
    normalGaugeBoundsTarget_holds X cap g C P G c beta a S R U Dov
  exact ⟨{
    base := base
    lower := min 1 m
    upper := max 1 M
    lower_pos := lt_min zero_lt_one hm
    lower_le_one := min_le_left _ _
    one_le_upper := le_max_left _ _
    ordered := (min_le_left _ _).trans (le_max_left _ _)
    joint_scale := actual_scale_continuous Dov base hNorm
    bounds := actual_scale_bounds Dov base m M hBound
    initial := actual_scale_initial Dov base
    outside_support := actual_scale_outside Dov base
    on_circle := actual_scale_circle Dov base
    clipped_on_unit := clippedTime_on_unit
  }⟩

end Poincare4D.ActualMarkedRadialGaugeParameters
#print axioms Poincare4D.ActualMarkedRadialGaugeParameters.markedRadialParametersTarget_holds
