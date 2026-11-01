import UnitCapBottomMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates
open ActualUnitCapPrescribedSection

/-- Actual primitive-only insertion+section+native bottom coordinates. -/
theorem actual_unit_cap_bottom_coordinates : unitCapBottomInsertionTarget := by
  intro X _ _ _ _ cap hc himm c theta0 beta a U E m caller hcaller ha hcol hsource
  obtain ⟨L,⟨Sec⟩⟩ := actual_unit_cap_prescribed_section X cap hc himm c theta0 beta a U E m caller hcaller ha hcol hsource
  exact ⟨L,Sec,actual_chosen_unit_cap_bottom_coordinates X cap c theta0 beta a U E m caller L Sec⟩
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_unit_cap_bottom_coordinates
