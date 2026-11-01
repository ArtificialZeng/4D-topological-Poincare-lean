import UnitCapRectangleMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleCoordinates
open ActualUnitCapPrescribedSection

theorem actual_unit_cap_rectangle_coordinates : unitCapRectangleInsertionTarget := by
  intro X _ _ _ _ cap hc himm c theta0 beta a U E m caller hcaller ha hcol hsource
  obtain ⟨L,⟨Sec⟩⟩ := actual_unit_cap_prescribed_section X cap hc himm c theta0 beta a U E m caller hcaller ha hcol hsource
  exact ⟨L,Sec,actual_chosen_unit_cap_rectangle_coordinates X cap c theta0 beta a U E m caller L Sec⟩
end Poincare4D.ActualUnitCapNativeRectangleCoordinates
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_unit_cap_rectangle_coordinates
