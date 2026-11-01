import UnitRectangleRatioMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open ActualUnitCapPrescribedSection ActualUnitCapRelativeNormalMatching ActualUnitCapNativeRectangleCoordinates

theorem actual_unit_rectangle_ratio : unitRectangleRatioPrimitiveTarget := by
  intro X _ _ _ _ cap hc himm oldHint c theta0 beta a U hU E m caller M Dold hcaller ha hcol hsource
  obtain ⟨L,⟨Sec⟩⟩ := actual_unit_cap_prescribed_section X cap hc himm c theta0 beta a U E m caller hcaller ha hcol hsource
  obtain ⟨Mat⟩ := actual_unit_cap_relative_normal_matching X cap hc Dold.coordinates oldHint c theta0 beta a U hU E m caller L Sec.sigma
  obtain ⟨R⟩ := actual_chosen_unit_cap_rectangle_coordinates X cap c theta0 beta a U E m caller L Sec
  exact ⟨L,Sec,Mat,R,actual_chosen_unit_rectangle_ratio X cap hc c theta0 beta a U E m caller M Dold L Sec Mat R⟩
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.actual_unit_rectangle_ratio
