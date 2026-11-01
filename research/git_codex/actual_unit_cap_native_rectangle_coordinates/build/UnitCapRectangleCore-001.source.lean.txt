import UnitCapRectangleTopology
import UnitCapRectangleBottomCompatibility
import UnitCapRectangleSides
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleCoordinates

theorem unitCapRectangleChosenTarget_holds : unitCapRectangleChosenTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m caller L Sec
  exact ⟨{
    A := rectA L
    A_actual := rectA_actual L
    A_inverse_actual := rectA_inverse_actual L
    Q := rectQ L
    Q_mk := rectQ_mk L
    Q_symm := rectQ_symm L
    inverse_joint := rectQ_inverse_joint L
    forward_sections := rectQ_forward_sections L
    A_bottom_compat := rectA_bottom_compat L Sec
    Q_bottom_compat := rectQ_bottom_compat L Sec
    prescribed_bottom := rect_prescribed_bottom L Sec
    side_outside := side_outside L
    side_germ := side_germ L
    side_value := side_value L
    side_model_germ := side_model_germ m
    side_model_reading := side_model_reading m }⟩
end Poincare4D.ActualUnitCapNativeRectangleCoordinates
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleChosenTarget_holds
