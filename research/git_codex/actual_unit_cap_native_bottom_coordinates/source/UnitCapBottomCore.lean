import UnitCapBottomInverse
import UnitCapBottomForward
import UnitCapBottomTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates

theorem unitCapBottomChosenTarget_holds : unitCapBottomChosenTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m caller L Sec
  exact ⟨{
    A := actualA L
    A_actual := actualA_actual L
    A_inverse_actual := actualA_inverse_actual L
    Q := actualQ L
    Q_mk := actualQ_mk L
    Q_symm := actualQ_symm L
    prescribed_reading := actualQ_prescribed_reading L Sec
    inverse_joint := actualQ_inverse_joint L
    forward_sections := actualQ_forward_sections L }⟩
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomChosenTarget_holds
