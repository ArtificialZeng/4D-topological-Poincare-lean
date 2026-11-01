import UnitCommonFamilyCore
import UnitCapBottomMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCommonOrientation
theorem actual_unit_common_orientation_given : unitCommonOrientationGivenTarget :=
  unitCommonOrientationGivenTarget_holds
/-- All common-clock insertion/section/native-bottom/matching data are REAL
outputs; the exact actual bottom supplier is supplied, not a success input. -/
theorem actual_unit_common_orientation_family : unitCommonOrientationFamilyTarget :=
  unitCommonOrientationFamily_of_bottom
    ActualUnitCapNativeBottomCoordinates.actual_chosen_unit_cap_bottom_coordinates
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.actual_unit_common_orientation_given
#print axioms Poincare4D.ActualUnitCapCommonOrientation.actual_unit_common_orientation_family
