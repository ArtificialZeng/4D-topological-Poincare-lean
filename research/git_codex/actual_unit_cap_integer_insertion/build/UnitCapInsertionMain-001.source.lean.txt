import UnitCapInsertionCore
import UnitPolarTwistMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapIntegerInsertion
/-- Actual physical integer patch plus actual scaled source inverse gives a
real global smooth unit-cap paste, full disk immersion and unchanged circle.
The physical geometry supplier is genuinely supplied here, not assumed. -/
theorem unitCapIntegerInsertionTarget_holds : unitCapIntegerInsertionTarget :=
  unitCapIntegerInsertion_of_physical ActualUnitPolarTwistPatch.actual_unit_polar_twist_patch
end Poincare4D.ActualUnitCapIntegerInsertion
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.unitCapIntegerInsertionTarget_holds
