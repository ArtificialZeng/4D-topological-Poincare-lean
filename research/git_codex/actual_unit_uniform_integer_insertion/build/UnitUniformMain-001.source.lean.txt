import UnitUniformGlobalCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitUniformIntegerInsertion
/-- The actual physical scale is fixed before every integer frequency. -/
theorem actual_unit_uniform_physical : unitUniformPhysicalTarget := unitUniformPhysicalTarget_holds
/-- Entire genuine global cap family with SAME E/D/b/epsilon before all m. -/
theorem actual_unit_uniform_insertion : unitUniformInsertionTarget :=
  unitUniformInsertion_of_physical actual_unit_uniform_physical
end Poincare4D.ActualUnitUniformIntegerInsertion
#print axioms Poincare4D.ActualUnitUniformIntegerInsertion.actual_unit_uniform_physical
#print axioms Poincare4D.ActualUnitUniformIntegerInsertion.actual_unit_uniform_insertion
