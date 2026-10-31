import UnitSourcePolarUniform
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitSourcePolarCoordinates
/-- Actual unit-source local inverse with the literal angular parameter and radial clock. -/
theorem actual_unit_source_polar : unitSourcePolarTarget := source_polar_partial
/-- Entire original rectangle, not merely a germ at the bottom centre. -/
theorem actual_unit_source_scaled_fit : unitSourceScaledFitTarget := source_scaled_fit
/-- Independent physical fitting may select any smaller positive scale. -/
theorem actual_unit_source_uniform_fit : unitSourceUniformFitTarget := source_uniform_fit
end Poincare4D.ActualUnitSourcePolarCoordinates
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_polar
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_scaled_fit
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_uniform_fit
