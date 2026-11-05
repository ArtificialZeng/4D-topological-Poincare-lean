import SameGMixedHitFamily
import MaskedFiniteChartControlMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMaskedFiniteChartControl
/-- Genuine combined import with the existing original masked family. The old
maskedParallel.eq_1 is imported from its original module, never redefined here. -/
theorem actual_old_family_combined_import_check : maskedFiniteChartControlTarget :=
  actual_masked_finite_chart_control
end Poincare4D.ActualMaskedFiniteChartControl
#print axioms Poincare4D.ActualMaskedFiniteChartControl.actual_old_family_combined_import_check
