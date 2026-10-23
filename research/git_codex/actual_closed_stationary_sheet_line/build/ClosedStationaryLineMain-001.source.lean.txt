import ClosedStationaryLineEndpoints

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualClosedStationarySheetLine
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar SameRichCollarGenericDisk ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Frozen original target. Interior points use the existing actual rich
geometry; each endpoint uses its newly proved actual corner calculation. -/
theorem closedStationarySheetLineTarget_holds : closedStationarySheetLineTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W hRich t ht
  by_cases ht0 : t = 0
  · subst t
    exact zero_stationary_sheet_line W
  by_cases ht1 : t = 1
  · subst t
    exact one_stationary_sheet_line W
  have hi : t ∈ Ioo (0:ℝ) 1 := by
    constructor <;> (first | exact lt_of_le_of_ne ht.1 (Ne.symm ht0) | exact lt_of_le_of_ne ht.2 ht1)
  exact (hRich.2.2.2 t hi).1

end Poincare4D.ActualClosedStationarySheetLine
#print axioms Poincare4D.ActualClosedStationarySheetLine.closedStationarySheetLineTarget_holds
