import UnitRectangleRatioCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio

theorem actual_chosen_unit_rectangle_ratio : unitRectangleRatioChosenTarget := unitRectangleRatioChosenTarget_holds

open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualIntegerFramingObstruction ActualUnitCapRelativeNormalMatching
open ActualUnitCapNativeRectangleCoordinates ActualSmoothNormalTrivialization

/-- Expanded actual SAME old M/Dold and chosen L/Sec/Mat/R contract. -/
theorem chosen_actual_rectangle_ratio_expanded
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Mat : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (R : UnitCapRectangleCoordinatesData L Sec) :
    Nonempty (UnitRectangleRatioData M Dold L Sec Mat R) :=
  actual_chosen_unit_rectangle_ratio X cap hc c theta0 beta a U E m caller M Dold L Sec Mat R
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.actual_chosen_unit_rectangle_ratio
