import UnitCapRectangleCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapNativeRectangleCoordinates
theorem actual_chosen_unit_cap_rectangle_coordinates : unitCapRectangleChosenTarget :=
  unitCapRectangleChosenTarget_holds

open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection

/-- Expanded exact whole-rectangle contract retaining BOTH chosen L and Sec. -/
theorem chosen_L_Sec_rectangle_expanded
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L) :
    Nonempty (UnitCapRectangleCoordinatesData L Sec) :=
  actual_chosen_unit_cap_rectangle_coordinates X cap c theta0 beta a U E m caller L Sec
end Poincare4D.ActualUnitCapNativeRectangleCoordinates
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_chosen_unit_cap_rectangle_coordinates
