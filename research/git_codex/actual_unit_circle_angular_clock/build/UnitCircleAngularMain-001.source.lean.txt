import UnitCircleAngularCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCircleAngularClock
open Set
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion

theorem unitCircleAngularClockTarget_holds : unitCircleAngularClockTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m caller L
  exact ⟨{
    bottom_formula := bottom_formula L
    bottom_zero := bottom_zero L
    bottom_one := bottom_one L
    clock_zero := clock_zero L
    clock_one := clock_one L
    early := clock_early L
    late := clock_late L }⟩

theorem actual_unit_circle_angular_clock : unitCircleAngularClockTarget :=
  unitCircleAngularClockTarget_holds

/-- Literal SAME-L consumer for the full-circle early/late decomposition. -/
theorem actual_unit_circle_angular_clock_literal :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
      (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
      (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
      (L : UnitCapIntegerInsertionData E m caller),Nonempty (UnitCircleAngularClockData L) :=
  actual_unit_circle_angular_clock
end Poincare4D.ActualUnitCircleAngularClock
#print axioms Poincare4D.ActualUnitCircleAngularClock.actual_unit_circle_angular_clock
