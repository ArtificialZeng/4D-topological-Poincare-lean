import UnitCircleRatioCore
import UnitCircleAngularMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCircleRatioTrace
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitSourceComplementRetraction ActualUnitCapNativeBottomCoordinates

theorem unitCircleRatioChosenTarget_holds : unitCircleRatioChosenTarget := by
  intro X _ _ _ _ cap hc c theta0 beta a U E m caller M Dold L Sec Match
  obtain ⟨Clock⟩ := ActualUnitCircleAngularClock.actual_unit_circle_angular_clock
    X cap c theta0 beta a U E m caller L
  exact unitCircleRatioData_of_clock M Dold L Sec Match Clock

theorem actual_unit_circle_ratio : unitCircleRatioChosenTarget := unitCircleRatioChosenTarget_holds

/-- SAME actual old M/Dold and chosen L/Sec/Match, with the real outside native
loop agreement, source-arc uniqueness and entire positive-circle cover trace. -/
theorem actual_unit_circle_ratio_literal :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
      (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
      (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
      (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
      (M : MarkedBoundaryFrame cap c beta)
      (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
      (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
      (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma),
      Nonempty (UnitCircleRatioData M Dold L Sec Match) := actual_unit_circle_ratio

end Poincare4D.ActualUnitCapCircleRatioTrace
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.actual_unit_circle_ratio
