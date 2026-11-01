import UnitCircleRatioEll
import UnitCircleAngularTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCircleRatioTrace
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitSourceComplementRetraction ActualUnitCapNativeBottomCoordinates
open ActualUnitCircleAngularClock

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

theorem actual_ratio_cover_path (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (Clock : UnitCircleAngularClockData L) (t : Arc) :
    actualRatio M Dold L Sec Match
      (bottomTheta L 0 * circleParameter ((t : ℝ) : Turns))=
      ratioEll M Dold L Sec Match
        (Set.projIcc 0 1 zero_le_one ((2*Real.pi/L.P.epsilon)*(t : ℝ))) := by
  change actualRatio M Dold L Sec Match (angularClock L t)=
    ratioEll M Dold L Sec Match (Set.projIcc 0 1 zero_le_one (clockRate L*(t : ℝ)))
  by_cases ht : clockRate L*(t : ℝ)≤1
  · rw [Clock.early t ht]
    rfl
  · have hlate : 1≤clockRate L*(t : ℝ) := le_of_lt (lt_of_not_ge ht)
    have hout : (angularClock L t : ℂ)∉L.sourceChart '' patchInterior := by
      intro h
      exact Clock.late t hlate ((circle_source_iff L (angularClock L t)).mp h)
    rw [circle_outside_ratio M Dold L Sec Match (angularClock L t) hout,
      Set.projIcc_of_right_le zero_le_one hlate]
    exact (ratioEll_one M Dold L Sec Match).symm

theorem unitCircleRatioData_of_clock (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (Clock : UnitCircleAngularClockData L) : Nonempty (UnitCircleRatioData M Dold L Sec Match) := by
  exact ⟨{
    ell := ratioEll M Dold L Sec Match
    ell_value := ratioEll_value M Dold L Sec Match
    ell_zero := ratioEll_zero M Dold L Sec Match
    ell_one := ratioEll_one M Dold L Sec Match
    outside_loops := circle_outside_loops M Dold L Sec Match
    outside_ratio := circle_outside_ratio M Dold L Sec Match
    source_iff := circle_source_iff L
    source_unique := circle_source_unique L
    cover_path := actual_ratio_cover_path M Dold L Sec Match Clock }⟩

end Poincare4D.ActualUnitCapCircleRatioTrace
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.unitCircleRatioData_of_clock
