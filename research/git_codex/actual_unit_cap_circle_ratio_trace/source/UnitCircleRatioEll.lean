import UnitCircleSourceGeometry
import UnitCircleOutside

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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def ratioEll (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma) : C(Arc,Punctured) :=
  (actualRatio M Dold L Sec Match).comp ⟨bottomTheta L,bottomTheta_continuous L⟩

theorem ratioEll_value (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma) (u : Arc) :
    ratioEll M Dold L Sec Match u=actualRatio M Dold L Sec Match (bottomTheta L u) := rfl

theorem ratioEll_zero (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma) :
    ratioEll M Dold L Sec Match 0=⟨1,one_ne_zero⟩ :=
  circle_outside_ratio M Dold L Sec Match (bottomTheta L 0) (bottom_zero_outside L)

theorem ratioEll_one (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma) :
    ratioEll M Dold L Sec Match 1=⟨1,one_ne_zero⟩ :=
  circle_outside_ratio M Dold L Sec Match (bottomTheta L 1) (bottom_one_outside L)

end Poincare4D.ActualUnitCapCircleRatioTrace
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.ratioEll_zero
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.ratioEll_one
