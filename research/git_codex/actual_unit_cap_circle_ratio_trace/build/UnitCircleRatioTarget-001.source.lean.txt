import UnitNormalMatchingMain
import UnitCapSectionConsumer
import UnitCapBottomTarget
import IntegerTraceTarget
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
abbrev Arc := ActualUnitCapNativeBottomCoordinates.Arc
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}
def actualRatio (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma) :
    C(Circle,Punctured) := ActualLoopRatioWinding.loopQuotient Match.integer.loop Dold.loop

structure UnitCircleRatioData (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma) where
  ell : C(Arc,Punctured)
  ell_value : ∀ u : Arc,ell u=actualRatio M Dold L Sec Match (bottomTheta L u)
  ell_zero : ell 0=⟨1,one_ne_zero⟩
  ell_one : ell 1=⟨1,one_ne_zero⟩
  outside_loops : ∀ theta : Circle,(theta : ℂ)∉L.sourceChart '' patchInterior →
    Match.integer.loop theta=Dold.loop theta
  outside_ratio : ∀ theta : Circle,(theta : ℂ)∉L.sourceChart '' patchInterior →
    actualRatio M Dold L Sec Match theta=⟨1,one_ne_zero⟩
  source_iff : ∀ theta : Circle,(theta : ℂ)∈L.sourceChart '' patchInterior ↔
    ∃ u : Arc,0<(u : ℝ) ∧ (u : ℝ)<1 ∧ bottomTheta L u=theta
  source_unique : ∀ theta : Circle,(theta : ℂ)∈L.sourceChart '' patchInterior →
    ∃! u : Arc,0<(u : ℝ) ∧ (u : ℝ)<1 ∧ bottomTheta L u=theta
  cover_path : ∀ t : Arc,
    actualRatio M Dold L Sec Match
      (bottomTheta L 0 * circleParameter ((t : ℝ) : Turns))=
      ell (Set.projIcc 0 1 zero_le_one ((2*Real.pi/L.P.epsilon)*(t : ℝ)))

/-- Actual old/current framing data and matched new coordinates only; no
successful ratio trace, outside loop equality or winding-zero premise. -/
def unitCircleRatioChosenTarget : Prop :=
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
    Nonempty (UnitCircleRatioData M Dold L Sec Match)
end Poincare4D.ActualUnitCapCircleRatioTrace
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.unitCircleRatioChosenTarget
