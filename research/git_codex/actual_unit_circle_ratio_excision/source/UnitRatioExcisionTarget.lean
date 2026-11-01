import UnitCircleRatioTarget
import BoundaryTrace
import IntervalArgumentCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCircleRatioExcision
open Set Function Filter Metric Topology Bundle unitInterval
open scoped Manifold ContDiff Classical
open ActualIntegerFramingObstruction RectangleRadialExcision
open ActualOriginalBoundaryRatioExcision

/-- Positive original unit-circle source traversal and positive rectangle lower
traversal have the SAME argument displacement, not the old lens opposite sign. -/
def unitCircleScalarRatioExcisionTarget : Prop :=
  ∀ (tau : ℝ),0<tau → tau<1 →
  ∀ (b : Circle ≃ₜ frontier rectangle),
    (∀ z,(b z).val=boundaryPoint tau z) →
  ∀ (ell : C(I,Punctured)) (rho : C(frontier rectangle,Punctured))
    (c : C(Circle,Punctured)) (start : Circle) (k : ℝ),1≤k →
    ell 0=oneP → ell 1=oneP →
    (∀ q : frontier rectangle,∀ hq : q.val.re∈Icc (0 : ℝ) 1,
      q.val.im=0 → rho q=ell ⟨q.val.re,hq⟩) →
    (∀ q : frontier rectangle,q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 → rho q=oneP) →
    (∀ t : I,c (start*circleParameter ((t : ℝ) : Turns))=
      ell (projIcc 0 1 zero_le_one (k*(t : ℝ)))) →
    integerWinding c=integerWinding (rho.comp ⟨b,b.continuous⟩)

open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitCapNativeBottomCoordinates ActualUnitCapCircleRatioTrace

/-- The SAME actual old/current loop quotient; ell/whole positive clock are
constructed by the true root factory. Geometric rho traces stay explicit. -/
def unitCircleRatioExcisionChosenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (tau : ℝ),0<tau → tau<1 →
    ∀ (b : Circle ≃ₜ frontier rectangle),
      (∀ z,(b z).val=boundaryPoint tau z) →
    ∀ (rho : C(frontier rectangle,Punctured)),
      (∀ q : frontier rectangle,∀ hq : q.val.re∈Icc (0 : ℝ) 1,
        q.val.im=0 → rho q=actualRatio M Dold L Sec Match (bottomTheta L ⟨q.val.re,hq⟩)) →
      (∀ q : frontier rectangle,q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 → rho q=oneP) →
      integerWinding (ActualLoopRatioWinding.loopQuotient Match.integer.loop Dold.loop)=
        integerWinding (rho.comp ⟨b,b.continuous⟩)
end Poincare4D.ActualUnitCircleRatioExcision
#print axioms Poincare4D.ActualUnitCircleRatioExcision.unitCircleScalarRatioExcisionTarget
#print axioms Poincare4D.ActualUnitCircleRatioExcision.unitCircleRatioExcisionChosenTarget
