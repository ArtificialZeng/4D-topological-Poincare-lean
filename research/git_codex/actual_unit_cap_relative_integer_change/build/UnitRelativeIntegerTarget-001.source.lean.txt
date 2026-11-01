import UnitRectangleIndexMain
import UnitRectangleRatioTarget
import UnitRatioExcisionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapRelativeIntegerChange
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitSourceComplementRetraction ActualUnitCapNativeBottomCoordinates
open ActualUnitCapCommonOrientation ActualUnitCapNativeRectangleCoordinates
open ActualUnitCapNativeRectangleIndex ActualUnitCapNativeRectangleRatio

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {caller : ℝ}

/-- The same actual family, not newly chosen favourable normal coordinates.
The common orientation may be negative. Repair is for the literal chart
first-column section; no independent Whitney identification is asserted. -/
structure UnitRelativeIntegerData (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (F : UnitCommonOrientationFamilyData Dold.coordinates E caller) where
  winding_change : ∀ m : ℤ,integerWinding ((F.Match m).integer.loop)=
    integerWinding Dold.loop-F.common.s*m
  actual_integer_change : ∀ m : ℤ,(F.Match m).integer.winding.value=
    Dold.winding.value-F.common.s*m
  all_integer_values : ∀ n : ℤ,∃ m : ℤ,(F.Match m).integer.winding.value=n
  repair_integer_zero : (F.Match (F.common.s*Dold.winding.value)).integer.winding.value=0
  repaired_section : HasNonzeroExtension (F.Sec (F.common.s*Dold.winding.value)).sigma

def unitRelativeIntegerFamilyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (F : UnitCommonOrientationFamilyData Dold.coordinates E caller),
    Nonempty (UnitRelativeIntegerData M Dold F)

/-- Primitive old-cap feeds only. The modified family, relative integer
change and extension of the SAME prescribed new section are outputs. -/
def unitPrescribedSectionRepairTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈disk,Injective (mfderiv IPlane JFour cap z))
    (_oldHint : ∀ z∈disk,JFour.IsInteriorPoint (cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (_hU : ∀ x∈U,JFour.IsInteriorPoint x)
    (E : PolarRoom cap c theta0 beta a U) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma),
    0<caller → 0<a →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    (∀ u : Circle,((u : ℂ),beta)∈c.source) →
    ∃ F : UnitCommonOrientationFamilyData Dold.coordinates E caller,
      Nonempty (UnitRelativeIntegerData M Dold F)

end Poincare4D.ActualUnitCapRelativeIntegerChange
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.unitRelativeIntegerFamilyTarget
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.unitPrescribedSectionRepairTarget
