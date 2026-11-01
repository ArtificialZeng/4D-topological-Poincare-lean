import UnitRelativeIntegerMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapRelativeIntegerChange
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitCapCommonOrientation

theorem actual_unit_relative_integer_family_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (F : UnitCommonOrientationFamilyData Dold.coordinates E caller),
    Nonempty (UnitRelativeIntegerData M Dold F) := actual_unit_relative_integer_family

theorem actual_unit_prescribed_section_repair_literal :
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
      Nonempty (UnitRelativeIntegerData M Dold F) := actual_unit_prescribed_section_repair

end Poincare4D.ActualUnitCapRelativeIntegerChange
