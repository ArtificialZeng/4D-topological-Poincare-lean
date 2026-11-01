import UnitCommonOrientationMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCommonOrientation
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualUnitCapNativeBottomCoordinates ActualUnitCapRelativeNormalMatching
open ActualSmoothNormalTrivialization ActualIntegerFramingObstruction
open ActualUnitSourceComplementRetraction ActualUnitSourcePolarCoordinates
open ActualFramingCoordinateNaturality ActualIntegerFrequencyQuotient

/-- Literal SAME-family consumer, with no requested transition or sign premise. -/
theorem unit_common_orientation_given_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (caller epsilon : ℝ),0<epsilon →
    ∀ (L : ∀ m : ℤ,UnitCapIntegerInsertionData E m caller),
      (∀ m,(L m).P.epsilon=epsilon) →
      ∀ (Sec : ∀ m,UnitCapPrescribedSectionData (L m))
        (Bot : ∀ m,UnitCapBottomCoordinatesData (L m) (Sec m))
        (Match : ∀ m,UnitCapRelativeNormalMatchingData C0 (L m) (Sec m).sigma),
        Nonempty (UnitCommonOrientationData C0 epsilon L Sec Bot Match) :=
  actual_unit_common_orientation_given
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unit_common_orientation_given_literal
