import UnitRectangleIndexMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleIndex
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualUnitCapNativeBottomCoordinates ActualUnitCapRelativeNormalMatching
open ActualUnitCapCommonOrientation ActualUnitCapNativeRectangleCoordinates
open ActualSmoothNormalTrivialization ActualIntegerFramingObstruction ActualNormalQuotientBundle
open ActualUnitSourceComplementRetraction ActualFramingCoordinateNaturality
open ActualIntegerFrequencyQuotient ActualTwistWholeBoundaryIndex ActualNativePatchBoundaryIndex

/-- Expanded actual SAME-L/R/Mat consumer; no requested native index input. -/
theorem unit_rectangle_chosen_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (R : UnitCapRectangleCoordinatesData L Sec)
    (Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma) (tau : ℝ),
    0<tau → tau<1 → Nonempty (UnitRectangleIndexData L Sec R Mat tau) := actual_unit_rectangle_native_index

/-- Expanded actual common-family consumer retaining the exact sign factor. -/
theorem unit_rectangle_common_family_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (caller : ℝ)
    (F : UnitCommonOrientationFamilyData C0 E caller) (tau : ℝ),
    0<tau → tau<1 → Nonempty (UnitRectangleFamilyIndexData F tau) := actual_unit_rectangle_family_index
end Poincare4D.ActualUnitCapNativeRectangleIndex
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.unit_rectangle_chosen_literal
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.unit_rectangle_common_family_literal
