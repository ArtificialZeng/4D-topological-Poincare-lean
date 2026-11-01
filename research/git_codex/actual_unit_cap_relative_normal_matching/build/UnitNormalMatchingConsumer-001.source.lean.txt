import UnitNormalMatchingMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapRelativeNormalMatching
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitSourceComplementRetraction
open ActualSmoothNormalTrivialization ActualNormalQuotientBundle ActualImmersionNormalFrame
open ActualWhitneyBoundaryFraming
open ActualIntegerFramingObstruction ActualWhitneyCircle ActualWholeWhitneyBoundarySection


/-- Expanded literal consumer: SAME chosen L, old C0/interior feeds and independent sigma. -/
theorem unit_cap_relative_normal_chosen_L_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (_oldHint : ∀ z∈UnitDisk,JFour.IsInteriorPoint (cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (_hU : ∀ x∈U,JFour.IsInteriorPoint x)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller)
    (sigmaNew : ActualBoundarySection L.capNew UnitDisk (Homeomorph.refl _)),
    Nonempty (UnitCapRelativeNormalMatchingData C0 L sigmaNew) :=
  actual_unit_cap_relative_normal_matching

/-- Expanded literal consumer: SAME chosen L, old C0/interior feeds and independent sigma. -/
theorem unit_cap_relative_normal_prescribed_sigma_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (_oldHint : ∀ z∈UnitDisk,JFour.IsInteriorPoint (cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (_hU : ∀ x∈U,JFour.IsInteriorPoint x)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller)
    (sigmaNew : ActualBoundarySection L.capNew UnitDisk (Homeomorph.refl _)),
    Nonempty (UnitCapRelativeNormalMatchingData C0 L sigmaNew) :=
  actual_unit_cap_relative_normal_matching
end Poincare4D.ActualUnitCapRelativeNormalMatching
#print axioms Poincare4D.ActualUnitCapRelativeNormalMatching.unit_cap_relative_normal_chosen_L_literal
#print axioms Poincare4D.ActualUnitCapRelativeNormalMatching.unit_cap_relative_normal_prescribed_sigma_literal
