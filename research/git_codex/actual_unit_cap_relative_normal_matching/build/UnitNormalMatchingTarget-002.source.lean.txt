import UnitCapInsertionMain
import UnitComplementMain
import MatchingSmooth
import RelativeCompactMatrix
import RelativeIntegerCoordinates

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

/-- SAME already chosen insertion L and SAME independently prescribed sigma.
The coordinate diagram uses actual equality-dependent native transport. -/
structure UnitCapRelativeNormalMatchingData
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
    {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}
    (L : UnitCapIntegerInsertionData E m caller)
    (sigmaNew : ActualBoundarySection L.capNew UnitDisk (Homeomorph.refl _)) where
  integer : ActualIntegerFramingData L.capNew L.smooth UnitDisk (Homeomorph.refl _) sigmaNew
  unchanged_matching : ∀ z : UnitDisk,z.val∉L.sourceChart '' patchInterior →
    ∃ he : cap z=L.capNew z,∀ v : TangentSpace JFour (cap z),
      (globalTrivialization C0
        ⟨⟨(z : ℂ),C0.room.contains z.property⟩,
          (Submodule.Quotient.mk v : DiskNormalQuotient cap (z : ℂ))⟩).2=
      (integer.diskCoordinates ⟨z,
        (Submodule.Quotient.mk (tangentTransport he v) : DiskNormalQuotient L.capNew (z : ℂ))⟩).2

/-- Explicit primitive old coordinates/interior and interior U, independently
prescribed sigma and SAME chosen L. No new-coordinate matching, invertible
extension, successful framing or zero/shift input is accepted. -/
def unitCapRelativeNormalMatchingTarget : Prop :=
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
    Nonempty (UnitCapRelativeNormalMatchingData C0 L sigmaNew)
end Poincare4D.ActualUnitCapRelativeNormalMatching
#print axioms Poincare4D.ActualUnitCapRelativeNormalMatching.unitCapRelativeNormalMatchingTarget
