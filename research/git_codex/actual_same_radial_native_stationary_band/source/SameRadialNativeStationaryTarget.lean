import NativePhysicalStationaryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSameRadialNativeStationaryBand
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualNativePhysicalStationaryBand

/-- Retain the supplied SAME radial chart, so an existing full corner germ
continues to use its literal inverseBoundary. No new radial witness is chosen. -/
def sameRadialNativeStationaryBandTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : Set X) (δ : Plane → X)
    (D : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (_haxis : ∀ t ∈ Icc (-1 : ℝ) 1, boundaryAxis t ∈ D.source)
    (_hzero : ∀ z : Plane, (z,0) ∈ D.source → D (z,0) = δ (UpperArc.radial z))
    (_hpre : ∀ p ∈ D.source,
      D p ∈ S ↔ Complex.normSq (UpperArc.radial p.1) = 1 ∧ p.2.re = 0)
    (E : PartialDiffeomorph IPlane IPlane Plane Plane ∞)
    (_hE : (E : Plane → Plane) = UpperArc.radial)
    (_hEs : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ E.source),
    ∃ P : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
      (P : FourSpace → X) = D ∘ inverseBoundary E ∧
      P.source = {p | p.1 ∈ E.target ∧ inverseBoundary E p ∈ D.source} ∧
      stationaryZero ⊆ P.source ∧
      (∀ z : Plane, (z,0) ∈ P.source → P (z,0) = δ z) ∧
      (∀ p ∈ P.source, P p ∈ S ↔ p ∈ stationaryModel) ∧
      ∃ ε : ℝ, 0 < ε ∧ cthickening ε stationaryZero ⊆ P.source

end Poincare4D.ActualSameRadialNativeStationaryBand
