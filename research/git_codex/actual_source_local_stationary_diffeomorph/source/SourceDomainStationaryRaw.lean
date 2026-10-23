import SourceDomainStationaryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSourceLocalStationaryDiffeomorph
open CleanArcRealization WhitneyBoundaryRealization
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Literal expanded producer-facing theorem on the actual smooth domains. -/
theorem actual_source_local_stationary_boundary_chart
(δ S : Plane → FourSpace)
    (Uδ US : Set Plane) (hUδ : IsOpen Uδ) (hUS : IsOpen US)
    (hδarc : ∀ t∈Icc (-1 : ℝ) 1,UpperArc.circle t∈Uδ)
    (hSarc : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈US)
    (hδ : ContDiffOn ℝ ∞ δ Uδ) (hS : ContDiffOn ℝ ∞ S US)
    (hinj : InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1 : ℝ) 1))
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) S t)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → FourSpace)=stationaryBoundaryMap δ S ∧
      (∀ z : Plane,D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t v : ℝ,S (t : Plane)=δ (UpperArc.circle t) →
        D ((t : Plane),(v : Plane)*Complex.I)=S (⟨t,v⟩ : Plane)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) :=
  sourceDomainStationaryDiffeomorphTarget_holds δ S Uδ US hUδ hUS hδarc hSarc hδ hS hinj hclean

#print axioms Poincare4D.ActualSourceLocalStationaryDiffeomorph.actual_source_local_stationary_boundary_chart
#print axioms Poincare4D.ActualSourceLocalStationaryDiffeomorph.contDiffAt_movingBoundaryMap
#print axioms Poincare4D.ActualSourceLocalStationaryDiffeomorph.hasFDerivAt_movingBoundaryMap
#print axioms Poincare4D.ActualSourceLocalStationaryDiffeomorph.hasFDerivAt_stationaryBoundaryMap
#print axioms Poincare4D.ActualSourceLocalStationaryDiffeomorph.exists_stationaryBoundaryMap_smooth_neighborhood
end Poincare4D.ActualSourceLocalStationaryDiffeomorph
