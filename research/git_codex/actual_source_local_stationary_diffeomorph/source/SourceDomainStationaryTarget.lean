import StationaryBoundaryChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSourceLocalStationaryDiffeomorph
open CleanArcRealization WhitneyBoundaryRealization
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Exact actual-domain smoothness contract. Both open domains contain the
whole respective compact arc; no successful local chart is an input. -/
def sourceDomainStationaryDiffeomorphTarget : Prop :=
  ∀ (δ S : Plane → FourSpace)
    (Uδ US : Set Plane) (_hUδ : IsOpen Uδ) (_hUS : IsOpen US)
    (_hδarc : ∀ t∈Icc (-1 : ℝ) 1,UpperArc.circle t∈Uδ)
    (_hSarc : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈US)
    (_hδ : ContDiffOn ℝ ∞ δ Uδ) (_hS : ContDiffOn ℝ ∞ S US)
    (_hinj : InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1 : ℝ) 1))
    (_hclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) S t)),
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → FourSpace)=stationaryBoundaryMap δ S ∧
      (∀ z : Plane,D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t v : ℝ,S (t : Plane)=δ (UpperArc.circle t) →
        D ((t : Plane),(v : Plane)*Complex.I)=S (⟨t,v⟩ : Plane)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source)

end Poincare4D.ActualSourceLocalStationaryDiffeomorph
