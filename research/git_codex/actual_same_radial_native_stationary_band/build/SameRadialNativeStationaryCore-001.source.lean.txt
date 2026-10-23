import SameRadialNativeStationaryTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSameRadialNativeStationaryBand
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualNativePhysicalStationaryBand

/-- Reuse the actual inverse-boundary partial chart for the supplied E.
The SAME D and E determine the map and its complete source by definition. -/
theorem sameRadialNativeStationaryBandTarget_holds : sameRadialNativeStationaryBandTarget := by
  intro X _ _ S δ D haxis hzero hpre E hE hEs
  let P := (inverseBoundaryChart E).trans D
  have hsource : P.source = {p | p.1 ∈ E.target ∧ inverseBoundary E p ∈ D.source} := rfl
  have hmap : (P : FourSpace → X) = D ∘ inverseBoundary E := rfl
  have hK : stationaryZero ⊆ P.source := by
    rintro p ⟨t,ht,rfl⟩
    have hEt : (t : Plane) ∈ E.source := hEs t ht
    have hEc : E (t : Plane) = UpperArc.circle t := by rw [hE,UpperArc.radial_real]
    have htarget : UpperArc.circle t ∈ E.target := hEc ▸ E.map_source hEt
    have hinv : E.symm (UpperArc.circle t) = (t : Plane) := by
      rw [← hEc]
      exact E.left_inv hEt
    rw [hsource]
    refine ⟨htarget,?_⟩
    change (E.symm (UpperArc.circle t),0) ∈ D.source
    rw [hinv]
    exact haxis t ht
  obtain ⟨ε,hε,hεP⟩ := isCompact_stationaryZero.exists_cthickening_subset_open P.open_source hK
  refine ⟨P,hmap,hsource,hK,?_,?_,ε,hε,hεP⟩
  · intro z hz
    have hz' : z ∈ E.target ∧ inverseBoundary E (z,0) ∈ D.source := by
      rwa [hsource] at hz
    change D (E.symm z,0) = δ z
    rw [hzero _ hz'.2]
    have he : UpperArc.radial (E.symm z) = z := by
      rw [← hE]
      exact E.right_inv hz'.1
    rw [he]
  · intro p hp
    have hp' : p.1 ∈ E.target ∧ inverseBoundary E p ∈ D.source := by
      rwa [hsource] at hp
    have he : UpperArc.radial (E.symm p.1) = p.1 := by
      rw [← hE]
      exact E.right_inv hp'.1
    have hh := hpre (inverseBoundary E p) hp'.2
    change D (inverseBoundary E p) ∈ S ↔ p ∈ stationaryModel
    simpa only [inverseBoundary,he,stationaryModel,mem_ofPred_eq] using hh

end Poincare4D.ActualSameRadialNativeStationaryBand

#print axioms Poincare4D.ActualSameRadialNativeStationaryBand.sameRadialNativeStationaryBandTarget_holds
