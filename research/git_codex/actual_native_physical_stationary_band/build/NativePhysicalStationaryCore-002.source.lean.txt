import NativePhysicalStationaryTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativePhysicalStationaryBand
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualNativeAdaptedStationaryChart

/-- The literal inverse radial read is a partial diffeomorphism, with its
actual target/source restrictions retained. -/
def inverseBoundaryChart (E : PartialDiffeomorph IPlane IPlane Plane Plane ∞) :
    PartialDiffeomorph (IPlane.prod IPlane) (IPlane.prod IPlane) FourSpace FourSpace ∞ where
  toFun := inverseBoundary E
  invFun := fun p => (E p.1,p.2)
  source := {p | p.1 ∈ E.target}
  target := {p | p.1 ∈ E.source}
  map_source' := fun _ hp => E.map_target hp
  map_target' := fun _ hp => E.map_source hp
  left_inv' := by
    intro p hp
    exact Prod.ext (E.right_inv hp) rfl
  right_inv' := by
    intro p hp
    exact Prod.ext (E.left_inv hp) rfl
  open_source := E.open_target.preimage continuous_fst
  open_target := E.open_source.preimage continuous_fst
  contMDiffOn_toFun := by
    apply (productModel_contMDiffOn_iff_contDiffOn _ _).mpr
    intro p hp
    exact (contDiffAt_inverseBoundary E hp).contDiffWithinAt
  contMDiffOn_invFun := by
    apply (productModel_contMDiffOn_iff_contDiffOn _ _).mpr
    intro p hp
    exact (((E.contMDiffOn.contDiffOn.contDiffAt
      (E.open_source.mem_nhds hp)).comp p contDiffAt_fst).prodMk
        contDiffAt_snd).contDiffWithinAt

theorem nativePhysicalStationaryBandTarget_holds : nativePhysicalStationaryBandTarget := by
  intro X _ _ S δ D haxis hzero hpre
  obtain ⟨E,η,hη,hE,hboxE,_,_⟩ := UpperArc.exists_chart
  let P := (inverseBoundaryChart E).trans D
  have hsource : P.source = {p | p.1 ∈ E.target ∧ inverseBoundary E p ∈ D.source} := rfl
  have hmap : (P : FourSpace → X) = D ∘ inverseBoundary E := rfl
  have hK : stationaryZero ⊆ P.source := by
    rintro p ⟨t,ht,rfl⟩
    have hEt : (t : Plane) ∈ E.source := hboxE t ht 0 (by simpa using hη.le)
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
  refine ⟨E,η,hη,hE,hboxE,P,hmap,hsource,hK,?_,?_,ε,hε,hεP⟩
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

end Poincare4D.ActualNativePhysicalStationaryBand
