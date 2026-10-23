import SourceLocalStationaryDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSourceLocalStationaryDiffeomorph
open CleanArcRealization WhitneyBoundaryRealization
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- An actual common open neighborhood is formed from the four coordinate reads.
The original representatives are retained, with no smooth extension. -/
theorem exists_stationaryBoundaryMap_smooth_neighborhood
    (δ S : Plane → FourSpace) (Uδ US : Set Plane) (hUδ : IsOpen Uδ) (hUS : IsOpen US)
    (hδarc : ∀ t∈Icc (-1 : ℝ) 1,UpperArc.circle t∈Uδ)
    (hSarc : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈US)
    (hδ : ContDiffOn ℝ ∞ δ Uδ) (hS : ContDiffOn ℝ ∞ S US) :
    ∃ W : Set FourSpace,IsOpen W ∧
      (∀ t∈Icc (-1 : ℝ) 1,boundaryAxis t∈W) ∧
      ContDiffOn ℝ ∞ (stationaryBoundaryMap δ S) W := by
  let B := UpperArc.radial ⁻¹' Uδ
  have hB : IsOpen B := hUδ.preimage UpperArc.contDiff_radial.continuous
  let V : Set FourSpace := Prod.fst ⁻¹' B ∩
    (localSheetRead ⁻¹' US ∩ (localBaseRealRead ⁻¹' B ∩ localBaseRealRead ⁻¹' US))
  have hV : IsOpen V := (hB.preimage continuous_fst).inter
    ((hUS.preimage localSheetRead.continuous).inter
      ((hB.preimage localBaseRealRead.continuous).inter (hUS.preimage localBaseRealRead.continuous)))
  let W := swapBoundary ⁻¹' V
  have hW : IsOpen W := hV.preimage swapBoundary.continuous
  refine ⟨W,hW,?_,?_⟩
  · intro t ht
    change swapBoundary (boundaryAxis t)∈V
    rw [swapBoundary_axis]
    refine ⟨?_,?_,?_,?_⟩
    · change UpperArc.radial (t : Plane)∈Uδ
      simpa only [UpperArc.radial_real] using hδarc t ht
    · change (t : Plane)∈US
      exact hSarc t ht
    · change UpperArc.radial (t : Plane)∈Uδ
      simpa only [UpperArc.radial_real] using hδarc t ht
    · change (t : Plane)∈US
      exact hSarc t ht
  · intro p hp
    have hpV : swapBoundary p∈V := hp
    have hd : ContDiffAt ℝ ∞ (δ ∘ UpperArc.radial) (swapBoundary p).1 :=
      (hδ.contDiffAt (hUδ.mem_nhds hpV.1)).comp _ UpperArc.contDiff_radial.contDiffAt
    have hsr : ContDiffAt ℝ ∞ S (localSheetRead (swapBoundary p)) :=
      hS.contDiffAt (hUS.mem_nhds hpV.2.1)
    have hdr : ContDiffAt ℝ ∞ (δ ∘ UpperArc.radial) ((swapBoundary p).1.re : Plane) :=
      (hδ.contDiffAt (hUδ.mem_nhds hpV.2.2.1)).comp _ UpperArc.contDiff_radial.contDiffAt
    have hs : ContDiffAt ℝ ∞ S ((swapBoundary p).1.re : Plane) :=
      hS.contDiffAt (hUS.mem_nhds hpV.2.2.2)
    exact ((contDiffAt_movingBoundaryMap_of_reads hd hsr hdr hs).comp p
      swapBoundary.contDiff.contDiffAt).contDiffWithinAt

/-- A genuine stationary chart on the entire compact axis from actual open-domain
smoothness, the original clean columns and the original embedded stationary arc. -/
theorem sourceDomainStationaryDiffeomorphTarget_holds : sourceDomainStationaryDiffeomorphTarget := by
  intro δ S Uδ US hUδ hUS hδarc hSarc hδ hS hinj hclean
  let F := stationaryBoundaryMap δ S
  obtain ⟨W,hW,haxis,hF⟩ := exists_stationaryBoundaryMap_smooth_neighborhood
    δ S Uδ US hUδ hUS hδarc hSarc hδ hS
  have hlocal (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) :
      IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (boundaryAxis t) := by
    let L := (movingBoundaryDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
      (fderiv ℝ S (t : Plane)) (fourthDirection (δ ∘ UpperArc.radial) S t)).comp swapBoundary
    have hL : Function.Injective L :=
      (movingBoundaryDerivative_injective _ _ (hclean t ht)).comp swapBoundary_injective
    let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      F hF.contMDiffOn hW (boundaryAxis t) (haxis t ht) E
        (hasFDerivAt_stationaryBoundaryMap
          (hδ.contDiffAt (hUδ.mem_nhds (hδarc t ht)))
          (hS.contDiffAt (hUS.mem_nhds (hSarc t ht)))).hasMFDerivAt
  let K : Set FourSpace := boundaryAxis '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hne : K.Nonempty := ⟨boundaryAxis 0,0,by norm_num,rfl⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact hlocal t ht
  have hKi : InjOn F K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨u,hu,rfl⟩ he
    have hh : δ (UpperArc.circle t)=δ (UpperArc.circle u) := by
      simpa [F,boundaryAxis] using he
    exact congrArg boundaryAxis (hinj ht hu hh)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc hK hne hKi
  obtain ⟨ε,hε,hεD⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,hD,?_,?_,?_⟩
  · intro z;rw [hD];exact stationaryBoundaryMap_zero δ S z
  · intro t v hs;rw [hD];exact stationaryBoundaryMap_sheet δ S t v hs
  · intro t ht v w hvw
    apply hεD
    apply mem_cthickening_of_dist_le ((⟨t,v⟩ : Plane),w) (boundaryAxis t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,v⟩ : Plane)-(t : Plane)=(v : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [boundaryAxis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using hvw

#print axioms Poincare4D.ActualSourceLocalStationaryDiffeomorph.sourceDomainStationaryDiffeomorphTarget_holds
end Poincare4D.ActualSourceLocalStationaryDiffeomorph
