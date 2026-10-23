import NativeAdaptedStationaryModels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativeAdaptedStationaryChart
open CleanArcRealization WhitneyBoundaryRealization ActualSourceLocalStationaryDiffeomorph
open ActualNativeStationaryChartClean
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Adapt the original native chart on its genuine target domains. The two
read restrictions are retained before applying any ambient inverse identity. -/
theorem nativeAdaptedStationaryChartTarget_holds : nativeAdaptedStationaryChartTarget := by
  intro X _ _ Φ δ σ Uδ Uσ hUδ hUσ hδ hσ hδtarget hσtarget hδarc hσarc hinj hclean
  let δE : Plane → FourSpace := Φ.symm ∘ δ
  let σE : Plane → FourSpace := Φ.symm ∘ σ
  have hδE : ContDiffOn ℝ ∞ δE Uδ := contDiffOn_inverse_coordinates Φ δ Uδ hδ hδtarget
  have hσE : ContDiffOn ℝ ∞ σE Uσ := contDiffOn_inverse_coordinates Φ σ Uσ hσ hσtarget
  have hinjE : InjOn (fun t : ℝ => δE (UpperArc.circle t)) (Icc (-1 : ℝ) 1) := by
    intro t ht u hu he
    apply hinj ht hu
    exact Φ.symm.injOn (hδtarget (hδarc ⟨t,ht,rfl⟩))
      (hδtarget (hδarc ⟨u,hu,rfl⟩)) he
  obtain ⟨E,η,hη,hE,hzeroE,hsheetE,hroomE⟩ :=
    sourceDomainStationaryDiffeomorphTarget_holds δE σE Uδ Uσ hUδ hUσ
      (fun t ht => hδarc ⟨t,ht,rfl⟩) (fun t ht => hσarc ⟨t,ht,rfl⟩)
      hδE hσE hinjE hclean
  have hEcentral (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : boundaryAxis t∈E.source := by
    have hh := hroomE t ht 0 0 (by simpa using le_of_lt hη)
    have heq : (⟨t,0⟩ : Plane)=(t : Plane) := by
      apply Complex.ext <;> simp
    rw [heq] at hh
    exact hh
  let EP := productModelChart E
  let A := EP.trans Φ
  have hAcentral (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : boundaryAxis t∈A.source := by
    refine ⟨hEcentral t ht,?_⟩
    change E (boundaryAxis t)∈Φ.source
    have hz : E (boundaryAxis t)=Φ.symm (δ (UpperArc.circle t)) := by
      simpa only [boundaryAxis,UpperArc.radial_real,δE,Function.comp_apply] using hzeroE (t : Plane)
    rw [hz]
    exact Φ.map_target (hδtarget (hδarc ⟨t,ht,rfl⟩))
  let V : Set FourSpace := (fun p => UpperArc.radial p.1) ⁻¹' Uδ ∩ stationaryRead ⁻¹' Uσ
  have hV : IsOpen V :=
    (hUδ.preimage (UpperArc.contDiff_radial.continuous.comp continuous_fst)).inter
      (hUσ.preimage stationaryRead.continuous)
  let D := (targetWindow A.symm V hV).symm
  have hcentral (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : boundaryAxis t∈D.source := by
    refine ⟨hAcentral t ht,?_,?_⟩
    · change UpperArc.radial (t : Plane)∈Uδ
      simpa only [UpperArc.radial_real] using hδarc ⟨t,ht,rfl⟩
    · change stationaryRead (boundaryAxis t)∈Uσ
      have hr : stationaryRead (boundaryAxis t)=(t : Plane) := by
        apply Complex.ext <;> simp [stationaryRead_apply,boundaryAxis]
      rw [hr]
      exact hσarc ⟨t,ht,rfl⟩
  let K : Set FourSpace := boundaryAxis '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hKD : K⊆D.source := by
    rintro p ⟨t,ht,rfl⟩
    exact hcentral t ht
  obtain ⟨ε,hε,hεD⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,?_,?_,?_,?_⟩
  · apply funext
    intro p
    change Φ (E p)=Φ (stationaryBoundaryMap δE σE p)
    exact congrArg Φ (congrFun hE p)
  · intro z hz
    change Φ (E (z,0))=δ (UpperArc.radial z)
    rw [hzeroE]
    exact Φ.right_inv (hδtarget hz.2.1)
  · intro t v hp hshared
    have he : σE (t : Plane)=δE (UpperArc.circle t) := congrArg Φ.symm hshared
    change Φ (E ((t : Plane),(v : Plane)*Complex.I))=σ (⟨t,v⟩ : Plane)
    rw [hsheetE t v he]
    apply Φ.right_inv
    apply hσtarget
    have hread : stationaryRead ((t : Plane),(v : Plane)*Complex.I)∈Uσ := hp.2.2
    simpa [stationaryRead_apply] using hread
  · intro t ht v w hvw
    apply hεD
    apply mem_cthickening_of_dist_le ((⟨t,v⟩ : Plane),w) (boundaryAxis t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,v⟩ : Plane)-(t : Plane)=(v : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [boundaryAxis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using hvw

#print axioms Poincare4D.ActualNativeAdaptedStationaryChart.nativeAdaptedStationaryChartTarget_holds
end Poincare4D.ActualNativeAdaptedStationaryChart
