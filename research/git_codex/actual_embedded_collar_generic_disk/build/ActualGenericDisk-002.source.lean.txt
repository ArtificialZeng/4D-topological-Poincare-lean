import ActualEmbeddedCollar
import OriginalInteriorImmersion

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteSelfTransversality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The protected injectivity input of the ACTUAL C2 genericity theorem is
derived from the SAME embedded collar and SAME constructed immersion. -/
theorem actualGenericDiskTarget_holds : actualGenericDiskTarget := by
  intro X _ _ _ _ r s O T Q S a b A C F N hNo hNf hNC hag
  obtain ⟨_hfrontinj,V₀,K₀,hV₀o,hV₀f,hV₀K,hK₀,hK₀N,hC₀,hC₀inj,_hC₀emb,_hV₀emb,_hC₀int⟩ :=
    embeddedCollarTarget_holds X r s O T Q S a b A C N hNo hNf
  obtain ⟨d,hd,hdimm,hdint,V,hVo,hVf,hVN,hdC,H,hHend,hHfix⟩ :=
    interiorImmersionTarget_holds X r s O T Q S a b A C F N hNo hNf hNC hag
  have hfrontcompact : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz=>isClosed_lens.closure_eq ▸ hz.1)
  obtain ⟨W,hWo,hWf,hWV,hWc⟩ := exists_open_between_and_isCompact_closure
    hfrontcompact (hV₀o.inter hVo) (fun z hz=>⟨hV₀f hz,hVf hz⟩)
  let K := closure W
  have hKV : K⊆V := hWV.trans inter_subset_right
  have hKK₀ : K⊆K₀ := hWV.trans (inter_subset_left.trans (hV₀K.trans interior_subset))
  have hKf : frontier lens⊆interior K := hWf.trans
    ((subset_interior_iff_isOpen.mpr hWo).trans (interior_mono subset_closure))
  have hKemb : IsClosedEmbedding (fun z : K=>C.map z.val) := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hWc
    exact (hC₀.mono hKK₀).restrict.isClosedEmbedding
      (fun x y h=>Subtype.ext (hC₀inj (hKK₀ x.property) (hKK₀ y.property) h))
  let P : Set ℂ := planeCoordinates⁻¹'K
  let U : Set ℂ := (planeCoordinates⁻¹'interior lens) \ P
  have hS : IsCompact smallSource := compact_coordinate_preimage isCompact_lens
  have hPo : IsClosed P := isClosed_closure.preimage planeCoordinates.continuous
  have hU : IsOpen U := (isOpen_interior.preimage planeCoordinates.continuous).sdiff hPo
  have hUS : U⊆smallSource := by
    intro z hz
    change planeCoordinates z∈lens
    exact interior_subset hz.1
  have hUP : ∀ z∈P, z∉U := fun _ hz hu=>hu.2 hz
  have hprotectedK : smallSource \ U⊆P := by
    intro z hz
    by_cases hi : planeCoordinates z∈interior lens
    · by_contra hn
      exact hz.2 ⟨hi,hn⟩
    · change planeCoordinates z∈K
      exact interior_subset (hKf ⟨subset_closure hz.1,hi⟩)
  have hdCP : ∀ z∈P, d z=C.map (planeCoordinates z) := by
    intro z hz
    simpa only [planeCoordinates.symm_apply_apply] using hdC (planeCoordinates z) (hKV hz)
  have hprotected : InjOn d (smallSource \ U) := by
    intro x hx y hy he
    apply planeCoordinates.injective
    exact hC₀inj (hKK₀ (hprotectedK hx)) (hKK₀ (hprotectedK hy))
      ((hdCP x (hprotectedK hx)).symm.trans (he.trans (hdCP y (hprotectedK hy))))
  obtain ⟨β,hβ,hβimm,hβint,hrep,hβtrans,hβfinite,hβswap,hβimages⟩ :=
    finiteSelfTransversalityTarget_holds X d hd smallSource U hS hU hdimm hdint hprotected
  obtain ⟨_hβ,Cβ,_hCβ,_hCβU,_hgβ,G,hGend,hGfix⟩ := hrep
  have hGprotected : ∀ t z, z∈K → G (t,planeCoordinates.symm z)=d (planeCoordinates.symm z) := by
    intro t z hz
    apply hGfix
    apply hUP
    change planeCoordinates (planeCoordinates.symm z)∈K
    simpa only [planeCoordinates.apply_symm_apply] using hz
  have hβC : ∀ z∈K, β (planeCoordinates.symm z)=C.map z := by
    intro z hz
    exact ((hGend _).2).symm.trans ((hGprotected 1 z hz).trans (hdC z (hKV hz)))
  let D : C(Lens,X) := ⟨fun z=>d (planeCoordinates.symm z.val),
    hd.continuous.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  let B : C(Lens,X) := ⟨fun z=>β (planeCoordinates.symm z.val),
    hβ.continuous.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  let G₀ : C(unitInterval×Lens,X) := G.comp
    ⟨fun p=>(p.1,planeCoordinates.symm p.2.val),continuous_fst.prodMk
      (planeCoordinates.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩
  let H₀ : ContinuousMap.Homotopy F D :=
    { toContinuousMap:=H, map_zero_left:=fun z=>(hHend z).1, map_one_left:=fun z=>(hHend z).2 }
  let H₁ : ContinuousMap.Homotopy D B :=
    { toContinuousMap:=G₀, map_zero_left:=fun z=>(hGend _).1, map_one_left:=fun z=>(hGend _).2 }
  refine ⟨β,hβ,hβimm,hβint,hβtrans,hβfinite,hβswap,hβimages,K,hWc,hKf,
    hKK₀.trans hK₀N,hKemb,hβC,?_,?_,(H₀.trans H₁).toContinuousMap,?_,?_⟩
  · intro t
    exact (hβC _ (interior_subset (hKf ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl))))).trans
      (C.left t t.property)
  · intro t
    exact (hβC _ (interior_subset (hKf ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl))))).trans
      (C.right t t.property)
  · intro z
    exact ⟨(H₀.trans H₁).map_zero_left z,(H₀.trans H₁).map_one_left z⟩
  · intro t z hz
    change (H₀.trans H₁) (t,z)=F z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hHfix _ z (hKV (interior_subset hz))
    · exact (hGprotected _ z.val (interior_subset hz)).trans
        (((hHend z).2).symm.trans (hHfix 1 z (hKV (interior_subset hz))))

end Poincare4D.ActualEmbeddedCollarGenericDisk
