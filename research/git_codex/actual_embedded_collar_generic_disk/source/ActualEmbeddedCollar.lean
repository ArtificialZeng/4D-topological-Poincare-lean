import CompactEmbeddingBuffer

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualRelativeInteriorFilling
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem embeddedCollarTarget_holds : embeddedCollarTarget := by
  intro X _ _ _ _ r s O T Q S a b A C N hNo hNf
  have hfrontcompact : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz=>isClosed_lens.closure_eq ▸ hz.1)
  have hfinj := original_frontier_injOn O T Q S a b A C
  let N₀ := N∩C.neighborhood
  have hN₀ : IsOpen N₀ := hNo.inter C.open_neighborhood
  have hfrontN₀ : frontier lens⊆N₀ := fun z hz=>⟨hNf hz,C.frontier_in hz⟩
  obtain ⟨M,hMo,hMf,hMN,hMi⟩ := exists_actual_interior_collar O T Q S a b A C N₀
    hN₀ hfrontN₀ inter_subset_right
  have hMC : M⊆C.neighborhood := hMN.trans inter_subset_right
  have hloc : ∀ x∈M, ∃ V : Set Plane, IsOpen V ∧ x∈V ∧ InjOn C.map V := by
    intro x hx
    exact exists_open_injOn_plane C.map x
      (C.smooth.contMDiffAt (C.open_neighborhood.mem_nhds (hMC hx))) (C.rank x (hMC hx)) (hMi x hx)
  obtain ⟨V,hVo,hVf,hK,hKM,hKi⟩ := compact_injective_buffer C.map (frontier lens) M
    hfrontcompact hMo hMf (C.smooth.continuousOn.mono hMC) hfinj hloc
  let K := closure V
  have hVC : V⊆K := subset_closure
  have hVK : V⊆interior K := (subset_interior_iff_isOpen.mpr hVo).trans
    (interior_mono hVC)
  have hcont : ContinuousOn C.map K := C.smooth.continuousOn.mono (hKM.trans hMC)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hclosed : IsClosedEmbedding (fun z : K=>C.map z.val) :=
    hcont.restrict.isClosedEmbedding (fun x y h=>Subtype.ext (hKi x.property y.property h))
  have hopen : IsEmbedding (fun z : V=>C.map z.val) :=
    hclosed.isEmbedding.comp (IsEmbedding.inclusion hVC)
  exact ⟨hfinj,V,K,hVo,hVf,hVK,hK,hKM.trans hMN,hcont,hKi,hclosed,hopen,
    fun z hz=>hMi z (hKM hz)⟩

end Poincare4D.ActualEmbeddedCollarGenericDisk
