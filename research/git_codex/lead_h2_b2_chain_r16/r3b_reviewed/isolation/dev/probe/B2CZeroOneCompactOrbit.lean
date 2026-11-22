import B2CZeroOneNativeCrossingR3b

noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace Poincare4D.B2S.StandaloneR3b

/-- The two signed limits compactify the actual orbit by adding just
its endpoints. This uses neither compactness of the ambient space nor
a compactness assumption on a slab. -/
theorem compact_orbit_with_limitsR3b {X : Type} [TopologicalSpace X]
    {f : ℝ → X} (hf : Continuous f) {p q : X}
    (hp : Tendsto f atTop (𝓝 p)) (hq : Tendsto f atBot (𝓝 q)) :
    IsCompact (insert p (insert q (range f))) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι V hV hCover
  obtain ⟨ip,hip⟩ := mem_iUnion.mp (hCover (mem_insert _ _))
  obtain ⟨iq,hiq⟩ := mem_iUnion.mp
    (hCover (mem_insert_of_mem p (mem_insert q (range f))))
  obtain ⟨t,hTop⟩ := eventually_atTop.mp (hp.eventually ((hV ip).mem_nhds hip))
  obtain ⟨s,hBot⟩ := eventually_atBot.mp (hq.eventually ((hV iq).mem_nhds hiq))
  have hm : IsCompact (f '' Icc s t) := isCompact_Icc.image hf
  have hCoverM : f '' Icc s t ⊆ ⋃ i, V i :=
    (image_subset_range _ _).trans (fun _ hx =>
      hCover (mem_insert_of_mem _ (mem_insert_of_mem _ hx)))
  obtain ⟨J,hJ⟩ := hm.elim_finite_subcover V hV hCoverM
  let K := insert ip (insert iq J)
  have put (i : ι) (hi : i ∈ K) {x : X} (hx : x ∈ V i) : x ∈ ⋃ j ∈ K, V j :=
    mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx⟩⟩
  refine ⟨K,?_⟩
  rintro x (rfl | rfl | ⟨u,rfl⟩)
  · exact put ip (Finset.mem_insert_self _ _) hip
  · exact put iq (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hiq
  · by_cases hs : u ≤ s
    · exact put iq (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hBot u hs)
    by_cases ht : t ≤ u
    · exact put ip (Finset.mem_insert_self _ _) (hTop u ht)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hJ ⟨u,⟨(not_le.mp hs).le,(not_le.mp ht).le⟩,rfl⟩)
    obtain ⟨hjJ,hju⟩ := mem_iUnion.mp hj
    exact put j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjJ)) hju

end Poincare4D.B2S.StandaloneR3b
