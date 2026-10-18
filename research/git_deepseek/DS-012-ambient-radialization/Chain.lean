import ChainPart
import WholeOriginalFamily
import LFBackward

/-! The finishing stage of the original-center chain: compression into the punctured chart cell,
coordinates, radialization, and whole proper ray charts on the original manifold. -/

open Set

namespace DSCenterChain

theorem isOpenEmbedding_subtype_val :
    Topology.IsOpenEmbedding (fun x : DSTubeModel.P0 => (x : DSTubeModel.E4)) where
  eq_induced := rfl
  injective := fun a b h => Subtype.ext h
  isOpen_range := by rw [Subtype.range_val]; exact isOpen_compl_singleton

theorem isOpenEmbedding_subtype_chart {M : Type*} [TopologicalSpace M]
    {u : DSTubeModel.E4 → M} (hu : Topology.IsOpenEmbedding u) :
    Topology.IsOpenEmbedding (fun x : DSTubeModel.P0 => u (x : DSTubeModel.E4)) :=
  hu.comp isOpenEmbedding_subtype_val

variable {M : Type*} [MetricSpace M] [ChartedSpace DSTubeModel.E4 M] [ContractibleSpace M]
  [T2Space M] {u : DSTubeModel.E4 → M}

/-- **The full original-center chain.**  There is a single ambient homeomorphism `H_M` of the original
manifold, a family of coordinates `q : ι → P0` whose chart images are exactly the compressed centers
`H_M (f i)`, and then a radialization `H` and a locally finite pairwise disjoint family of whole
proper ray charts on the original manifold, centered at the radialized transported centers. -/
theorem original_centers_to_charts (hu : Topology.IsOpenEmbedding u)
    {ι : Type*} [Countable ι] (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (hbad : {i | f i ∉ cell (u := u)}.Finite) :
    ∃ H_M : M ≃ₜ M, ∃ q : ι → DSTubeModel.P0,
      (∀ i, u (q i) = H_M (f i)) ∧
      (∀ i, ‖(q i : DSTubeModel.E4)‖ < DSTubeModel.bound) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set DSTubeModel.P0)) ∧
      ∃ H : DSTubeModel.P0 ≃ₜ DSTubeModel.P0,
        ∃ T : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart
            ({u 0}ᶜ : Set M) 3,
          (∀ i, (T i).center = PunctureClosedMargin.punctureMap u hu (H (q i))) ∧
          LocallyFinite (fun i => (T i).tube) ∧
          (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube) := by
  obtain ⟨H_M, -, hmem, -⟩ :=
    OriginalCenterCompression.exists_original_center_compression f hf hLF (cell (u := u))
      (isOpen_cell hu) (cell_nonempty hu) hbad
  set q : ι → DSTubeModel.P0 := fun i => coordsOfCell (H_M (f i)) (hmem i) with hq
  have hval : ∀ i, u (q i) = H_M (f i) := fun i => coordsOfCell_val (H_M (f i)) (hmem i)
  have hball : ∀ i, ‖(q i : DSTubeModel.E4)‖ < DSTubeModel.bound :=
    fun i => coordsOfCell_mem_ball (H_M (f i)) (hmem i)
  have hinj : Function.Injective q := by
    intro i j hij
    have h1 : H_M (f i) = H_M (f j) := by rw [← hval i, ← hval j, hij]
    exact hf (H_M.injective h1)
  have hLFq : LocallyFinite (fun i => ({q i} : Set DSTubeModel.P0)) := by
    have himg : LocallyFinite (fun i => ({H_M (f i)} : Set M)) := by
      simpa [Set.image_singleton] using LocallyFinite.image_homeomorph' hLF H_M
    have hpre := LocallyFinite.preimage_openEmbedding himg (isOpenEmbedding_subtype_chart hu)
    have heq : (fun i => (fun x : DSTubeModel.P0 => u (x : DSTubeModel.E4)) ⁻¹'
        ({H_M (f i)} : Set M)) = (fun i => ({q i} : Set DSTubeModel.P0)) := by
      funext i
      ext x
      constructor
      · rintro (hx : u (x : DSTubeModel.E4) = H_M (f i))
        have hx' : x = q i := by
          apply Subtype.ext
          refine hu.isEmbedding.injective ?_
          rw [hx, hval i]
        rw [hx']
        exact mem_singleton _
      · rintro (hx : x = q i)
        rw [hx]
        exact hval i
    rwa [heq] at hpre
  obtain ⟨H, T, hcenter, hlfT, hdisjT⟩ :=
    DSCompose.whole_original_family hu q hinj hLFq (fun i => by
      rw [DSTubeModel.mem_boundSet_iff]
      exact hball i)
  exact ⟨H_M, q, hval, hball, hinj, hLFq, H, T, hcenter, hlfT, hdisjT⟩

end DSCenterChain
