import Split
import PushoffBridge
import Chain

/-! The strengthened chain: the radialization's four conclusions are exposed, so the whole-hole
push-off applies to the radialized centres. -/

open Set

namespace DSCenterChain

variable {M : Type*} [MetricSpace M] [ChartedSpace DSTubeModel.E4 M] [ContractibleSpace M]
  [T2Space M] {u : DSTubeModel.E4 → M}

theorem original_centers_to_charts_full (hu : Topology.IsOpenEmbedding u)
    {ι : Type*} [Countable ι] (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (hbad : {i | f i ∉ cell (u := u)}.Finite) :
    ∃ H_M : M ≃ₜ M, ∃ q : ι → DSTubeModel.P0,
      (∀ i, u (q i) = H_M (f i)) ∧
      (∀ i, ‖(q i : DSTubeModel.E4)‖ < DSTubeModel.bound) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set DSTubeModel.P0)) ∧
      ∃ H : DSTubeModel.P0 ≃ₜ DSTubeModel.P0,
        (∀ i, ‖(H (q i) : DSTubeModel.E4)‖ < DSTubeModel.bound) ∧
        (∀ i j, i ≠ j → Disjoint (DSTubeModel.posRay (H (q i) : DSTubeModel.E4))
          (DSTubeModel.posRay (H (q j) : DSTubeModel.E4))) ∧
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
  -- the radialization, with its four conclusions exposed
  obtain ⟨H, h1, h2, h3, h4⟩ :=
    DSTubeModel.exists_ambient_radialization_core q hinj hLFq (fun i => by
      rw [DSTubeModel.mem_boundSet_iff]; exact hball i)
  let Rad : DSTubeModel.AmbientRadialization q :=
    { H := H, fixed := h1, inside := h2, rays := h3, finite := h4 }
  have hyp := Rad.generic_hypotheses
  obtain ⟨R, hcenter, hrange, hdisj, hLF'⟩ :=
    GenericPuncturedRayFamily.exists_regular_ray_family (fun i => H (q i)) hyp.1 hyp.2
  -- the uniform unit bound of the chart ranges
  have hunit : ∀ i, Set.range (R i).F ⊆ {x : DSTubeModel.P0 | ‖(x : DSTubeModel.E4)‖ < 1} := by
    intro i x hx
    have hA : ‖(x : DSTubeModel.E4)‖ < 3 * ‖(H (q i) : DSTubeModel.E4)‖ := hrange i hx
    have hB : 3 * ‖(H (q i) : DSTubeModel.E4)‖ < 15 / 16 := by
      have h2i := h2 i
      have hb : DSTubeModel.bound = 5 / 16 := rfl
      nlinarith [h2i, hb]
    have hlt : ‖(x : DSTubeModel.E4)‖ < 15 / 16 := lt_trans hA hB
    calc ‖(x : DSTubeModel.E4)‖ < 15 / 16 := hlt
      _ < 1 := by norm_num
  have hR : ∀ i (x : ↥(LashofTubeAssembly.HalfSpace 3)),
      ‖((R i).F x.1 : DSTubeModel.E4)‖ ≤ 1 := by
    intro i x
    exact le_of_lt (hunit i ⟨x.1, rfl⟩)
  let T : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart ({u 0}ᶜ : Set M) 3 :=
    fun i => PunctureClosedMargin.transportRegularRayChart u hu 1 (R i) (hR i)
  have hcenterT : ∀ i, (T i).center = PunctureClosedMargin.punctureMap u hu (H (q i)) := by
    intro i
    change PunctureClosedMargin.punctureMap u hu (R i).center
      = PunctureClosedMargin.punctureMap u hu (H (q i))
    rw [hcenter i]
  have hsub : ∀ i, (R i).tube ⊆ Set.range (R i).F := by
    intro i
    rintro x ⟨y, rfl⟩
    exact ⟨y.1, rfl⟩
  have hLFtube : LocallyFinite (fun i => (R i).tube) := hLF'.subset hsub
  have hdisjtube : ∀ i j, i ≠ j → Disjoint (R i).tube (R j).tube := by
    intro i j hij
    exact (hdisj i j hij).mono (hsub i) (hsub j)
  obtain ⟨hlfT, hdisjT⟩ :=
    PunctureClosedMargin.transport_family_geometry u hu 1 R hR hLFtube hdisjtube
  exact ⟨H_M, q, hval, hball, hinj, hLFq, H, h2, h3, T, hcenterT, hlfT, hdisjT⟩

end DSCenterChain
