import AmbientRadial
import GenericPuncturedRayFamily

/-! End-to-end composition: the DS-012 ambient radialization supplies exactly the two hypotheses of
DS-015's generic punctured family producer, so the whole proper ray chart family is obtained with the
radialized centers. -/

open Set

namespace DSCompose

theorem end_to_end {ι : Type*} [Countable ι] (q : ι → DSTubeModel.P0)
    (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set DSTubeModel.P0)))
    (hbound : ∀ i, (q i) ∈ DSTubeModel.boundSet) :
    ∃ H : DSTubeModel.P0 ≃ₜ DSTubeModel.P0,
      ∃ R : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart DSTubeModel.P0 3,
        (∀ i, (R i).center = H (q i)) ∧
        (∀ i, Set.range (R i).F ⊆
          {x : DSTubeModel.P0 | ‖(x : DSTubeModel.E4)‖ < 3 * ‖(H (q i) : DSTubeModel.E4)‖}) ∧
        (∀ i j, i ≠ j → Disjoint (Set.range (R i).F) (Set.range (R j).F)) ∧
        LocallyFinite (fun i => Set.range (R i).F) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := DSTubeModel.exists_ambient_radialization_core q hinj hLF hbound
  let Rad : DSTubeModel.AmbientRadialization q :=
    { H := H, fixed := h1, inside := h2, rays := h3, finite := h4 }
  have hyp := Rad.generic_hypotheses
  obtain ⟨R, hcenter, hrange, hdisj, hLF'⟩ :=
    GenericPuncturedRayFamily.exists_regular_ray_family (fun i => H (q i)) hyp.1 hyp.2
  exact ⟨H, R, hcenter, hrange, hdisj, hLF'⟩


/-- The composed tubes all lie inside the unit ball (the radialized centers are below `5/16`, so
`3‖H (q i)‖ < 15/16 < 1`). -/
theorem end_to_end_unit_ball {ι : Type*} [Countable ι] (q : ι → DSTubeModel.P0)
    (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set DSTubeModel.P0)))
    (hbound : ∀ i, (q i) ∈ DSTubeModel.boundSet) :
    ∃ H : DSTubeModel.P0 ≃ₜ DSTubeModel.P0,
      ∃ R : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart DSTubeModel.P0 3,
        (∀ i, (R i).center = H (q i)) ∧
        (∀ i x, x ∈ Set.range (R i).F → ‖(x : DSTubeModel.E4)‖ < 1) ∧
        (∀ i j, i ≠ j → Disjoint (Set.range (R i).F) (Set.range (R j).F)) ∧
        LocallyFinite (fun i => Set.range (R i).F) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := DSTubeModel.exists_ambient_radialization_core q hinj hLF hbound
  let Rad : DSTubeModel.AmbientRadialization q :=
    { H := H, fixed := h1, inside := h2, rays := h3, finite := h4 }
  have hyp := Rad.generic_hypotheses
  obtain ⟨R, hcenter, hrange, hdisj, hLF'⟩ :=
    GenericPuncturedRayFamily.exists_regular_ray_family (fun i => H (q i)) hyp.1 hyp.2
  refine ⟨H, R, hcenter, ?_, hdisj, hLF'⟩
  intro i x hx
  calc ‖(x : DSTubeModel.E4)‖ < 3 * ‖(H (q i) : DSTubeModel.E4)‖ := hrange i hx
    _ < 15 / 16 := Rad.image_range_bound i
    _ < 1 := by norm_num

end DSCompose
