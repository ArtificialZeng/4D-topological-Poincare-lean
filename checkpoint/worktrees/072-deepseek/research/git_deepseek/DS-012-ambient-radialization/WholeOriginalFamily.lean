import Composition
import PunctureClosedMargin

/-! The whole original-center family: original injective locally finite centers in the punctured
chart model are radialized, given whole proper ray charts, and transported through the original open
chart to the original manifold. -/

open Set

namespace DSCompose

theorem whole_original_family {M : Type*} [TopologicalSpace M] [T2Space M]
    {u : DSTubeModel.E4 → M} (hu : Topology.IsOpenEmbedding u)
    {ι : Type*} [Countable ι] (q : ι → DSTubeModel.P0)
    (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set DSTubeModel.P0)))
    (hbound : ∀ i, (q i) ∈ DSTubeModel.boundSet) :
    ∃ H : DSTubeModel.P0 ≃ₜ DSTubeModel.P0,
      ∃ T : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart
          ({u 0}ᶜ : Set M) 3,
        (∀ i, (T i).center = PunctureClosedMargin.punctureMap u hu (H (q i))) ∧
        LocallyFinite (fun i => (T i).tube) ∧
        (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube) := by
  obtain ⟨H, R, hcenter, hunit, hdisj, hLF'⟩ := end_to_end_unit_ball q hinj hLF hbound
  have hR : ∀ i (x : ↥(LashofTubeAssembly.HalfSpace 3)),
      ‖((R i).F x.1 : DSTubeModel.E4)‖ ≤ 1 := by
    intro i x
    exact le_of_lt (hunit i _ ⟨x.1, rfl⟩)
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
  exact ⟨H, T, hcenterT, hlfT, hdisjT⟩

end DSCompose
