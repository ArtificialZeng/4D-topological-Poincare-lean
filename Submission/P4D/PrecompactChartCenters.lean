import Submission.P4D.Port436
import Submission.P4D.FreshCoordinateTargets
import Mathlib.Topology.Compactness.LocallyFinite

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
namespace OriginalCenterCompression
open Set Topology

/-- Local finiteness is used in the original M, against the actual compact chart closure. -/
theorem finite_original_center_coordinates {M ι : Type*} [MetricSpace M]
    (f : ι → M) (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (u : E4 → M) (hu : IsOpenEmbedding u) (hc : IsCompact (closure (range u))) :
    (u ⁻¹' range f).Finite := by
  have hJ : {i | f i ∈ closure (range u)}.Finite := by
    simpa only [singleton_inter_nonempty] using hLF.finite_nonempty_inter_compact hc
  apply ((hJ.image f).preimage hu.injective.injOn).subset
  rintro y ⟨i, hi⟩
  refine ⟨i, ?_, hi⟩
  change f i ∈ closure (range u)
  rw [hi]
  exact subset_closure (mem_range_self y)

/-- Targets are actually selected in the original chart overlap, avoiding every old center. -/
theorem exists_fresh_targets_in_precompact_chart {M ι : Type*} [MetricSpace M]
    (f : ι → M) (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (u : E4 → M) (hu : IsOpenEmbedding u) (hc : IsCompact (closure (range u)))
    (E : Set M) (hE : IsOpen E) (hOverlap : (E ∩ range u).Nonempty) (n : ℕ) :
    ∃ b : Fin n → E4, Function.Injective b ∧
      ∀ i, u (b i) ∈ E ∧ u (b i) ∉ range f := by
  have hW : IsOpen (u ⁻¹' E) := hE.preimage hu.continuous
  have hWne : (u ⁻¹' E).Nonempty := by
    obtain ⟨x, hxE, y, rfl⟩ := hOverlap
    exact ⟨y, hxE⟩
  exact exists_fresh_coordinate_targets (u ⁻¹' E) hW hWne (u ⁻¹' range f)
    (finite_original_center_coordinates f hLF u hu hc) n

end OriginalCenterCompression
