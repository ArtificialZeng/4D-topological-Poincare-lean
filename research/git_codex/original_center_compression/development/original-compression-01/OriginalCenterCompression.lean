import ChartCenterCompression
import FinitePointCell

/-! Compression of the original locally finite centers. The precompact cell is
produced by DS-010; it is not an input to the terminal theorem. -/
noncomputable section
set_option autoImplicit false
namespace OriginalCenterCompression
open Set Metric Topology

/-- Move precisely the finitely many exceptional original centers into a nonempty
open set, while fixing every original center that was already there. -/
theorem exists_original_center_compression {M ι : Type*} [MetricSpace M]
    [ChartedSpace E4 M] [ContractibleSpace M]
    (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (E : Set M) (hE : IsOpen E) (hEn : E.Nonempty)
    (hbad : {i | f i ∉ E}.Finite) :
    ∃ H : M ≃ₜ M,
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ i, H (f i) ∈ E) ∧ (∀ i, f i ∈ E → H (f i) = f i) := by
  obtain ⟨a, ha⟩ := hEn
  obtain ⟨u, hu, hsub, hc⟩ :=
    DSFinitePointCell.exists_precompact_open_cell_containing_finite_set a (hbad.image f)
  apply exists_compression_in_precompact_chart f hf hLF E hE hbad u hu hc
  · intro i hi
    exact hsub (Or.inl ⟨i, hi, rfl⟩)
  · exact ⟨a, ha, hsub (Or.inr rfl)⟩

end OriginalCenterCompression
