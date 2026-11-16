import Mathlib.Topology.Connected.LocallyConnected

open Set Topology TopologicalSpace
namespace Poincare4D.H1.Handle.H1I2
universe u

/-- Compactness yields finitely many component representatives once components
are open. This lemma applies to X only after its local connectivity is proved. -/
theorem finite_components_meeting_compact
    {Z : Type u} [TopologicalSpace Z] [LocallyConnectedSpace Z]
    {K : Set Z} (hK : IsCompact K) :
    ∃ s : Finset Z, ∀ x ∈ K, ∃ y ∈ s,
      connectedComponent x = connectedComponent y := by
  classical
  have hcover : K ⊆ ⋃ y : Z, connectedComponent y := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, mem_connectedComponent⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun y : Z => connectedComponent y)
    (fun _ => isOpen_connectedComponent) hcover
  refine ⟨s, ?_⟩
  intro x hx
  have hmem := hs hx
  simp only [mem_iUnion] at hmem
  obtain ⟨y, hys, hxy⟩ := hmem
  exact ⟨y, hys, (connectedComponent_eq hxy).symm⟩

/-- If every component reaches that compact set, the same finite list covers
all components; no finiteness of compact components is substituted here. -/
theorem finite_components_of_compact_meeting
    {Z : Type u} [TopologicalSpace Z] [LocallyConnectedSpace Z]
    {K : Set Z} (hK : IsCompact K)
    (hmeet : ∀ z : Z, ∃ x ∈ K, connectedComponent z = connectedComponent x) :
    ∃ s : Finset Z, ∀ z : Z, ∃ y ∈ s,
      connectedComponent z = connectedComponent y := by
  obtain ⟨s, hs⟩ := finite_components_meeting_compact hK
  refine ⟨s, ?_⟩
  intro z
  obtain ⟨x, hx, hzx⟩ := hmeet z
  obtain ⟨y, hy, hxy⟩ := hs x hx
  exact ⟨y, hy, hzx.trans hxy⟩

end Poincare4D.H1.Handle.H1I2
