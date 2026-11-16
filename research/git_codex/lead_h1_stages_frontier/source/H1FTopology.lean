import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen

/-! Components of a proper closed set meet its frontier in a locally connected,
preconnected space. No compactness or regular-level hypothesis is used. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
namespace H1F

universe u v
variable {Y : Type u} [TopologicalSpace Y]

/-- The component is closed in the ambient space if the set is closed. -/
theorem isClosed_componentIn {F : Set Y} (hF : IsClosed F) {x : Y} (hx : x ∈ F) :
    IsClosed (connectedComponentIn F x) := by
  rw [connectedComponentIn_eq_image hx]
  exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

/-- A nonempty component of a proper closed set meets its frontier. -/
theorem component_meets_frontier [PreconnectedSpace Y] [LocallyConnectedSpace Y]
    {F : Set Y} (hF : IsClosed F) (hproper : ∃ y, y ∉ F) {x : Y} (hx : x ∈ F) :
    (connectedComponentIn F x ∩ frontier F).Nonempty := by
  by_contra hmiss
  have hopen : IsOpen (connectedComponentIn F x) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hi : y ∈ interior F := by
      by_contra hn
      exact hmiss ⟨y, hy, subset_closure (connectedComponentIn_subset F x hy), hn⟩
    rw [connectedComponentIn_eq hy]
    exact connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
  have hclopen : IsClopen (connectedComponentIn F x) :=
    ⟨isClosed_componentIn hF hx, hopen⟩
  have hall : connectedComponentIn F x = univ :=
    hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨y, hy⟩ := hproper
  exact hy (connectedComponentIn_subset F x (hall.symm ▸ mem_univ y))

/-- Pull back to a locally connected side domain, then map its component and
frontier back into the ambient space. Injectivity of f is unnecessary. -/
theorem image_component_meets_frontier
    {Z : Type v} [TopologicalSpace Z] [PreconnectedSpace Y] [LocallyConnectedSpace Y]
    {f : Y → Z} (hf : Continuous f) {X : Set Z} (hX : IsClosed X)
    (hproper : ∃ y, f y ∉ X) {x : Z} (hx : x ∈ X ∩ range f) :
    (connectedComponentIn (X ∩ range f) x ∩ frontier X).Nonempty := by
  obtain ⟨a, rfl⟩ := hx.2
  obtain ⟨b, hb, hfront⟩ := component_meets_frontier (hX.preimage hf) hproper hx.1
  refine ⟨f b, ?_, hf.frontier_preimage_subset X hfront⟩
  apply connectedComponentIn_mono (f a) (G := X ∩ range f) ?_
    (hf.continuousOn.image_connectedComponentIn_subset hx.1 ⟨b, hb, rfl⟩)
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨hc, mem_range_self c⟩

end H1F
