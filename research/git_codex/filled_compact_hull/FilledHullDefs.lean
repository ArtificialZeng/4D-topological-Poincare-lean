import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.LocallyCompact

noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.FilledCompactHull
variable {X : Type*} [TopologicalSpace X]

/-- Absorb exactly the complementary components with compact closure.
Points of K are included because their complement component is empty. -/
def filledHull (K : Set X) : Set X :=
  {x | IsCompact (closure (connectedComponentIn Kᶜ x))}

theorem subset_filledHull (K : Set X) : K ⊆ filledHull K := by
  intro x hx
  change IsCompact (closure (connectedComponentIn Kᶜ x))
  rw [connectedComponentIn_eq_empty (show x ∉ Kᶜ by simpa using hx), closure_empty]
  exact isCompact_empty

theorem mem_compl_filledHull_iff {K : Set X} {x : X} :
    x ∈ (filledHull K)ᶜ ↔
      x ∈ Kᶜ ∧ ¬ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  constructor
  · intro hx
    exact ⟨fun h => hx (subset_filledHull K h), hx⟩
  · exact fun h => h.2

theorem filledHull_constant_on_component {K : Set X} {x y : X}
    (hy : y ∈ connectedComponentIn Kᶜ x) :
    (y ∈ filledHull K ↔ x ∈ filledHull K) := by
  change IsCompact (closure (connectedComponentIn Kᶜ y)) ↔
    IsCompact (closure (connectedComponentIn Kᶜ x))
  rw [connectedComponentIn_eq hy]

theorem component_subset_filledHull {K : Set X} {x : X}
    (hx : x ∈ filledHull K) : connectedComponentIn Kᶜ x ⊆ filledHull K := by
  intro y hy
  exact (filledHull_constant_on_component hy).mpr hx

theorem component_subset_compl_filledHull {K : Set X} {x : X}
    (hx : x ∈ (filledHull K)ᶜ) :
    connectedComponentIn Kᶜ x ⊆ (filledHull K)ᶜ := by
  intro y hy hfy
  exact hx ((filledHull_constant_on_component hy).mp hfy)

theorem filledHull_isClosed [LocallyConnectedSpace X] {K : Set X}
    (hK : IsClosed K) : IsClosed (filledHull K) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxK : x ∈ Kᶜ := (mem_compl_filledHull_iff.mp hx).1
  exact Filter.mem_of_superset
    ((hK.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hxK))
    (component_subset_compl_filledHull hx)

theorem component_after_filling {K : Set X} {x : X}
    (hx : x ∈ (filledHull K)ᶜ) :
    connectedComponentIn (filledHull K)ᶜ x = connectedComponentIn Kᶜ x := by
  apply Subset.antisymm
  · exact connectedComponentIn_mono x (fun y hy hKy => hy (subset_filledHull K hKy))
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ((mem_compl_filledHull_iff.mp hx).1))
      (component_subset_compl_filledHull hx)

theorem component_after_filling_noncompact {K : Set X} {x : X}
    (hx : x ∈ (filledHull K)ᶜ) :
    ¬ IsCompact (closure (connectedComponentIn (filledHull K)ᶜ x)) := by
  rw [component_after_filling hx]
  exact (mem_compl_filledHull_iff.mp hx).2

/-- Filling already removes all relatively compact complementary components. -/
theorem filledHull_idempotent (K : Set X) : filledHull (filledHull K) = filledHull K := by
  apply Subset.antisymm
  · intro x hx
    by_contra hnot
    exact component_after_filling_noncompact hnot hx
  · exact subset_filledHull (filledHull K)

theorem filledHull_eq_union_compact_component_closures [LocallyConnectedSpace X]
    {K : Set X} (hK : IsClosed K) :
    filledHull K = K ∪ ⋃ (x : X) (_ : x ∈ Kᶜ)
      (_ : IsCompact (closure (connectedComponentIn Kᶜ x))),
      closure (connectedComponentIn Kᶜ x) := by
  apply Subset.antisymm
  · intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxK,
        mem_iUnion.mpr ⟨hx, subset_closure (mem_connectedComponentIn hxK)⟩⟩⟩)
  · rintro x (hx | hx)
    · exact subset_filledHull K hx
    · rcases mem_iUnion.mp hx with ⟨y, hy⟩
      rcases mem_iUnion.mp hy with ⟨_, hy⟩
      rcases mem_iUnion.mp hy with ⟨hcomp, hy⟩
      exact closure_minimal (component_subset_filledHull hcomp) (filledHull_isClosed hK) hy

/-- Enlarging the compactum can only enlarge its filled hull. This is used
when passing to a cofinal controlled exhaustion, without replacing old levels. -/
theorem filledHull_mono {K L : Set X} (hKL : K ⊆ L) : filledHull K ⊆ filledHull L := by
  intro x hx
  exact hx.of_isClosed_subset isClosed_closure
    (closure_mono (connectedComponentIn_mono x (compl_subset_compl.mpr hKL)))

end Poincare4D.FilledCompactHull
