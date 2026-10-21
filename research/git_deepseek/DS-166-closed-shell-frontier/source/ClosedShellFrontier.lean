/-
Copyright (c) 2026 DeepSeek. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Closed-shell frontier identities

Elementary set topology for a closed set `A` and a closed regular domain `B`
with `closure (interior B) = B`.  The shell is defined literally as
`A \ interior B`, without reference to its desired frontier.  These generic
identities are the frontier input for the actual finite shell between two
literal physical end markings of the same original `W`; the geometric
hypotheses and the actual-space instantiation are supplied by the consumer.
-/
import Mathlib.Topology.Closure

namespace Poincare4D.ClosedShellFrontier

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- The shell `A \ interior B` of a closed set `A` cut by the open interior of
`B` is closed. -/
theorem shell_closed (hA : IsClosed A) : IsClosed (A \ interior B) := by
  have h : A \ interior B = A ∩ (interior B)ᶜ := rfl
  rw [h]
  exact hA.inter isOpen_interior.isClosed_compl

/-- For a regular-closed `B`, the interior of the shell `A \ interior B` is
`interior A \ B`. -/
theorem interior_shell (hB : closure (interior B) = B) :
    interior (A \ interior B) = interior A \ B := by
  have h : A \ interior B = A ∩ (interior B)ᶜ := rfl
  rw [h, interior_inter, interior_compl, hB]
  rfl

/-- The frontier of the closed shell is the union of the frontiers of `A` and
`B`, under the actual nesting hypothesis `B ⊆ interior A`. -/
theorem frontier_shell (hA : IsClosed A) (hB : closure (interior B) = B)
    (hBA : B ⊆ interior A) :
    frontier (A \ interior B) = frontier A ∪ frontier B := by
  have hBclosed : IsClosed B := hB ▸ isClosed_closure
  have hshellclosed : IsClosed (A \ interior B) := shell_closed hA
  rw [hshellclosed.frontier_eq, interior_shell hB, hA.frontier_eq,
    hBclosed.frontier_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨⟨hxA, hxintB⟩, hxnot⟩
    by_cases hxintA : x ∈ interior A
    · by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxB, hxintB⟩
      · exact (hxnot ⟨hxintA, hxB⟩).elim
    · exact Or.inl ⟨hxA, hxintA⟩
  · rintro (⟨hxA, hxintA⟩ | ⟨hxB, hxintB⟩)
    · refine ⟨⟨hxA, ?_⟩, ?_⟩
      · intro hxintB
        exact hxintA (hBA (interior_subset hxintB))
      · exact fun h => hxintA h.1
    · refine ⟨⟨interior_subset (hBA hxB), hxintB⟩, ?_⟩
      exact fun h => h.2 hxB

/-- The frontier of `A` and the frontier of a regular-closed `B` nested in
`interior A` are disjoint. -/
theorem disjoint_shell_boundaries (hA : IsClosed A)
    (hB : closure (interior B) = B) (hBA : B ⊆ interior A) :
    Disjoint (frontier A) (frontier B) := by
  have hBclosed : IsClosed B := hB ▸ isClosed_closure
  rw [Set.disjoint_left]
  intro x hxFA hxFB
  rw [hA.frontier_eq] at hxFA
  rw [hBclosed.frontier_eq] at hxFB
  exact hxFA.2 (hBA hxFB.1)

end Poincare4D.ClosedShellFrontier
