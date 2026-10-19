import Poincare4D.FlatCellBasis

/-!
The ambient interior and frontier of an actual chart closed cell. These
identities identify coordinate spheres with genuine ambient boundaries.
-/

namespace Poincare4D.FlatCellTopology

open Set Metric Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

omit [ProperSpace E] [T2Space X] in
/-- A whole-space open chart preserves the interior of its unit closed cell. -/
theorem interior_chart_closedBall {φ : E → X} (hφ : IsOpenEmbedding φ) :
    interior (φ '' closedBall 0 1) = φ '' ball 0 1 := by
  have hpre : φ ⁻¹' interior (φ '' closedBall 0 1) = ball 0 1 := by
    rw [hφ.isOpenMap.preimage_interior_eq_interior_preimage hφ.continuous,
      preimage_image_eq _ hφ.injective, interior_closedBall _ one_ne_zero]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := interior_subset hx
    exact ⟨v, hpre ▸ hx, rfl⟩
  · rw [← interior_closedBall (0 : E) one_ne_zero]
    exact hφ.isOpenMap.image_interior_subset _

/-- Compactness of the closed chart ball excludes any extra frontier outside
the chart. Its genuine ambient boundary is exactly its coordinate sphere. -/
theorem frontier_chart_closedBall {φ : E → X} (hφ : IsOpenEmbedding φ) :
    frontier (φ '' closedBall 0 1) = φ '' sphere 0 1 := by
  have hclosed : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  have hpre : φ ⁻¹' frontier (φ '' closedBall 0 1) = sphere 0 1 := by
    rw [hφ.isOpenMap.preimage_frontier_eq_frontier_preimage hφ.continuous,
      preimage_image_eq _ hφ.injective, frontier_closedBall _ one_ne_zero]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := hclosed.closure_eq ▸ frontier_subset_closure hx
    exact ⟨v, hpre ▸ hx, rfl⟩
  · rintro x ⟨v, hv, rfl⟩
    change v ∈ φ ⁻¹' frontier (φ '' closedBall 0 1)
    rwa [hpre]

end Poincare4D.FlatCellTopology
