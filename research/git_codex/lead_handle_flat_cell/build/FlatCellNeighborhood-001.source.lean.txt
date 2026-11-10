import ChartPlaneFlat
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
set_option autoImplicit false
namespace Poincare4D.FlatCellNeighborhood
open Set Metric Topology Function Real
open Poincare4D.BingShrinking

/-- Compress the whole model space into any open neighborhood of its closed unit ball,
while still mapping that entire ball onto itself. -/
theorem exists_compression {U : Set E4} (hU : IsOpen U)
    (hBU : closedBall (0 : E4) 1 ⊆ U) :
    ∃ f : E4 → E4, IsOpenEmbedding f ∧ range f ⊆ U ∧
      f '' closedBall (0 : E4) 1 = closedBall (0 : E4) 1 := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : E4) 1).exists_thickening_subset_open hU hBU
  rw [thickening_closedBall hδ zero_le_one] at hsub
  let ε : ℝ := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  let M : ℝ := 2 / ε
  have hM : 0 < M := div_pos two_pos hε
  have heq : 1 / M ^ 2 = ε ^ 2 / 4 := by
    dsimp [M]
    field_simp
    <;> ring
  have hK : √(1 + 1 / M ^ 2) < 1 + δ := by
    rw [Real.sqrt_lt (by positivity) (by linarith : 0 ≤ 1 + δ)]
    rw [heq]
    nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_left hε1 hε.le]
  refine ⟨compress M, ?_, ?_, ?_⟩
  · exact IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_compress M) (injective_compress hM) (isOpenMap_compress hM)
  · rintro _ ⟨x, rfl⟩
    apply hsub
    rw [mem_ball_zero_iff, add_comm δ 1]
    exact (norm_compress_lt hM x).trans hK
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_closedBall_zero_iff.mpr ((norm_compress_le_one_iff hM x).mpr
        (mem_closedBall_zero_iff.mp hx))
    · intro y hy
      obtain ⟨x, hx⟩ := exists_compress_eq hM (mem_closedBall_zero_iff.mp hy)
      exact ⟨x, mem_closedBall_zero_iff.mpr ((norm_compress_le_one_iff hM x).mp
        (hx ▸ mem_closedBall_zero_iff.mp hy)), hx⟩

end Poincare4D.FlatCellNeighborhood
