import B2SManifoldCurveBoundaryRank
import B2SInteriorManifoldRankConsumer

open Set Metric

namespace Poincare4D.B2S

/-- The radial disk for every original arbitrary-manifold disk input. -/
theorem literal_b2s5_disk : B2S5Disk := by
  unfold B2S5Disk
  intro L _ _ _ _ _ D
  obtain ⟨g,N,_,hg,hN,hSN,_,_,_,_,hBoundary,hTrack,_,hRank⟩ :=
    exists_manifold_disk_avoiding_with_boundary_rank D univ isOpen_univ (subset_univ _)
  exact radial_disk_of_manifold_rank_repair D g hg hBoundary hTrack N hN hSN hRank

end Poincare4D.B2S
