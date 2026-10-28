import OriginalImmersionCapPairMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalImmersionCapPair
open Set Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)

/-- Every actual mixed source pair is strictly inside BOTH disks. This is the
boundary control needed before local changes near the finite intersection set;
no transversality or Whitney disk is inferred from finiteness. -/
theorem mixed_pair_away_from_boundaries
    (T : LevelTree) (w : Vertex T 2)
    (g cap : ℂ → ieSet T (T.children 1 w).1) (a : ℝ)
    (hband : ∀ z : ℂ, 1-a≤‖z‖ → ‖z‖≤1 →
      ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ))
    (hboundary : Disjoint (cap '' closedBall (0:ℂ) 1)
      (g '' sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))))
    (p : ℂ × ℂ)
    (hp : p.1∈closedBall (0:ℂ) 1 ∧ p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧
      cap p.1=g p.2) :
    ‖p.1‖ < 1-a ∧ ‖p.2‖ < (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) := by
  constructor
  · apply lt_of_not_ge
    intro hx
    exact hband p.1 hx (mem_closedBall_zero_iff.mp hp.1) ⟨p.2,hp.2.1⟩ hp.2.2
  · by_contra h
    have hy := mem_closedBall_zero_iff.mp hp.2.1
    have hnorm : ‖p.2‖ = (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) :=
      le_antisymm hy (le_of_not_gt h)
    have hs : p.2∈sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) :=
      by simpa [Metric.mem_sphere] using hnorm
    exact Set.disjoint_left.mp hboundary ⟨p.1,hp.1,rfl⟩ ⟨p.2,hs,hp.2.2.symm⟩

end Poincare4D.ActualOriginalImmersionCapPair
#print axioms Poincare4D.ActualOriginalImmersionCapPair.mixed_pair_away_from_boundaries
