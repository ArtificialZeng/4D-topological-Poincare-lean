import StagePositiveSuccessorTarget
import StageNegativeCorner
import StageSuccessorGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveSuccessorProof
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualFiniteStageMappingCylinder ActualStageSuccessorAdjunction ActualFiniteStageOffSeam
open ActualStagePositiveSuccessorNext

/-- `closure (B \ range c) = B \ c '' I` from a closed `B ⊇ range c` and an exact rim law on `range c`. -/
theorem closure_sdiff_range_eq {X A : Type*} [TopologicalSpace X] {B : Set X} (hB : IsClosed B) {c : A → X}
    (hF : range c ⊆ B) {I : Set A} (hrim : ∀ a, c a ∈ closure (B \ range c) ↔ a ∉ I) :
    closure (B \ range c) = B \ c '' I := by
  ext x
  constructor
  · intro hx
    refine ⟨closure_minimal sdiff_subset hB hx,?_⟩
    rintro ⟨a,ha,rfl⟩
    exact (hrim a).mp hx ha
  · rintro ⟨hxB,hxI⟩
    by_cases hxF : x ∈ range c
    · obtain ⟨a,rfl⟩ := hxF
      exact (hrim a).mpr (fun ha => hxI ⟨a,ha,rfl⟩)
    · exact subset_closure ⟨hxB,hxF⟩

theorem not_lt_iff_eq_normalRadius {w : Plane} (hw : ‖w‖ ≤ normalRadius) :
    ‖w‖ = normalRadius ↔ ¬ ‖w‖ < normalRadius :=
  ⟨fun h => by rw [h]; exact lt_irrefl _,fun h => le_antisymm hw (le_of_not_gt h)⟩

/-- The root face's open normal interior. -/
def rootOpen (T : LevelTree) : Set (FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :=
  {a | ‖(a.2 : Plane)‖ < normalRadius}

/-- **Stage positive boundary = retained boundary minus the root face's open normal interior** (all heights). -/
theorem positiveBoundary_eq (T : LevelTree) (m : ℕ) :
    positiveBoundary T m = retainedStageBoundary T m \ stageRootMark T m '' rootOpen T := by
  apply closure_sdiff_range_eq (isClosed_retainedStageBoundary T m)
  · rintro _ ⟨a,rfl⟩
    exact root_whole_mark_mem T m (rootVertex T) a
  · intro a
    exact (ActualStageNegativeCornerProof.rootMark_mem_positiveBoundary_iff T m a).trans
      (not_lt_iff_eq_normalRadius (mem_closedBall_zero_iff.mp a.2.2))

/-- **Block positive boundary = the block's incoming-kept boundary** (open normal interior of the mark removed). -/
theorem blockPositive_eq {m : ℕ} (sign : Fin m → Bool) :
    ActualReembeddingContract.positiveBoundary sign = incomingKept sign := by
  apply closure_sdiff_range_eq (FiniteKinkBoundary.isClosed_boundarySet sign)
  · rintro _ ⟨a,rfl⟩
    exact corrected_mem_boundary sign a
  · intro a
    exact (ActualStageNegativeCornerProof.block_rim_iff sign a).trans
      (not_lt_iff_eq_normalRadius (mem_closedBall_zero_iff.mp a.2.2))

end Poincare4D.ActualStagePositiveSuccessorProof
