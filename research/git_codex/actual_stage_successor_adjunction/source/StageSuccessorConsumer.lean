import StageSuccessorMain
import StageSuccessorRaw
import StageConnectingResident

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSuccessorAdjunction
open Set Topology Function ContinuousMap DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower ActualCorrectedInfiniteCasson CoreFramedTubeBridge

theorem original_successor_attachment :
    ∀ (T : LevelTree) (n : ℕ),
      Injective (nextAttach T n) ∧
      ∃ e : SuccessorAttachment T n ≃ₜ Stage T (n+1),
        (∀ (w : Vertex T (n+1)) p,
          e (adjunctionCell (nextMark T n) (nextAttach T n) ⟨w,p⟩) =
            stageBlock T (n+1) (n+1) le_rfl w p) ∧
        (∀ x : Stage T n,
          e (adjunctionLower (i := nextMark T n) (nextAttach T n) x) =
            stageMap T (Nat.le_succ n) x) :=
  actualStageSuccessorAdjunctionTarget_holds

/-- Every old original block point has its original successor marking. -/
theorem original_old_block (T : LevelTree) (n d : ℕ) (hd : d ≤ n)
    (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    successorHomeomorph T n
      (adjunctionLower (i := nextMark T n) (nextAttach T n) (stageBlock T n d hd v p)) =
    stageBlock T (n+1) d (hd.trans (Nat.le_succ n)) v p := rfl

/-- Literal whole normal parameter, including the closed disk boundary. -/
theorem original_whole_seam (T : LevelTree) (n : ℕ)
    (w : Vertex T (n+1)) (a : FiniteKinkPorts.OuterTorus (T.kinkCount (n+1) w)) :
    successorHomeomorph T n
      (adjunctionCell (nextMark T n) (nextAttach T n)
        ⟨w,FiniteCorrectedOuterMark.correctedMark (T.sign (n+1) w) a⟩) =
    successorHomeomorph T n
      (adjunctionLower (i := nextMark T n) (nextAttach T n) (nextAttach T n ⟨w,a⟩)) :=
  next_coherence T n ⟨w,a⟩

/-- The inverse is also tied to the same original new block, not just setwise range. -/
theorem original_inverse_new_block (T : LevelTree) (n : ℕ)
    (w : Vertex T (n+1)) (p : FiniteKinkPlumbing.Space (T.sign (n+1) w)) :
    (successorHomeomorph T n).symm (stageBlock T (n+1) (n+1) le_rfl w p) =
      adjunctionCell (nextMark T n) (nextAttach T n) ⟨w,p⟩ := by
  apply (successorHomeomorph T n).injective
  simp

/-- The actual all-positive one-branch tree, giving a nonempty two-block input. -/
theorem actual_one_branch_resident :
    Nonempty (SuccessorAttachment ActualStageConnectingSpine.oneBranch 0 ≃ₜ
      Stage ActualStageConnectingSpine.oneBranch 1) :=
  ⟨successorHomeomorph ActualStageConnectingSpine.oneBranch 0⟩

#print axioms original_successor_attachment
#print axioms actual_one_branch_resident
end Poincare4D.ActualStageSuccessorAdjunction
