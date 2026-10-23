import StageSuccessorGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSuccessorAdjunction
open Set Topology Function ContinuousMap
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower ActualCorrectedInfiniteCasson

theorem isQuotientMap_fold (T : LevelTree) (n : ℕ) :
    IsQuotientMap (fold T n) :=
  (fold T n).continuous.isClosedMap.isQuotientMap
    (fold T n).continuous (surjective_fold T n)

/-- The original uncapped successor Stage, with literal whole-torus attachments. -/
def successorHomeomorph (T : LevelTree) (n : ℕ) :
    SuccessorAttachment T n ≃ₜ Stage T (n+1) :=
  adjunctionHomeomorphOfFibers (nextMark T n) (nextAttach T n) (fold T n)
    (isQuotientMap_fold T n) (injective_newIn T n)
    (isClosedEmbedding_stageMap T (Nat.le_succ n)).injective (fold_cross T n)

@[simp] theorem successorHomeomorph_cell (T : LevelTree) (n : ℕ)
    (w : Vertex T (n+1)) p :
    successorHomeomorph T n (adjunctionCell (nextMark T n) (nextAttach T n) ⟨w,p⟩) =
      stageBlock T (n+1) (n+1) le_rfl w p := rfl

@[simp] theorem successorHomeomorph_lower (T : LevelTree) (n : ℕ) (x : Stage T n) :
    successorHomeomorph T n (adjunctionLower (i := nextMark T n) (nextAttach T n) x) =
      stageMap T (Nat.le_succ n) x := rfl

theorem actualStageSuccessorAdjunctionTarget_holds :
    actualStageSuccessorAdjunctionTarget := by
  intro T n
  exact ⟨injective_nextAttach T n, successorHomeomorph T n,
    successorHomeomorph_cell T n, successorHomeomorph_lower T n⟩

#print axioms actualStageSuccessorAdjunctionTarget_holds
end Poincare4D.ActualStageSuccessorAdjunction
