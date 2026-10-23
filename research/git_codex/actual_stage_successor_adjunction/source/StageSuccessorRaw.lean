import StageSuccessorTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSuccessorAdjunction
open Set Topology Function ContinuousMap DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower ActualCorrectedInfiniteCasson

def exactSuccessorStatement : Prop :=
  ∀ (T : LevelTree) (n : ℕ),
    Injective (nextAttach T n) ∧
    ∃ e : SuccessorAttachment T n ≃ₜ Stage T (n+1),
      (∀ (w : Vertex T (n+1)) p,
        e (adjunctionCell (nextMark T n) (nextAttach T n) ⟨w,p⟩) =
          stageBlock T (n+1) (n+1) le_rfl w p) ∧
      (∀ x : Stage T n,
        e (adjunctionLower (i := nextMark T n) (nextAttach T n) x) =
          stageMap T (Nat.le_succ n) x)
example : exactSuccessorStatement = actualStageSuccessorAdjunctionTarget := rfl
end Poincare4D.ActualStageSuccessorAdjunction
