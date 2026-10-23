import StageRetainedBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageRetainedBoundary
open Set Metric Topology Function GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson CoreFramedTubeBridge

def rawTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ),
    IsClosed (retainedStageBoundary T N) ∧
    (stageQuotient T N ⁻¹' retainedStageBoundary T N = keptPrefix T N) ∧
    (∀ (d : ℕ) (hd : d ≤ N) (v : Vertex T d) p,
      stageBlock T N d hd v p ∈ retainedStageBoundary T N ↔ p ∈ keptBlock T N d v) ∧
    (∀ (d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1))
      (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)),
      stageBlock T N (d+1) hd w (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a)
        ∈ retainedStageBoundary T N ↔ ‖(a.2 : Plane)‖ = normalRadius) ∧
    (∀ (v : Vertex T 0) p,
      stageBlock T 0 0 le_rfl v p ∈ retainedStageBoundary T 0 ↔
        p ∈ FiniteKinkBoundary.boundarySet (T.sign 0 v))


theorem rawTarget_exact : rawTarget = stageRetainedBoundaryTarget := rfl
end Poincare4D.ActualStageRetainedBoundary
