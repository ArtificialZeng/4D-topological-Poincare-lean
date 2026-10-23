import StageStarTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageStarNeighborhood
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge

def rawTarget : Prop :=
  ∀ (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d),
    ∃ E : C(Star T d v,Stage T N),
      IsClosedEmbedding E ∧
      (∀ k p, E (adjunctionCell (correctedChildMark (childSigns T d v))
        (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap (T.sign d v) (childCounts T d v)))
          ⟨k,p⟩) = stageBlock T N (d+1) hd (childVertex T d v k) p) ∧
      (∀ p, E (adjunctionLower (i := correctedChildMark (childSigns T d v))
        (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap (T.sign d v) (childCounts T d v))) p) =
          stageBlock T N d (le_trans (Nat.le_succ d) hd) v p) ∧
      IsOpen (starOpenSet T N d v) ∧ starOpenSet T N d v ⊆ range E ∧
      IsOpenEmbedding (fun x : E ⁻¹' starOpenSet T N d v => E x.val) ∧
      (∀ a : FiniteKinkMarkedAttachment.Trace (childCounts T d v),
        stageBlock T N (d+1) hd (childVertex T d v a.1)
          (FiniteCorrectedOuterMark.correctedMark (childSigns T d v a.1) a.2) ∈ starOpenSet T N d v) ∧
      (∀ x : Star T d v, E x ∈ starOpenSet T N d v →
        (E x ∈ retainedStageBoundary T N ↔
          x ∈ ActualCorrectedAttachmentBoundary.retainedBoundary
            (T.sign d v) (childCounts T d v) (childSigns T d v)))


theorem raw_exact : rawTarget = starNeighborhoodTarget := rfl
end Poincare4D.ActualStageStarNeighborhood
