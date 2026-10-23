import StagePositiveBlockCoverTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveBlockCoverNext
open Set Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : stagePositiveBlockCoverTarget) :
  ∀ (T : LevelTree) (N : ℕ),
    -- 1. exact per-block preimage
    (∀ (d : ℕ) (hd : d ≤ N) (v : Vertex T d),
      stageBlock T N d hd v ⁻¹' positiveBoundary T N = localPositivePiece T N d v) ∧
    -- 2. exact finite cover by the original block pieces
    positiveBoundary T N = ⋃ d : Fin (N+1), ⋃ v : Vertex T d,
      stageBlock T N d (Nat.le_of_lt_succ d.isLt) v '' localPositivePiece T N d v ∧
    -- 3. compact closed pieces, closed restricted embeddings into the SAME Stage positive boundary
    (∀ (d : ℕ) (hd : d ≤ N) (v : Vertex T d),
      IsCompact (localPositivePiece T N d v) ∧ IsClosed (localPositivePiece T N d v) ∧
      ∃ h : MapsTo (stageBlock T N d hd v) (localPositivePiece T N d v) (positiveBoundary T N),
        IsClosedEmbedding (MapsTo.restrict (stageBlock T N d hd v) (localPositivePiece T N d v)
          (positiveBoundary T N) h)) := h

end Poincare4D.ActualStagePositiveBlockCoverNext

#print axioms Poincare4D.ActualStagePositiveBlockCoverNext.exactRaw
