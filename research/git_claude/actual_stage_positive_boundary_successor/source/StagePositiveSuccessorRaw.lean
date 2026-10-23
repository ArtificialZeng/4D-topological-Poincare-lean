import StagePositiveSuccessorTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveSuccessorNext
open Set Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualStageSuccessorAdjunction

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : stagePositiveSuccessorTarget) :
  ∀ (T : LevelTree) (n : ℕ),
    -- 1. exact preimage of the successor positive boundary in the old Stage
    stageMap T (Nat.le_succ n) ⁻¹' positiveBoundary T (n+1) = oldPositiveCut T n ∧
    -- 2. exact preimage in every new top block: its original single-block positive boundary
    (∀ w : Vertex T (n+1), stageBlock T (n+1) (n+1) le_rfl w ⁻¹' positiveBoundary T (n+1) =
      ActualReembeddingContract.positiveBoundary (T.sign (n+1) w)) ∧
    -- 3. exact cover
    positiveBoundary T (n+1) = stageMap T (Nat.le_succ n) '' oldPositiveCut T n ∪
      ⋃ w : Vertex T (n+1), stageBlock T (n+1) (n+1) le_rfl w ''
        ActualReembeddingContract.positiveBoundary (T.sign (n+1) w) ∧
    -- 4. the old piece is closed and its restricted map into the new positive boundary is a closed embedding
    IsClosed (oldPositiveCut T n) ∧
    (∃ h : MapsTo (stageMap T (Nat.le_succ n)) (oldPositiveCut T n) (positiveBoundary T (n+1)),
      IsClosedEmbedding (MapsTo.restrict (stageMap T (Nat.le_succ n)) (oldPositiveCut T n)
        (positiveBoundary T (n+1)) h)) ∧
    -- ... and the same for every original child's positive boundary
    (∀ w : Vertex T (n+1), IsClosed (ActualReembeddingContract.positiveBoundary (T.sign (n+1) w)) ∧
      ∃ h : MapsTo (stageBlock T (n+1) (n+1) le_rfl w)
          (ActualReembeddingContract.positiveBoundary (T.sign (n+1) w)) (positiveBoundary T (n+1)),
        IsClosedEmbedding (MapsTo.restrict (stageBlock T (n+1) (n+1) le_rfl w)
          (ActualReembeddingContract.positiveBoundary (T.sign (n+1) w)) (positiveBoundary T (n+1)) h)) := h

end Poincare4D.ActualStagePositiveSuccessorNext

#print axioms Poincare4D.ActualStagePositiveSuccessorNext.exactRaw
