import StageTwoCoreEmbedding

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageConnectingSpine
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open ActualReembeddingContract ActualCorrectedInfiniteCasson
open CoreFramedTubeBridge FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

theorem stageConnectingSpineTarget_holds : stageConnectingSpineTarget := by
  intro T N d hd w
  exact ⟨isClosedEmbedding_stageConnector T N d hd w,
    isClosedEmbedding_stageTwoCoreIn T N d hd w,
    fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    complete_corrected_seam T N d hd w,
    range_stageTwoCoreIn T N d hd w,stageTwoCoreIn_mem_spine T N d hd w⟩

/-- Each actual connector retains the original core end and the actual child boundary end. -/
theorem actual_connector_endpoints (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) (z : CoreCircle (T.kinkCount (d+1) w)) :
    stageConnector T N d hd w (mappingCylinderProduct (edgeProjection T d w) (z,0)) =
      stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1
        (edgeProjection T d w z).val ∧
    stageConnector T N d hd w (mappingCylinderProduct (edgeProjection T d w) (z,1)) =
      stageChildCore T N d hd w (childCoreBoundary (T.sign (d+1) w) z) := by
  constructor
  · rw [mappingCylinder_seam]
    rfl
  · exact (stageConnector_seam T N d hd w z).symm

/-- Increasing the finite truncation does not change any connecting-cylinder point. -/
theorem stageMap_connector (T : LevelTree) {N M : ℕ} (hNM : N ≤ M)
    (d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1)) (x : EdgeConnector T d w) :
    stageMap T hNM (stageConnector T N d hd w x) =
      stageConnector T M d (hd.trans hNM) w x := by
  change stageMap T hNM (stageBlock T N d _ _ _) = stageBlock T M d _ _ _
  exact stageMap_block T hNM d _ _ _

/-- Nor does it change the actual two-core quotient or its original seam. -/
theorem stageMap_twoCore (T : LevelTree) {N M : ℕ} (hNM : N ≤ M)
    (d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1)) (x : TwoCoreSpine T d w) :
    stageMap T hNM (stageTwoCoreIn T N d hd w x) =
      stageTwoCoreIn T M d (hd.trans hNM) w x := by
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  rcases x with c | x
  · exact stageMap_block T hNM (d+1) hd w c.val
  · exact stageMap_connector T hNM d hd w x

end Poincare4D.ActualStageConnectingSpine
#print axioms Poincare4D.ActualStageConnectingSpine.stageConnectingSpineTarget_holds
#print axioms Poincare4D.ActualStageConnectingSpine.actual_connector_endpoints
