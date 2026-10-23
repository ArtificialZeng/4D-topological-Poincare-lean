import StageConnectingMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageConnectingSpine
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open ActualReembeddingContract ActualCorrectedInfiniteCasson
open CoreFramedTubeBridge FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

theorem raw_stageConnectingSpineTarget :
  ∀ (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1)),
    IsClosedEmbedding (stageConnector T N d hd w) ∧
    IsClosedEmbedding (stageTwoCoreIn T N d hd w) ∧
    (∀ c : ActualCore (T.sign d (T.children d w).1),
      stageTwoCoreIn T N d hd w (adjunctionLower
        (MappingCylinderHomotopy.freeEnd (edgeProjection T d w))
        (mappingCylinderOriginal (edgeProjection T d w) c)) =
          stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1 c.val) ∧
    (∀ c : ActualCore (T.sign (d+1) w),
      stageTwoCoreIn T N d hd w (adjunctionCell (childCoreBoundary (T.sign (d+1) w))
        (MappingCylinderHomotopy.freeEnd (edgeProjection T d w)) c) =
          stageBlock T N (d+1) hd w c.val) ∧
    (∀ (z : CoreCircle (T.kinkCount (d+1) w)) (t : I),
      stageTwoCoreIn T N d hd w (adjunctionLower
        (MappingCylinderHomotopy.freeEnd (edgeProjection T d w))
        (mappingCylinderProduct (edgeProjection T d w) (z,t))) =
      stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1
        (FiniteKinkRetraction.homotopyFun (T.sign d (T.children d w).1)
          (unitInterval.symm t,explicitAttachMap (T.sign d (T.children d w).1)
            (fun _ => T.kinkCount (d+1) w) (T.children d w).2 (z,GlobalPlumbingCore.normalZero)))) ∧
    (∀ a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w),
      stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1
        (explicitAttachMap (T.sign d (T.children d w).1)
          (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a) =
      stageBlock T N (d+1) hd w (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a)) ∧
    range (stageTwoCoreIn T N d hd w) =
      range (stageConnector T N d hd w) ∪ range (stageChildCore T N d hd w) ∧
    range (stageTwoCoreIn T N d hd w) ⊆ connectingSpine T N := by
  exact stageConnectingSpineTarget_holds

end Poincare4D.ActualStageConnectingSpine
#print axioms Poincare4D.ActualStageConnectingSpine.raw_stageConnectingSpineTarget
