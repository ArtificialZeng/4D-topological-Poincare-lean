import StageRetainedBoundaryCore
import StageRetainedBoundaryRawType

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageRetainedBoundary
open Set Metric Topology Function GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson CoreFramedTubeBridge

theorem stageRetainedBoundaryTarget_holds : stageRetainedBoundaryTarget := by
  intro T N
  exact ⟨isClosed_retainedStageBoundary T N,preimage_retainedStageBoundary T N,
    stageBlock_mem_iff T N,seam_mem_iff T N,zeroStage_boundary_iff T⟩

theorem stageRetainedBoundary_raw : rawTarget := stageRetainedBoundaryTarget_holds

/-- Every original root marking parameter remains; this is the entire solid
torus, not only its rim or its core circle. -/
theorem root_whole_mark_mem (T : LevelTree) (N : ℕ) (v : Vertex T 0)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 v)) :
    stageBlock T N 0 (Nat.zero_le N) v (FiniteCorrectedOuterMark.correctedMark (T.sign 0 v) a)
      ∈ retainedStageBoundary T N := by
  rw [stageBlock_mem_iff]
  exact ⟨corrected_mem_boundary _ a,fun h => False.elim (h rfl),
    fun _ => corrected_mem_keptParent _ _ a⟩

/-- A terminal port has no child attached yet; even its normal INTERIOR is
retained. This prevents silently treating the finite prefix as capped. -/
theorem terminal_whole_port_mem (T : LevelTree) (N : ℕ) (v : Vertex T N)
    (k : Fin (T.kinkCount N v)) (r : ℕ) (a : FiniteKinkPorts.OuterTorus r) :
    stageBlock T N N le_rfl v (explicitAttachMap (T.sign N v) (fun _ => r) k a)
      ∈ retainedStageBoundary T N := by
  rw [stageBlock_mem_iff]
  exact ⟨explicitAttachMap_mem_boundary (T.sign N v) (fun _ => r) k a,
    fun _ => explicit_mem_incoming (T.sign N v) (fun _ => r) k a,
    fun h => False.elim (lt_irrefl N h)⟩

#print axioms stageRetainedBoundaryTarget_holds
#print axioms stageRetainedBoundary_raw
#print axioms root_whole_mark_mem
#print axioms terminal_whole_port_mem
end Poincare4D.ActualStageRetainedBoundary
