import A9XNegativeTrackLocality4
import R3CRadialTrack
import R3CB4ExtendedCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option linter.style.haveILetI false
open Set Topology Metric
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem strictStageRead_off_physicalBoundary {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (x : strictStrip) :
    strictStageRead a x ∉ physicalBoundary Q 2 := by
  letI := S.charts
  letI := S.manifold
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  have hq := nativeStageCoord_mem a x
  have h := φ.map_source (hsrc.symm ▸ hq)
  rw [hφ _ hq,← strictStageRead_blockChart a x] at h
  exact Row34R3.not_physicalBoundary_of_euclideanChart S φ.toOpenPartialHomeomorph h

theorem negativeCoreTrack_off_physicalBoundary {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (z : Plane) :
    (negativeCoreTrack a hs (m,z)).val ∉ physicalBoundary Q 2 := by
  obtain h | ⟨x,_,hx,_,_,_⟩ := negativeCoreTrack_fixed_or_inner a hs m z
  · rw [h]
    apply Disjoint.notMem_of_mem_left (Row34R3.extendedCoreSet_off_physicalBoundary Q a)
    rw [← actualExtendedCore_image Q a]
    exact ⟨actualExtendedCore Q a z,mem_range_self z,rfl⟩
  · rw [hx]
    exact strictStageRead_off_physicalBoundary S a x

end Poincare4D.A9X
