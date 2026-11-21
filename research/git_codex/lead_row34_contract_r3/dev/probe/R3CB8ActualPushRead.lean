import R3CCollarPushWitness

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 450000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open PlacementContractR3 Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row34R3 (actualCollarTorusPush radialTorusTrack radialTorusTrack_initial
  CollarTorusPush last_torus_physicalBoundary)

private theorem actualPush_has_time {Q T : LevelTree} (S : SmoothStage Q 3) (I : InternalTower Q 3 T 3)
    (a : PortIndex Q 3) :
    ∃ t : unitInterval, ∀ p, (actualCollarTorusPush S I a).inward p =
      radialTorusTrack Q 3 3 le_rfl a (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num) (t,p) := by
  simp only [CollarTorusPush.inward,actualCollarTorusPush,ContinuousMap.comp_apply]
  exact ⟨_,fun _ => rfl⟩

/-- The endpoint used by the frozen correction record is on the literal
radial ray at one common strictly positive time. -/
theorem actualPush_has_positive_time {Q T : LevelTree} (S : SmoothStage Q 3)
    (I : InternalTower Q 3 T 3) (a : PortIndex Q 3) :
    ∃ t : unitInterval, 0 < (t : ℝ) ∧ ∀ p, (actualCollarTorusPush S I a).inward p =
      radialTorusTrack Q 3 3 le_rfl a (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num) (t,p) := by
  obtain ⟨t,ht⟩ := actualPush_has_time S I a
  refine ⟨t,?_ ,ht⟩
  by_contra hn
  have he : t = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) t.property.1)
  let p : S1 × S1 := (one,one)
  have hb := ht p
  rw [he,radialTorusTrack_initial] at hb
  exact (actualCollarTorusPush S I a).off_boundary 1 (by norm_num) p
    (hb.symm ▸ last_torus_physicalBoundary Q 3 a p)

end Poincare4D.Row34R31
