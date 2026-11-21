import A9XDiskRegular6
import A9XCrossingsReduction6
import A9XJoinSpec5
import A9XLiteralContact5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteKinkPorts (Label center outerRadius)
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockSum)
open ThreeStageSmoothAtlas (diskSource blockMap)

private theorem literalExterior_read_parent {Q : LevelTree} (a : PortIndex Q 1)
    (z : coreExterior (outerRadius (childCount Q 1 a))) :
    ∃ q : FiniteKinkPlumbing.Space (Q.sign 1 a.1),
      (actualExtendedCore Q a z.val).val = blockIn Q 2 1 one_le_two a.1 q :=
  ⟨_,corePlaneMapStage_cylinder (FiniteKinkPorts.outerRadius_pos _) (extendedCoreDiskStage Q a)
    (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) z⟩

theorem joinedCore_exterior_read_parent {Q : LevelTree} (a : PortIndex Q 1) (z : Plane)
    (hz : outerRadius (childCount Q 1 a) ≤ ‖z‖) :
    ∃ q : FiniteKinkPlumbing.Space (Q.sign 1 a.1),
      (joinedCore a z).val = blockIn Q 2 1 one_le_two a.1 q := by
  obtain h | ⟨j,u,s,_,hw,_⟩ := joinTrack_baseline_or_ordinary a 1 z
  · have hh := congrArg Subtype.val h
    rw [show (joinedCore a z).val = (joinTrack a (1,z)).val from rfl,hh]
    by_cases hb : Q.sign 1 a.1 a.2 = true
    · rw [coreJoinBaseline,dite_eq_left hb]
      obtain he | ⟨x,y,hx,hy,hx',hy'⟩ := negativeCoreTrack_fixed_or_inner a hb 1 z
      · rw [he]
        exact literalExterior_read_parent a ⟨z,hz⟩
      · exact ⟨_,hx.trans (strictStageRead_blockChart a x)⟩
    · rw [coreJoinBaseline,dite_eq_right hb]
      exact literalExterior_read_parent a ⟨z,hz⟩
  · let q := closedPortMap (Q.sign 1 a.1) (ordinaryPort a j) (ordinaryMotionPoint a j 1 u s)
    exact ⟨q,hw⟩

theorem joinedCore_diskInterior_read_child {Q : LevelTree} (a : PortIndex Q 1) (z : Plane)
    (hz : ‖z‖ < outerRadius (childCount Q 1 a)) :
    let v := (Q.children 1).symm a
    ∃ q : ThreeStageSmoothAtlas.blockInterior (Q.sign 2 v),
      (joinedCore a z).val = blockIn Q 2 2 le_rfl v q.val := by
  let v := (Q.children 1).symm a
  let d : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨z,mem_closedBall_zero_iff.mpr hz.le⟩
  have hd := joinTrack_disk a 1 d
  change ∃ q : ThreeStageSmoothAtlas.blockInterior (Q.sign 2 v),
    (joinTrack a (1,d.val)).val = blockIn Q 2 2 le_rfl v q.val
  rw [hd]
  by_cases h : ∃ j : Label (childCount Q 1 a), dist z (center j) ≤ portRadius
  · obtain ⟨j,hj⟩ := h
    have hp : (z,0) ∈ diskSource j :=
      ⟨hj.trans_lt (by norm_num [portRadius]),by norm_num [normalRadius]⟩
    exact ⟨blockMap (Q.sign 2 v) (some j) ⟨(z,0),hp⟩,congrArg (blockIn Q 2 2 le_rfl v)
      (coreDisk_in_port_coordinates (Q.sign 2 v) j z hp)⟩
  · have hp : (z,0) ∈ FiniteNormalGerms.outsideSource (childCount Q 1 a) :=
      ⟨⟨hz,fun j => lt_of_not_ge fun hj => h ⟨j,hj⟩⟩,by norm_num [normalRadius]⟩
    exact ⟨blockMap (Q.sign 2 v) none ⟨(z,0),hp⟩,congrArg (blockIn Q 2 2 le_rfl v)
      (coreDisk_in_outside_coordinates (Q.sign 2 v) z hp)⟩

/-- A strict child-disk point never meets a point on the closed exterior. -/
theorem joinedCore_diskInterior_ne_exterior {Q : LevelTree} (a : PortIndex Q 1)
    (x y : Plane) (hx : ‖x‖ < outerRadius (childCount Q 1 a))
    (hy : outerRadius (childCount Q 1 a) ≤ ‖y‖) :
    joinedCore a x ≠ joinedCore a y := by
  obtain ⟨q,hq⟩ := joinedCore_diskInterior_read_child a x hx
  obtain ⟨p,hp⟩ := joinedCore_exterior_read_parent a y hy
  intro he
  have h := hq.symm.trans ((congrArg Subtype.val he).trans hp)
  have hn := SmoothStageLead.nodeBlock_eq_of_interior Q q.property (congrArg Subtype.val h)
  have hd : (2 : ℕ) = 1 := congrArg (fun t : BlockSum Q => t.1.1) hn
  exact (by decide : (2 : ℕ) ≠ 1) hd

theorem noExteriorDoublePoints_of_closedExteriorInjective {Q : LevelTree} (a : PortIndex Q 1)
    (h : InjOn (joinedCore a) (coreExterior (outerRadius (childCount Q 1 a)))) :
    JoinedCoreNoExteriorDoublePoints a := by
  intro x y hd he
  rcases hd with hx | hy
  · rcases lt_or_ge ‖y‖ (outerRadius (childCount Q 1 a)) with hy | hy
    · exact (joinedCore_diskInterior_ne_exterior a y x hy hx.le he.symm).elim
    · exact h hx.le hy he
  · rcases lt_or_ge ‖x‖ (outerRadius (childCount Q 1 a)) with hx | hx
    · exact (joinedCore_diskInterior_ne_exterior a x y hx hy.le he).elim
    · exact h hx hy.le he

end Poincare4D.A9X
