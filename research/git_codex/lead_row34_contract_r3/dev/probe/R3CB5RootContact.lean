import R3CB5LowerGerm

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.Row34R3
open Thm51Rows34 PlacementContractR3 SmoothStageLead
open Thm51Rows34.R2 (r2_spines_eq)
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex rootVertex_unique)
open GlobalSelfPlumbing (normalRadius)

private theorem firstChildCore_off_phys (Q : LevelTree) (v : Vertex Q 1)
    (z : FiniteKinkCore.SourceDisk (Q.kinkCount 1 v)) :
    blockIn Q 2 1 one_le_two v (FiniteKinkCore.coreDisk (Q.sign 1 v) z) ∉ physicalBoundary Q 2 := by
  let r := FiniteKinkCore.coreDisk (Q.sign 1 v) z
  by_cases hr : r ∈ FiniteKinkBoundary.boundarySet (Q.sign 1 v)
  · obtain ⟨x,hx⟩ := coreDisk_boundary_center _ (mem_range_self z) hr
    let s : SeamIndex Q 2 := ⟨0,by decide,v⟩
    intro hp
    have he : blockIn Q 2 1 one_le_two v r = s.childMark (x,GlobalPlumbingCore.normalZero) :=
      congrArg (blockIn Q 2 1 one_le_two v) hx
    have h := (SBA5.R2.childMark_boundary_iff s (x,GlobalPlumbingCore.normalZero)).mp (he ▸ hp)
    norm_num [GlobalPlumbingCore.normalZero,normalRadius] at h
  · exact blockIn_off_physical_of_off_block one_le_two v r hr

private theorem firstConnector_off_phys (Q : LevelTree) (a : PortIndex Q 0)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 0 a))) (t : unitInterval) :
    blockIn Q 2 0 (Nat.zero_le _) a.1
      (connecting (SpinesR3Assembly.finiteSpines Q 2) (0 : Fin 2) a (z,t)) ∉ physicalBoundary Q 2 := by
  by_cases ht : t = 1
  · subst t
    rw [SpinesR3Assembly.connecting_one]
    exact fun h => h.2 (mem_iUnion.mpr ⟨(0 : Fin 2),mem_iUnion.mpr
      ⟨a,(z,⟨0,mem_ball_self (by norm_num [normalRadius])⟩),rfl⟩⟩)
  · apply blockIn_off_physical_of_off_block (Nat.zero_le _) a.1
    let s := Q.sign 0 a.1
    let c := childCount Q 0 a
    let mark : FiniteKinkPorts.OuterTorus c := (z,GlobalPlumbingCore.normalZero)
    let x := CoreFramedTubeBridge.explicitAttachMap s (fun _ => c) a.2 mark
    have hb : x ∈ FiniteKinkBoundary.boundarySet s :=
      CoreFramedTubeBridge.explicitAttachMap_mem_boundary s (fun _ => c) a.2 mark
    have hn (p : FiniteKinkPorts.OuterTorus (Q.kinkCount 0 a.1)) :
        x ≠ FiniteKinkPlumbing.outerMark s p :=
      ThreeStageMeridian.explicitAttach_ne_outerMark s c a.2 mark p
    rw [← r2_spines_eq,connecting_track Q 2 (0 : Fin 2) a z t]
    have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
    have ht' : (0 : ℝ) < ((unitInterval.symm t) : ℝ) := by
      change 0 < 1 - (t : ℝ)
      linarith
    exact (ThreeStageMeridian.track_props s x hb hn (unitInterval.symm t)).2 ht'

/-- The entire original spine can touch the physical boundary only on the
center circle of the unmodified root marking. -/
theorem originalSpine_boundary_subset_rootCenter (Q : LevelTree) :
    lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 2 ∩ physicalBoundary Q 2 ⊆
      {x | ∃ z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q)),
        rootMark Q 2 (z,GlobalPlumbingCore.normalZero) = x} := by
  rw [fullSpine_read_extendedCores]
  rintro x ⟨hx,hb⟩
  have hl : x ∈ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
    rcases hx with h | h
    · exact h
    · obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact (disjoint_left.mp (extendedCoreSet_off_physicalBoundary Q a) ha hb).elim
  rcases hl with h | h
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h
    obtain ⟨v,z,rfl⟩ := mem_iUnion.mp hd
    rcases d with ⟨d,hdIndex⟩
    have hdd : d < 2 := hdIndex
    interval_cases d
    · have he := rootVertex_unique Q v
      subst v
      let s := Q.sign 0 (rootVertex Q)
      let p := FiniteKinkCore.coreDisk s z
      have hp : p ∈ FiniteKinkBoundary.boundarySet s := by
        by_contra hn
        exact blockIn_off_physical_of_off_block (Nat.zero_le 2) (rootVertex Q) p hn hb
      obtain ⟨u,hu⟩ := coreDisk_boundary_center s (mem_range_self z) hp
      exact ⟨u,congrArg (blockIn Q 2 0 (Nat.zero_le _) (rootVertex Q)) hu.symm⟩
    · exact (firstChildCore_off_phys Q v z hb).elim
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h
    obtain ⟨a,p,rfl⟩ := mem_iUnion.mp hd
    rcases d with ⟨d,hdIndex⟩
    have hzero : d = 0 := Nat.lt_one_iff.mp hdIndex
    subst d
    exact (firstConnector_off_phys Q a p.1 p.2 hb).elim

theorem MovedCores.spine_boundary_subset_rootCenter {Q : LevelTree} {E : Row3Geometry Q}
    (M : MovedCores E) :
    M.spine ∩ physicalBoundary Q 2 ⊆
      {x | ∃ z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q)),
        rootMark Q 2 (z,GlobalPlumbingCore.normalZero) = x} := by
  rw [M.spine_physicalBoundary_read]
  exact originalSpine_boundary_subset_rootCenter Q

end Poincare4D.Row34R3
