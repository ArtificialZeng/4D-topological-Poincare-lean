import R3CB4CoreBoundary
import SBA5OpenSeamsR2
import R3v2Transfer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row34R3
open Thm51Rows34
open Thm51Rows34.R2 (r2_spines_eq)
open PlacementContractR3 SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (normalRadius)
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (adjacent_block_equal_iff)

abbrev extGenerator (Q : LevelTree) (a : PortIndex Q 1) :=
  sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))

def extDisk (Q : LevelTree) (a : PortIndex Q 1) :
    C(FiniteKinkCore.SourceDisk (childCount Q 1 a), Stage Q 2) :=
  (blockIn Q 2 2 le_rfl ((Q.children 1).symm a)).comp
    (FiniteKinkCore.coreDisk (Q.sign 2 ((Q.children 1).symm a)))

def extCylinder (Q : LevelTree) (a : PortIndex Q 1) :
    C(extGenerator Q a × unitInterval, Stage Q 2) :=
  (blockIn Q 2 1 one_le_two a.1).comp
    (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a)

theorem extendedCoreSet_read (Q : LevelTree) (a : PortIndex Q 1) :
    extendedCoreSet Q a =
      (range (extDisk Q a) ∪ range (extCylinder Q a)) \
        lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := rfl

/-- The start of the connector, where several ports could share a collapsed
point, is removed by the exact lower-spine deletion. -/
theorem extCylinder_zero_mem_lower (Q : LevelTree) (a : PortIndex Q 1) (z : extGenerator Q a) :
    extCylinder Q a (z,0) ∈ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  left
  apply mem_iUnion.mpr
  refine ⟨(1 : Fin 2),mem_iUnion.mpr ⟨a.1,?_⟩⟩
  obtain ⟨c,hc⟩ := SpinesR3Assembly.connecting_zero_mem_core Q 2 (1 : Fin 2) a z
  exact ⟨c,congrArg (blockIn Q 2 1 one_le_two a.1) hc⟩

theorem extConnector_off_block_boundary (Q : LevelTree) (a : PortIndex Q 1)
    (p : extGenerator Q a × unitInterval) (ht : (p.2 : ℝ) < 1) :
    connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a p ∉
      FiniteKinkBoundary.boundarySet (Q.sign 1 a.1) := by
  let s := Q.sign 1 a.1
  let c := childCount Q 1 a
  let mark : FiniteKinkPorts.OuterTorus c := (p.1,GlobalPlumbingCore.normalZero)
  let x := CoreFramedTubeBridge.explicitAttachMap s (fun _ => c) a.2 mark
  have hb : x ∈ FiniteKinkBoundary.boundarySet s :=
    CoreFramedTubeBridge.explicitAttachMap_mem_boundary s (fun _ => c) a.2 mark
  have hn (b : FiniteKinkPorts.OuterTorus (Q.kinkCount 1 a.1)) :
      x ≠ FiniteKinkPlumbing.outerMark s b :=
    ThreeStageMeridian.explicitAttach_ne_outerMark s c a.2 mark b
  have htrack : connecting (carriedSpines Q 2) (1 : Fin 2) a p =
      FiniteKinkRetraction.homotopyFun s (unitInterval.symm p.2,x) :=
    connecting_track Q 2 (1 : Fin 2) a p.1 p.2
  rw [← r2_spines_eq,htrack]
  have h₀ : (0 : ℝ) < ((unitInterval.symm p.2) : ℝ) := by
    change 0 < 1 - (p.2 : ℝ)
    linarith
  exact (ThreeStageMeridian.track_props s x hb hn (unitInterval.symm p.2)).2 h₀

private theorem coreCircle_read {n : ℕ} (s : Fin n → Bool)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n)) :
    FiniteKinkCore.coreDisk s ⟨z.val,z.property.le⟩ =
      FiniteCorrectedOuterMark.correctedMark s (z, GlobalPlumbingCore.normalZero) := by
  rw [FiniteCorrectedOuterMark.correctedMark_center]
  exact FiniteKinkCore.core_outerCircle s z

/-- Exact attaching-circle read of both pieces, needed for the mixed
disk-and-connector case of separation. -/
theorem extDisk_extCylinder_end (Q : LevelTree) (a : PortIndex Q 1) (z : extGenerator Q a) :
    extDisk Q a ⟨z.val,z.property.le⟩ = extCylinder Q a (z,1) := by
  let w := (Q.children 1).symm a
  have heq : Q.children 1 w = a := (Q.children 1).apply_symm_apply a
  have hs : (extDisk Q a ⟨z.val,z.property.le⟩).val =
    nodeBlock Q 2 w
      (FiniteCorrectedOuterMark.correctedMark (Q.sign 2 w) (z,GlobalPlumbingCore.normalZero)) :=
    congrArg (nodeBlock Q 2 w) (coreCircle_read _ z)
  apply Subtype.ext
  rw [hs]
  change _ = nodeBlock Q 1 a.1
    (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (z,1))
  rw [SpinesR3Assembly.connecting_one]
  let mark : FiniteKinkPorts.OuterTorus (Q.kinkCount 2 w) :=
    (z,GlobalPlumbingCore.normalZero)
  let p := CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 (Q.children 1 w).1)
    (fun _ => Q.kinkCount 2 w) (Q.children 1 w).2 mark
  let q := FiniteCorrectedOuterMark.correctedMark (Q.sign 2 w) mark
  have hh := (adjacent_block_equal_iff Q 1 w p q).mpr ⟨mark,rfl,rfl⟩
  have hh' : nodeBlock Q 1 (Q.children 1 w).1
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 (Q.children 1 w).1)
        (fun _ => Q.kinkCount 2 w) (Q.children 1 w).2 mark) = nodeBlock Q 2 w q := hh
  rw [heq] at hh'
  exact hh'.symm

theorem extDisk_off_physicalBoundary (Q : LevelTree) (a : PortIndex Q 1)
    (z : FiniteKinkCore.SourceDisk (childCount Q 1 a)) :
    extDisk Q a z ∉ physicalBoundary Q 2 := by
  let w := (Q.children 1).symm a
  let p := FiniteKinkCore.coreDisk (Q.sign 2 w) z
  by_cases hp : p ∈ FiniteKinkBoundary.boundarySet (Q.sign 2 w)
  · obtain ⟨x,hx⟩ := coreDisk_boundary_center (Q.sign 2 w) (mem_range_self z) hp
    let s : SeamIndex Q 2 := ⟨1, by decide,w⟩
    intro hb
    have he : s.childMark (x,GlobalPlumbingCore.normalZero) = extDisk Q a z := by
      change blockIn Q 2 2 le_rfl w _ = blockIn Q 2 2 le_rfl w p
      exact congrArg (blockIn Q 2 2 le_rfl w) hx.symm
    rw [← he] at hb
    have h := (SBA5.R2.childMark_boundary_iff s (x,GlobalPlumbingCore.normalZero)).mp hb
    norm_num [GlobalPlumbingCore.normalZero,normalRadius] at h
  · exact blockIn_off_physical_of_off_block le_rfl w p hp

theorem extCylinder_off_physicalBoundary (Q : LevelTree) (a : PortIndex Q 1)
    (p : extGenerator Q a × unitInterval) :
    extCylinder Q a p ∉ physicalBoundary Q 2 := by
  rcases p with ⟨z,t⟩
  by_cases ht : (t : ℝ) < 1
  · exact blockIn_off_physical_of_off_block one_le_two a.1 _
      (extConnector_off_block_boundary Q a (z,t) ht)
  · have h1 : t = 1 := Subtype.ext (le_antisymm (unitInterval.le_one t) (not_lt.mp ht))
    subst t
    rw [← extDisk_extCylinder_end]
    exact extDisk_off_physicalBoundary Q a _

theorem extendedCoreSet_off_physicalBoundary (Q : LevelTree) (a : PortIndex Q 1) :
    Disjoint (extendedCoreSet Q a) (physicalBoundary Q 2) := by
  rw [extendedCoreSet_read, Set.disjoint_left]
  rintro _ ⟨⟨z,rfl⟩ | ⟨p,rfl⟩,_⟩ h
  · exact extDisk_off_physicalBoundary Q a z h
  · exact extCylinder_off_physicalBoundary Q a p h

theorem extDisk_mem_extendedCoreSet (Q : LevelTree) (a : PortIndex Q 1)
    (z : FiniteKinkCore.SourceDisk (childCount Q 1 a)) :
    extDisk Q a z ∈ extendedCoreSet Q a := by
  rw [extendedCoreSet_read]
  refine ⟨Or.inl (mem_range_self z),?_⟩
  intro hz
  let v := (Q.children 1).symm a
  let p := FiniteKinkCore.coreDisk (Q.sign 2 v) z
  let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p
  exact (ThreeStageMeridian.depth2_mem Q v p).2
    (spine_pullback Q x (extDisk Q a z) (by rwa [r2_spines_eq])
      (compare_block Q 2 v p))

theorem extendedCoreSet_nonempty (Q : LevelTree) (a : PortIndex Q 1) :
    (extendedCoreSet Q a).Nonempty :=
  ⟨_,extDisk_mem_extendedCoreSet Q a ⟨0,mem_closedBall_self (FiniteKinkPorts.outerRadius_pos _).le⟩⟩

end Poincare4D.Row34R3
