import A9XTorusImmersion3

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex childCount)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (adjacent_block_equal_iff)

def extendedCoreDiskStage (Q : LevelTree) (a : PortIndex Q 1) :
    C(FiniteKinkCore.SourceDisk (childCount Q 1 a),Stage Q 2) :=
  (blockIn Q 2 2 le_rfl ((Q.children 1).symm a)).comp
    (FiniteKinkCore.coreDisk (Q.sign 2 ((Q.children 1).symm a)))

def extendedCoreCylinderStage (Q : LevelTree) (a : PortIndex Q 1) :
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)) ×
      unitInterval, Stage Q 2) :=
  (blockIn Q 2 1 one_le_two a.1).comp
    (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a)

theorem extendedCoreCarrier_eq (Q : LevelTree) (a : PortIndex Q 1) :
    extendedCoreSet Q a =
      (range (extendedCoreDiskStage Q a) ∪ range (extendedCoreCylinderStage Q a)) \
        lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := rfl

theorem extendedCoreDiskStage_off (Q : LevelTree) (a : PortIndex Q 1)
    (z : FiniteKinkCore.SourceDisk (childCount Q 1 a)) :
    extendedCoreDiskStage Q a z ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  intro hz
  let v := (Q.children 1).symm a
  let p := FiniteKinkCore.coreDisk (Q.sign 2 v) z
  let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p
  exact (ThreeStageMeridian.depth2_mem Q v p).2
    (spine_pullback Q x (extendedCoreDiskStage Q a z) (by rwa [r2_spines_eq])
      (compare_block Q 2 v p))

theorem extendedCoreCylinderStage_zero (Q : LevelTree) (a : PortIndex Q 1)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    extendedCoreCylinderStage Q a (z,0) ∈
      lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  left
  apply mem_iUnion.mpr
  refine ⟨(1 : Fin 2),mem_iUnion.mpr ⟨a.1,?_⟩⟩
  obtain ⟨c,hc⟩ := SpinesR3Assembly.connecting_zero_mem_core Q 2 (1 : Fin 2) a z
  exact ⟨c,congrArg (blockIn Q 2 1 one_le_two a.1) hc⟩

private theorem attachingTrack_off_core {n c : ℕ} (s : Fin n → Bool) (k : Fin n)
    (m : FiniteKinkPorts.OuterTorus c) (t : unitInterval) (ht : 0 < t.val) :
    FiniteKinkRetraction.homotopyFun s
      (unitInterval.symm t,CoreFramedTubeBridge.explicitAttachMap s (fun _ => c) k m) ∉
        FiniteKinkRetraction.coreSet s := by
  let p := CoreFramedTubeBridge.explicitAttachMap s (fun _ => c) k m
  have hb : p ∈ FiniteKinkBoundary.boundarySet s :=
    CoreFramedTubeBridge.explicitAttachMap_mem_boundary s (fun _ => c) k m
  have hn (b : FiniteKinkPorts.OuterTorus n) : p ≠ FiniteKinkPlumbing.outerMark s b :=
    ThreeStageMeridian.explicitAttach_ne_outerMark s c k m b
  have hlt : (unitInterval.symm t).val < 1 := by
    change 1 - t.val < 1
    linarith
  exact (ThreeStageMeridian.track_props s p hb hn (unitInterval.symm t)).1 hlt

private theorem connecting_off_core (Q : LevelTree) (a : PortIndex Q 1)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    (t : unitInterval) (ht : 0 < t.val) :
    connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (z,t) ∉
      FiniteKinkRetraction.coreSet (Q.sign 1 a.1) := by
  have htrack : connecting (carriedSpines Q 2) (1 : Fin 2) a (z,t) =
      FiniteKinkRetraction.homotopyFun (Q.sign 1 a.1)
        (unitInterval.symm t,generatorCircle Q 1 a z) :=
    connecting_track Q 2 (1 : Fin 2) a z t
  rw [← r2_spines_eq,htrack]
  exact attachingTrack_off_core (Q.sign 1 a.1) a.2 (z,GlobalPlumbingCore.normalZero) t ht

theorem extendedCoreCylinderStage_off (Q : LevelTree) (a : PortIndex Q 1)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    (t : unitInterval) (ht : 0 < t.val) :
    extendedCoreCylinderStage Q a (z,t) ∉
      lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  intro hz
  let p := connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (z,t)
  let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 a.1 p
  exact (ThreeStageMeridian.child_mem Q a.1 p (connecting_off_core Q a z t ht)).2
    (spine_pullback Q x (extendedCoreCylinderStage Q a (z,t)) (by rwa [r2_spines_eq])
      (compare_block Q 1 a.1 p))

private theorem coreDisk_boundary {n : ℕ} (s : Fin n → Bool)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n)) :
    FiniteKinkCore.coreDisk s ⟨z.val,z.property.le⟩ =
      FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero) := by
  let p : FiniteKinkCore.SourceDisk n := ⟨z.val,z.property.le⟩
  have hp : p ∈ FiniteKinkCore.outerPiece n :=
    (FiniteKinkPorts.outerMark (z,GlobalPlumbingCore.normalZero)).1.property
  rw [show (⟨z.val,z.property.le⟩ : FiniteKinkCore.SourceDisk n) = p from rfl,
    FiniteKinkCore.core_on_outerPiece s ⟨p,hp⟩,FiniteCorrectedOuterMark.correctedMark_center]
  rfl

theorem extendedCore_boundary_agrees (Q : LevelTree) (a : PortIndex Q 1)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    extendedCoreDiskStage Q a ⟨z.val,z.property.le⟩ =
      extendedCoreCylinderStage Q a (z,1) := by
  let w := (Q.children 1).symm a
  have heq : Q.children 1 w = a := (Q.children 1).apply_symm_apply a
  have hs : (extendedCoreDiskStage Q a ⟨z.val,z.property.le⟩).val =
    CassonDesignRealization.ArbitraryTree.nodeBlock Q 2 w
      (FiniteCorrectedOuterMark.correctedMark (Q.sign 2 w) (z,GlobalPlumbingCore.normalZero)) :=
    congrArg (CassonDesignRealization.ArbitraryTree.nodeBlock Q 2 w) (coreDisk_boundary _ z)
  apply Subtype.ext
  rw [hs]
  change _ = CassonDesignRealization.ArbitraryTree.nodeBlock Q 1 a.1
    (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (z,1))
  rw [SpinesR3Assembly.connecting_one]
  let m : FiniteKinkPorts.OuterTorus (Q.kinkCount 2 w) :=
    (z,GlobalPlumbingCore.normalZero)
  let p := CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 (Q.children 1 w).1)
    (fun _ => Q.kinkCount 2 w) (Q.children 1 w).2 m
  let q := FiniteCorrectedOuterMark.correctedMark (Q.sign 2 w) m
  have hh := (adjacent_block_equal_iff Q 1 w p q).mpr ⟨m,rfl,rfl⟩
  have hh' : CassonDesignRealization.ArbitraryTree.nodeBlock Q 1 (Q.children 1 w).1
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 (Q.children 1 w).1)
        (fun _ => Q.kinkCount 2 w) (Q.children 1 w).2 m) =
        CassonDesignRealization.ArbitraryTree.nodeBlock Q 2 w q := hh
  rw [heq] at hh'
  exact hh'.symm

end Poincare4D.A9X
