import A9XJoinCylinder5
import A9XNegativeProperTrack4
import A9XStatementsR32

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem joinDiskGlue {Q : LevelTree} (a : PortIndex Q 1)
    (m : unitInterval)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    extendedCoreDiskStage Q a ⟨z.val,z.property.le⟩ = joinCylinderTrack a (m,(z,1)) := by
  rw [joinCylinderTrack_edge a m (z,1) (Or.inr rfl)]
  exact extendedCore_boundary_agrees Q a z

def joinTrack {Q : LevelTree} (a : PortIndex Q 1) :
    C(unitInterval × Plane,Complement Q) :=
  coreTrack (FiniteKinkPorts.outerRadius_pos _) (extendedCoreDiskStage Q a)
    (joinCylinderTrack a) (joinDiskGlue a) (extendedCoreDiskStage_off Q a)
    (joinCylinderTrack_off_lower a)

theorem joinTrack_proper {Q : LevelTree} (a : PortIndex Q 1) : IsProperMap (joinTrack a) := by
  apply coreTrack_proper
  intro m z
  rw [joinCylinderTrack_edge a m (z,0) (Or.inl rfl)]
  exact extendedCoreCylinderStage_zero Q a z

theorem joinTrack_disk {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (z : closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    (joinTrack a (m,z.val)).val = extendedCoreDiskStage Q a z :=
  coreTrackStage_disk (FiniteKinkPorts.outerRadius_pos _) _ _ _ m z

theorem joinTrack_cylinder {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    (joinTrack a (m,z.val)).val =
      joinCylinderTrack a (m,coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) z) :=
  coreTrackStage_cylinder (FiniteKinkPorts.outerRadius_pos _) _ _ _ m z

theorem joinTrack_zero {Q : LevelTree} (a : PortIndex Q 1) (z : Plane) :
    joinTrack a (0,z) = actualExtendedCore Q a z := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  apply Subtype.ext
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with h | h
  · let p := (⟨z,mem_closedBall_zero_iff.mpr h⟩ :
      closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    exact (joinTrack_disk a 0 p).trans (corePlaneMapStage_disk hr
      (extendedCoreDiskStage Q a) (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) p).symm
  · let p := (⟨z,h⟩ : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    exact (joinTrack_cylinder a 0 p).trans
      ((joinCylinderTrack_initial a _).trans (corePlaneMapStage_cylinder hr
        (extendedCoreDiskStage Q a) (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) p).symm)

def joinedCore {Q : LevelTree} (a : PortIndex Q 1) : C(Plane,Complement Q) :=
  (joinTrack a).comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩

theorem joinTrack_one {Q : LevelTree} (a : PortIndex Q 1) (z : Plane) :
    joinTrack a (1,z) = joinedCore a z := rfl

theorem joinedCore_proper {Q : LevelTree} (a : PortIndex Q 1) : IsProperMap (joinedCore a) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(joinedCore a).continuous,?_⟩
  intro K hK
  let L := (joinTrack a) ⁻¹' K ∩ {p | p.1 = 1}
  have hL : IsCompact L := ((joinTrack_proper a).isCompact_preimage hK).inter_right
    (isClosed_eq continuous_fst continuous_const)
  convert hL.image continuous_snd using 1
  ext z
  constructor
  · intro hz
    exact ⟨(1,z),⟨hz,rfl⟩,rfl⟩
  · rintro ⟨⟨m,w⟩,⟨hm,he⟩,rfl⟩
    change m = 1 at he
    subst m
    exact hm

def coreJoinBaseline {Q : LevelTree} (a : PortIndex Q 1) :
    C(unitInterval × Plane,Complement Q) :=
  if h : Q.sign 1 a.1 a.2 = true then negativeCoreTrack a h
  else (actualExtendedCore Q a).comp ⟨Prod.snd,continuous_snd⟩

theorem coreJoinBaseline_disk {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (z : closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    (coreJoinBaseline a (m,z.val)).val = extendedCoreDiskStage Q a z := by
  by_cases h : Q.sign 1 a.1 a.2 = true
  · rw [coreJoinBaseline,dite_eq_left h,negativeCoreTrack_disk]
  · rw [coreJoinBaseline,dite_eq_right h]
    exact corePlaneMapStage_disk (FiniteKinkPorts.outerRadius_pos _) _ _ _ z

theorem coreJoinBaseline_cylinder {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    (coreJoinBaseline a (m,z.val)).val =
      bendCylinderBaseline a (m,coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) z) := by
  by_cases h : Q.sign 1 a.1 a.2 = true
  · rw [coreJoinBaseline,bendCylinderBaseline,dite_eq_left h,dite_eq_left h]
    exact negativeCoreTrack_cylinder a h m z
  · rw [coreJoinBaseline,bendCylinderBaseline,dite_eq_right h,dite_eq_right h]
    exact corePlaneMapStage_cylinder (FiniteKinkPorts.outerRadius_pos _) _ _ _ z

end Poincare4D.A9X
