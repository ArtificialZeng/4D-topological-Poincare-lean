import A9XLeftCylinderTrack4
import A9XCoreTrack4

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem leftBendGlue {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    extendedCoreDiskStage Q a ⟨z.val,z.property.le⟩ =
      leftBendCylinderTrack a hs (m,(z,1)) := by
  rw [leftBendCylinderTrack_edge_fixed a hs m (z,1) (by norm_num [bendWidth])]
  exact extendedCore_boundary_agrees Q a z

/-- The proper source-parametrized track obtained by changing the first
negative bend of a literal extended core. -/
def negativeLeftCoreTrack {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) : C(unitInterval × Plane,Complement Q) :=
  coreTrack (FiniteKinkPorts.outerRadius_pos _) (extendedCoreDiskStage Q a)
    (leftBendCylinderTrack a hs) (leftBendGlue a hs)
    (extendedCoreDiskStage_off Q a) (leftBendCylinderTrack_off_lower a hs)

theorem negativeLeftCoreTrack_proper {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) :
    IsProperMap (negativeLeftCoreTrack a hs) := by
  apply coreTrack_proper
  intro m z
  rw [leftBendCylinderTrack_edge_fixed a hs m (z,0) (by norm_num [bendWidth])]
  exact extendedCoreCylinderStage_zero Q a z

theorem negativeLeftCoreTrack_zero {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (z : Plane) :
    negativeLeftCoreTrack a hs (0,z) = actualExtendedCore Q a z := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  apply Subtype.ext
  change coreTrackStage hr (extendedCoreDiskStage Q a)
    (leftBendCylinderTrack a hs) (leftBendGlue a hs) (0,z) =
    corePlaneMapStage hr (extendedCoreDiskStage Q a)
      (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) z
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with hz | hz
  · let p := (⟨z,mem_closedBall_zero_iff.mpr hz⟩ :
      closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    rw [coreTrackStage_disk hr _ _ _ 0 p,corePlaneMapStage_disk hr _ _ _ p]
  · let p := (⟨z,hz⟩ : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    rw [coreTrackStage_cylinder hr _ _ _ 0 p,corePlaneMapStage_cylinder hr _ _ _ p]
    exact leftBendCylinderTrack_initial a hs _

/-- A closed source neighbourhood of the first negative bend, including
the angular band at the finite cylinder end. -/
def leftBendNeighborhood {Q : LevelTree} (a : PortIndex Q 1) : Set Plane :=
  Subtype.val '' ((fun z => (coreExteriorCoordinates
    (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)) z).1) ⁻¹' leftBendClosedMark a)

theorem leftBendNeighborhood_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (leftBendNeighborhood a) := by
  apply IsClosed.isClosedMap_subtype_val
  · exact isClosed_le continuous_const continuous_norm
  · exact (leftBendClosedMark_closed a).preimage
      (continuous_fst.comp (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _)).continuous)

theorem negativeLeftCoreTrack_fixed {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (z : Plane)
    (hz : z ∉ leftBendNeighborhood a) :
    negativeLeftCoreTrack a hs (m,z) = actualExtendedCore Q a z := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  apply Subtype.ext
  change coreTrackStage hr (extendedCoreDiskStage Q a)
    (leftBendCylinderTrack a hs) (leftBendGlue a hs) (m,z) =
    corePlaneMapStage hr (extendedCoreDiskStage Q a)
      (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) z
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with h | h
  · let p := (⟨z,mem_closedBall_zero_iff.mpr h⟩ :
      closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    rw [coreTrackStage_disk hr _ _ _ m p,corePlaneMapStage_disk hr _ _ _ p]
  · let p := (⟨z,h⟩ : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    rw [coreTrackStage_cylinder hr _ _ _ m p,corePlaneMapStage_cylinder hr _ _ _ p]
    apply leftBendCylinderTrack_off_open
    exact fun h' => hz ⟨p,leftBendOpenMark_subset a h',rfl⟩

def negativeLeftRoundedCore {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) : C(Plane,Complement Q) :=
  (negativeLeftCoreTrack a hs).comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩

theorem negativeLeftCoreTrack_one {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (z : Plane) :
    negativeLeftCoreTrack a hs (1,z) = negativeLeftRoundedCore a hs z := rfl

theorem negativeLeftRoundedCore_proper {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) :
    IsProperMap (negativeLeftRoundedCore a hs) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(negativeLeftRoundedCore a hs).continuous,?_⟩
  intro K hK
  let L := (negativeLeftCoreTrack a hs) ⁻¹' K ∩ {p | p.1 = 1}
  have hL : IsCompact L :=
    ((negativeLeftCoreTrack_proper a hs).isCompact_preimage hK).inter_right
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

theorem negativeLeftCoreTrack_cylinder {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval)
    (z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    (negativeLeftCoreTrack a hs (m,z.val)).val =
      leftBendCylinderTrack a hs (m,coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) z) :=
  coreTrackStage_cylinder (FiniteKinkPorts.outerRadius_pos _) _ _ _ m z

end Poincare4D.A9X
