import A9XNegativeCylinderTrack4
import A9XCoreTrack4

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem negativeBendGlue {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    extendedCoreDiskStage Q a ⟨z.val,z.property.le⟩ =
      negativeBendCylinderTrack a hs (m,(z,1)) := by
  rw [negativeBendCylinderTrack_edge_fixed a hs m (z,1) (by norm_num [bendWidth])]
  exact extendedCore_boundary_agrees Q a z

/-- The proper source-parametrized track which rounds both negative
bends of a literal extended core. -/
def negativeCoreTrack {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) : C(unitInterval × Plane,Complement Q) :=
  coreTrack (FiniteKinkPorts.outerRadius_pos _) (extendedCoreDiskStage Q a)
    (negativeBendCylinderTrack a hs) (negativeBendGlue a hs)
    (extendedCoreDiskStage_off Q a) (negativeBendCylinderTrack_off_lower a hs)

theorem negativeCoreTrack_proper {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) :
    IsProperMap (negativeCoreTrack a hs) := by
  apply coreTrack_proper
  intro m z
  rw [negativeBendCylinderTrack_edge_fixed a hs m (z,0) (by norm_num [bendWidth])]
  exact extendedCoreCylinderStage_zero Q a z

theorem negativeCoreTrack_zero {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (z : Plane) :
    negativeCoreTrack a hs (0,z) = actualExtendedCore Q a z := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  apply Subtype.ext
  change coreTrackStage hr (extendedCoreDiskStage Q a)
    (negativeBendCylinderTrack a hs) (negativeBendGlue a hs) (0,z) =
    corePlaneMapStage hr (extendedCoreDiskStage Q a)
      (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) z
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with hz | hz
  · let p := (⟨z,mem_closedBall_zero_iff.mpr hz⟩ :
      closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    rw [coreTrackStage_disk hr _ _ _ 0 p,corePlaneMapStage_disk hr _ _ _ p]
  · let p := (⟨z,hz⟩ : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    rw [coreTrackStage_cylinder hr _ _ _ 0 p,corePlaneMapStage_cylinder hr _ _ _ p]
    exact negativeBendCylinderTrack_initial a hs _

/-- The two closed source bands of the negative bend rounding. -/
def negativeBendNeighborhood {Q : LevelTree} (a : PortIndex Q 1) : Set Plane :=
  Subtype.val '' ((fun z => (coreExteriorCoordinates
    (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)) z).1) ⁻¹' (leftBendClosedMark a ∪ rightBendClosedMark a))

theorem negativeBendNeighborhood_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (negativeBendNeighborhood a) := by
  apply IsClosed.isClosedMap_subtype_val
  · exact isClosed_le continuous_const continuous_norm
  · exact ((leftBendClosedMark_closed a).union (rightBendClosedMark_closed a)).preimage
      (continuous_fst.comp (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _)).continuous)

theorem negativeCoreTrack_fixed {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (z : Plane)
    (hz : z ∉ negativeBendNeighborhood a) :
    negativeCoreTrack a hs (m,z) = actualExtendedCore Q a z := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  apply Subtype.ext
  change coreTrackStage hr (extendedCoreDiskStage Q a)
    (negativeBendCylinderTrack a hs) (negativeBendGlue a hs) (m,z) =
    corePlaneMapStage hr (extendedCoreDiskStage Q a)
      (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) z
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with h | h
  · let p := (⟨z,mem_closedBall_zero_iff.mpr h⟩ :
      closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    rw [coreTrackStage_disk hr _ _ _ m p,corePlaneMapStage_disk hr _ _ _ p]
  · let p := (⟨z,h⟩ : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    rw [coreTrackStage_cylinder hr _ _ _ m p,corePlaneMapStage_cylinder hr _ _ _ p]
    have hr' : (coreExteriorCoordinates hr p).1 ∉ rightBendOpenMark a :=
      fun hm => hz ⟨p,Or.inr (rightBendOpenMark_subset a hm),rfl⟩
    have hl' : (coreExteriorCoordinates hr p).1 ∉ leftBendOpenMark a :=
      fun hm => hz ⟨p,Or.inl (leftBendOpenMark_subset a hm),rfl⟩
    rw [negativeBendCylinderTrack_off_right a hs m _ hr']
    exact leftBendCylinderTrack_off_open a hs m _ hl'

def negativeRoundedCore {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) : C(Plane,Complement Q) :=
  (negativeCoreTrack a hs).comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩

theorem negativeCoreTrack_one {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (z : Plane) :
    negativeCoreTrack a hs (1,z) = negativeRoundedCore a hs z := rfl

theorem negativeRoundedCore_proper {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) :
    IsProperMap (negativeRoundedCore a hs) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(negativeRoundedCore a hs).continuous,?_⟩
  intro K hK
  let L := (negativeCoreTrack a hs) ⁻¹' K ∩ {p | p.1 = 1}
  have hL : IsCompact L :=
    ((negativeCoreTrack_proper a hs).isCompact_preimage hK).inter_right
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

theorem negativeCoreTrack_cylinder {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval)
    (z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    (negativeCoreTrack a hs (m,z.val)).val =
      negativeBendCylinderTrack a hs (m,coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) z) :=
  coreTrackStage_cylinder (FiniteKinkPorts.outerRadius_pos _) _ _ _ m z

theorem negativeCoreTrack_disk {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval)
    (z : closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    (negativeCoreTrack a hs (m,z.val)).val = extendedCoreDiskStage Q a z :=
  coreTrackStage_disk (FiniteKinkPorts.outerRadius_pos _) _ _ _ m z

end Poincare4D.A9X
