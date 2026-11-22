import A9XNegativeProperTrack4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private def taperParameter : Set (LeftBendParameter × unitInterval) :=
  {p | |p.1.val| ≤ bendWidth p.2.val}

private def taperImage {Q : LevelTree} {a : PortIndex Q 1}
    (M : C(LeftBendParameter,BendMarkSphere a)) : Set (coreCylinderDomain Q a) :=
  (fun p : LeftBendParameter × unitInterval => (M p.1,p.2)) '' taperParameter

private theorem taperImage_closed {Q : LevelTree} {a : PortIndex Q 1}
    (M : C(LeftBendParameter,BendMarkSphere a)) : IsClosed (taperImage M) := by
  letI : CompactSpace LeftBendParameter := isCompact_iff_compactSpace.mp isCompact_Icc
  have hf : Continuous (fun p : LeftBendParameter × unitInterval => (M p.1,p.2)) :=
    (M.continuous.comp continuous_fst).prodMk continuous_snd
  have hw : Continuous (fun p : LeftBendParameter × unitInterval => bendWidth p.2.val) := by
    unfold bendWidth
    fun_prop
  have hc : IsClosed taperParameter :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).abs) hw
  exact (hc.isCompact.image hf).isClosed

/-- The source support can be prescribed as the closed angular taper,
whose width tends to zero at the deleted end and at the attaching end. -/
def negativeBendTaperSupport {Q : LevelTree} (a : PortIndex Q 1) : Set Plane :=
  Subtype.val '' ((coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a))) ⁻¹'
    (taperImage (leftBendMark a) ∪ taperImage (rightBendMark a)))

theorem negativeBendTaperSupport_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (negativeBendTaperSupport a) := by
  apply IsClosed.isClosedMap_subtype_val
  · exact isClosed_le continuous_const continuous_norm
  · exact ((taperImage_closed (leftBendMark a)).union (taperImage_closed (rightBendMark a))).preimage
      (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _)).continuous

theorem negativeBendTaperSupport_subset {Q : LevelTree} (a : PortIndex Q 1) :
    negativeBendTaperSupport a ⊆ negativeBendNeighborhood a := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  change (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) z).1 ∈
    leftBendClosedMark a ∪ rightBendClosedMark a
  rcases hz with ⟨p,_,hp⟩ | ⟨p,_,hp⟩
  · exact Or.inl ⟨p.1,congrArg Prod.fst hp⟩
  · refine Or.inr ?_
    rw [rightBendClosedMark_eq_range]
    exact ⟨p.1,congrArg Prod.fst hp⟩

private theorem cylinder_track_off_taper {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (hp : p ∉ taperImage (leftBendMark a) ∪ taperImage (rightBendMark a)) :
    negativeBendCylinderTrack a hb (m,p) = extendedCoreCylinderStage Q a p := by
  rcases p with ⟨z,u⟩
  by_cases hR : z ∈ rightBendOpenMark a
  · have hr := rightBendOpenMark_subset a hR
    rw [rightBendClosedMark_eq_range] at hr
    obtain ⟨s,hs⟩ := hr
    change rightBendMark a s = z at hs
    subst z
    have hw : bendWidth u.val ≤ |s.val| := by
      apply le_of_not_ge
      intro h
      exact hp (Or.inr ⟨(s,u),h,rfl⟩)
    exact (negativeBendCylinderTrack_right a hb m u s).trans
      ((rightBendLocalMotion_fixed a m u s hw).trans (rightBendLocalMotion_literal a hb u s))
  · by_cases hL : z ∈ leftBendOpenMark a
    · obtain ⟨s,hs⟩ := leftBendOpenMark_subset a hL
      change leftBendMark a s = z at hs
      subst z
      have hw : bendWidth u.val ≤ |s.val| := by
        apply le_of_not_ge
        intro h
        exact hp (Or.inl ⟨(s,u),h,rfl⟩)
      exact (negativeBendCylinderTrack_left a hb m u s).trans
        ((leftBendLocalMotion_fixed a m u s hw).trans (leftBendLocalMotion_literal a hb u s))
    · exact (negativeBendCylinderTrack_off_right a hb m (z,u) hR).trans
        (leftBendCylinderTrack_off_open a hb m (z,u) hL)

theorem negativeCoreTrack_fixed_off_taper {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (z : Plane)
    (hz : z ∉ negativeBendTaperSupport a) :
    negativeCoreTrack a hb (m,z) = actualExtendedCore Q a z := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  apply Subtype.ext
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with h | h
  · let q : closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
      ⟨z,mem_closedBall_zero_iff.mpr h⟩
    exact (negativeCoreTrack_disk a hb m q).trans (corePlaneMapStage_disk hr
      (extendedCoreDiskStage Q a) (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) q).symm
  · let q : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) := ⟨z,h⟩
    exact (negativeCoreTrack_cylinder a hb m q).trans
      ((cylinder_track_off_taper a hb m (coreExteriorCoordinates hr q)
        (fun ht => hz ⟨q,ht,rfl⟩)).trans
        (corePlaneMapStage_cylinder hr (extendedCoreDiskStage Q a)
          (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) q).symm)

end Poincare4D.A9X
