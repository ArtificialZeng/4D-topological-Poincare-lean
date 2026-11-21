import A9XJoinTrack5
import A9XExactTaperSupport4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

def exteriorSupport {Q : LevelTree} (a : PortIndex Q 1) (U : Set (coreCylinderDomain Q a)) :
    Set Plane :=
  Subtype.val '' ((coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a))) ⁻¹' U)

theorem exteriorSupport_closed {Q : LevelTree} (a : PortIndex Q 1)
    (U : Set (coreCylinderDomain Q a)) (hU : IsClosed U) : IsClosed (exteriorSupport a U) := by
  apply IsClosed.isClosedMap_subtype_val
  · exact isClosed_le continuous_const continuous_norm
  · exact hU.preimage (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _)).continuous

def ordinaryTaperImage {Q : LevelTree} (a : PortIndex Q 1) (j : Bool) :
    Set (coreCylinderDomain Q a) :=
  (fun p : OrdinaryJoinParameter (Q.sign 1 a.1 a.2) × unitInterval =>
    (ordinaryJoinMark a j p.1,p.2)) ''
      {p | |p.1.val| ≤ joinTaperWidth (Q.sign 1 a.1 a.2) p.2.val}

theorem ordinaryTaperImage_closed {Q : LevelTree} (a : PortIndex Q 1) (j : Bool) :
    IsClosed (ordinaryTaperImage a j) := by
  let : CompactSpace (OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have h : Continuous (fun p : OrdinaryJoinParameter (Q.sign 1 a.1 a.2) × unitInterval =>
      (ordinaryJoinMark a j p.1,p.2)) :=
    ((ordinaryJoinMark a j).continuous.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun p : OrdinaryJoinParameter (Q.sign 1 a.1 a.2) × unitInterval =>
      joinTaperWidth (Q.sign 1 a.1 a.2) p.2.val) := by unfold joinTaperWidth; fun_prop
  exact ((isClosed_le ((continuous_subtype_val.comp continuous_fst).abs) hc).isCompact.image h).isClosed

def ordinaryTaperSupport {Q : LevelTree} (a : PortIndex Q 1) : Set Plane :=
  exteriorSupport a (ordinaryTaperImage a false ∪ ordinaryTaperImage a true)

def ordinaryJoinSupport {Q : LevelTree} (a : PortIndex Q 1) : Set Plane :=
  exteriorSupport a (Prod.fst ⁻¹' (ordinaryClosedMark a false ∪ ordinaryClosedMark a true))

theorem ordinaryJoinSupport_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (ordinaryJoinSupport a) :=
  exteriorSupport_closed a _
    (((ordinaryClosedMark_closed a false).union (ordinaryClosedMark_closed a true)).preimage continuous_fst)

theorem ordinaryTaperSupport_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (ordinaryTaperSupport a) :=
  exteriorSupport_closed a _
    ((ordinaryTaperImage_closed a false).union (ordinaryTaperImage_closed a true))

def joinTaperSupport {Q : LevelTree} (a : PortIndex Q 1) : Set Plane :=
  ordinaryTaperSupport a ∪ (if Q.sign 1 a.1 a.2 then negativeBendTaperSupport a else ∅)

private abbrev supportExterior (r : ℝ) := {z : Plane | r/2 ≤ ‖z‖}

def supportRadialMark {r : ℝ} (hr : 0 < r) :
    C(supportExterior r,sphere (0 : ℂ) r) := by
  have hn (z : supportExterior r) : 0 < ‖z.val‖ :=
    (show 0 < r/2 by linarith).trans_le z.property
  have hm (z : supportExterior r) : (r/‖z.val‖) • z.val ∈ sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (div_nonneg hr.le (hn z).le),
      div_mul_cancel₀ _ (hn z).ne']
  exact ⟨fun z => ⟨_,hm z⟩,((continuous_const.div (continuous_subtype_val.norm) fun z =>
    (hn z).ne').smul continuous_subtype_val).subtype_mk hm⟩

def joinSupportMarks {Q : LevelTree} (a : PortIndex Q 1) : Set (BendMarkSphere a) :=
  (ordinaryClosedMark a false ∪ ordinaryClosedMark a true) ∪
    (if Q.sign 1 a.1 a.2 then leftBendClosedMark a ∪ rightBendClosedMark a else ∅)

theorem joinSupportMarks_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (joinSupportMarks a) := by
  unfold joinSupportMarks
  apply ((ordinaryClosedMark_closed a false).union (ordinaryClosedMark_closed a true)).union
  split
  · exact (leftBendClosedMark_closed a).union (rightBendClosedMark_closed a)
  · exact isClosed_empty

/-- The closed angular neighbourhoods extend a short distance into the
attaching disk, so that the finite ends of the join curves also lie in the
neighbourhoods. The actual change obeys the smaller taper support. -/
def joinSupport {Q : LevelTree} (a : PortIndex Q 1) : Set Plane :=
  Subtype.val '' ((supportRadialMark (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a))) ⁻¹'
    joinSupportMarks a)

theorem joinSupport_closed {Q : LevelTree} (a : PortIndex Q 1) : IsClosed (joinSupport a) := by
  apply IsClosed.isClosedMap_subtype_val
  · exact isClosed_le continuous_const continuous_norm
  · exact (joinSupportMarks_closed a).preimage (supportRadialMark (FiniteKinkPorts.outerRadius_pos _)).continuous

private theorem exterior_mark_mem_joinSupport {Q : LevelTree} (a : PortIndex Q 1)
    (z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    (hz : (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) z).1 ∈ joinSupportMarks a) :
    z.val ∈ joinSupport a := by
  let r := FiniteKinkPorts.outerRadius (childCount Q 1 a)
  let v : supportExterior r := ⟨z.val,(half_le_self (FiniteKinkPorts.outerRadius_pos _).le).trans z.property⟩
  exact ⟨v,hz,rfl⟩

theorem joinTaperSupport_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (joinTaperSupport a) := by
  apply (ordinaryTaperSupport_closed a).union
  split
  · exact negativeBendTaperSupport_closed a
  · exact isClosed_empty

theorem ordinaryTaperSupport_subset {Q : LevelTree} (a : PortIndex Q 1) :
    ordinaryTaperSupport a ⊆ ordinaryJoinSupport a := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  rcases hz with ⟨p,_,hp⟩ | ⟨p,_,hp⟩
  · exact Or.inl ⟨p.1,congrArg Prod.fst hp⟩
  · exact Or.inr ⟨p.1,congrArg Prod.fst hp⟩

theorem joinTaperSupport_subset {Q : LevelTree} (a : PortIndex Q 1) : joinTaperSupport a ⊆ joinSupport a := by
  intro z hz
  rcases hz with h | h
  · obtain ⟨q,hq,rfl⟩ := ordinaryTaperSupport_subset a h
    exact exterior_mark_mem_joinSupport a q (Or.inl hq)
  · by_cases hb : Q.sign 1 a.1 a.2 = true
    · rw [ite_eq_left hb] at h
      obtain ⟨q,hq,rfl⟩ := negativeBendTaperSupport_subset a h
      apply exterior_mark_mem_joinSupport a q
      exact Or.inr (by rw [ite_eq_left hb]; exact hq)
    · rw [ite_eq_right hb] at h
      exact (notMem_empty _ h).elim

private theorem joinCylinder_off_taper {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (p : coreCylinderDomain Q a) (hp : p ∉ ordinaryTaperImage a false ∪ ordinaryTaperImage a true) :
    joinCylinderTrack a (m,p) = bendCylinderBaseline a (m,p) := by
  have h (j : Bool) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) (u : unitInterval)
      (he : (ordinaryJoinMark a j s,u) = p) :
      joinCylinderTrack a (m,p) = bendCylinderBaseline a (m,p) := by
    have ht : joinTaperWidth (Q.sign 1 a.1 a.2) u.val ≤ |s.val| := by
      apply le_of_not_ge
      intro hl
      cases j
      · exact hp (Or.inl ⟨(s,u),hl,he⟩)
      · exact hp (Or.inr ⟨(s,u),hl,he⟩)
    rw [← he,joinCylinderTrack_on_ordinary a j m u s,ordinaryJoinMotion_fixed a j m u s ht,
      ordinaryJoinMotion_literal,bendCylinderBaseline_on_join a j m u s]
  by_cases hL : p.1 ∈ ordinaryOpenMark a false
  · obtain ⟨s,hs⟩ := ordinaryOpenMark_subset a false hL
    exact h false s p.2 (Prod.ext hs rfl)
  · by_cases hR : p.1 ∈ ordinaryOpenMark a true
    · obtain ⟨s,hs⟩ := ordinaryOpenMark_subset a true hR
      exact h true s p.2 (Prod.ext hs rfl)
    · exact joinCylinderTrack_off_ordinary a m p hL hR

theorem joinTrack_eq_baseline_off_ordinary_taper {Q : LevelTree} (a : PortIndex Q 1)
    (m : unitInterval) (z : Plane) (hz : z ∉ ordinaryTaperSupport a) :
    joinTrack a (m,z) = coreJoinBaseline a (m,z) := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  apply Subtype.ext
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with h | h
  · let p : closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
      ⟨z,mem_closedBall_zero_iff.mpr h⟩
    exact (joinTrack_disk a m p).trans (coreJoinBaseline_disk a m p).symm
  · let p : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) := ⟨z,h⟩
    exact (joinTrack_cylinder a m p).trans ((joinCylinder_off_taper a m (coreExteriorCoordinates hr p)
      (fun hd => hz ⟨p,hd,rfl⟩)).trans (coreJoinBaseline_cylinder a m p).symm)

theorem joinTrack_fixed_off_taper {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (z : Plane) (hz : z ∉ joinTaperSupport a) :
    joinTrack a (m,z) = actualExtendedCore Q a z := by
  rw [joinTrack_eq_baseline_off_ordinary_taper a m z (fun h => hz (Or.inl h))]
  by_cases hb : Q.sign 1 a.1 a.2 = true
  · rw [coreJoinBaseline,dite_eq_left hb]
    exact negativeCoreTrack_fixed_off_taper a hb m z (fun h => hz (Or.inr (by rw [ite_eq_left hb]; exact h)))
  · rw [coreJoinBaseline,dite_eq_right hb]
    rfl

theorem joinTrack_fixed {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (z : Plane) (hz : z ∉ joinSupport a) :
    joinTrack a (m,z) = actualExtendedCore Q a z :=
  joinTrack_fixed_off_taper a m z (fun h => hz (joinTaperSupport_subset a h))

end Poincare4D.A9X
