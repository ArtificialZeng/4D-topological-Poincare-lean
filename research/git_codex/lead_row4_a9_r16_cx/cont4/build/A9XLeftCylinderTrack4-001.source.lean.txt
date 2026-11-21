import A9XLeftBendSupport4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

abbrev LeftBendMotionDomain := unitInterval × unitInterval × LeftBendParameter

def leftBendLocalMotion {Q : LevelTree} (a : PortIndex Q 1) :
    C(LeftBendMotionDomain,Stage Q 2) := by
  have h : Continuous (fun p : LeftBendMotionDomain => (p.1.val,p.2.1.val,p.2.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact (rawCoreStage a).comp ⟨fun p =>
    ⟨leftBendRaw p.1.val p.2.1.val p.2.2.val,
      leftBendRaw_closedCross p.1 p.2.1 (leftBendParameter_bound p.2.2)⟩,
    (leftBendRaw_continuous.comp h).subtype_mk _⟩

theorem leftBendLocalMotion_literal {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (s : LeftBendParameter) :
    leftBendLocalMotion a (0,u,s) = extendedCoreCylinderStage Q a (leftBendMark a s,u) := by
  obtain ⟨h,he⟩ := leftBendRaw_literal s.val (leftBendParameter_bound s) u
  have hcoord : leftBendRaw 0 u.val s.val =
      generatorLocalFlowCoords (Q.sign 1 a.1 a.2) (leftBendTime s) u := by
    rw [hs]
    exact he
  rw [leftBendMark_read]
  exact rawCoreStage_generator a (leftBendTime s) u ⟨_,_⟩ hcoord

theorem leftBendLocalMotion_fixed {Q : LevelTree} (a : PortIndex Q 1)
    (m u : unitInterval) (s : LeftBendParameter) (h : bendWidth u.val ≤ |s.val|) :
    leftBendLocalMotion a (m,u,s) = leftBendLocalMotion a (0,u,s) := by
  change rawCoreStage a ⟨leftBendRaw m.val u.val s.val,_⟩ =
    rawCoreStage a ⟨leftBendRaw 0 u.val s.val,_⟩
  exact congrArg (rawCoreStage a) (Subtype.ext (leftBend_stationary _ _ _ h))

theorem leftBendLocalMotion_off_lower {Q : LevelTree} (a : PortIndex Q 1)
    (m u : unitInterval) (s : LeftBendParameter) (hu : 0 < u.val) :
    leftBendLocalMotion a (m,u,s) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  have h := leftBendRaw_off_axes m u hu s.val
  exact rawCoreStage_off_lower a ⟨_,_⟩ h.1 h.2

private abbrev CylinderTrackDomain (Q : LevelTree) (a : PortIndex Q 1) :=
  unitInterval × coreCylinderDomain Q a

private def leftCylinderPieces {Q : LevelTree} (a : PortIndex Q 1) :
    Bool → Set (CylinderTrackDomain Q a)
  | true => (fun p => p.2.1) ⁻¹' leftBendClosedMark a
  | false => (fun p => p.2.1) ⁻¹' (leftBendOpenMark a)ᶜ

private def leftCylinderPiecesMap {Q : LevelTree} (a : PortIndex Q 1) :
    ∀ b, C(leftCylinderPieces a b,Stage Q 2)
  | true => (leftBendLocalMotion a).comp ⟨fun p =>
      (p.val.1,p.val.2.2,(leftBendOnMark a).symm ⟨p.val.2.1,p.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          ((leftBendOnMark a).symm.continuous.comp
            ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))⟩
  | false => (extendedCoreCylinderStage Q a).comp ⟨fun p => p.val.2,
      continuous_snd.comp continuous_subtype_val⟩

private theorem leftCylinderPieces_closed {Q : LevelTree} (a : PortIndex Q 1)
    (b : Bool) : IsClosed (leftCylinderPieces a b) := by
  cases b
  · exact (leftBendOpenMark_open a).isClosed_compl.preimage (continuous_fst.comp continuous_snd)
  · exact (leftBendClosedMark_closed a).preimage (continuous_fst.comp continuous_snd)

private theorem leftCylinderPieces_cover {Q : LevelTree} (a : PortIndex Q 1) :
    ⋃ b, leftCylinderPieces a b = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases h : p.2.1 ∈ leftBendOpenMark a
  · exact mem_iUnion.mpr ⟨true,leftBendOpenMark_subset a h⟩
  · exact mem_iUnion.mpr ⟨false,h⟩

private theorem leftCylinderPieces_agree {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) :
    ∀ i j p (hi : p ∈ leftCylinderPieces a i) (hj : p ∈ leftCylinderPieces a j),
      leftCylinderPiecesMap a i ⟨p,hi⟩ = leftCylinderPiecesMap a j ⟨p,hj⟩ := by
  have he (p : CylinderTrackDomain Q a) (h₁ : p ∈ leftCylinderPieces a true)
      (h₂ : p ∈ leftCylinderPieces a false) :
      leftCylinderPiecesMap a true ⟨p,h₁⟩ = leftCylinderPiecesMap a false ⟨p,h₂⟩ := by
    let s := (leftBendOnMark a).symm ⟨p.2.1,h₁⟩
    have hmark : leftBendMark a s = p.2.1 :=
      congrArg Subtype.val ((leftBendOnMark a).apply_symm_apply ⟨p.2.1,h₁⟩)
    have hw : |s.val| = 1/64 := leftBendMark_off_open_eq a s (hmark.symm ▸ h₂)
    have hp : bendWidth p.2.2.val ≤ |s.val| := by
      rw [hw]
      have h := (bendWidth_bounds p.2.2).2.1
      linarith [p.2.2.property.2]
    change leftBendLocalMotion a (p.1,p.2.2,s) = extendedCoreCylinderStage Q a p.2
    rw [leftBendLocalMotion_fixed a p.1 p.2.2 s hp,leftBendLocalMotion_literal a hs,hmark]
  intro i j p hi hj
  cases i <;> cases j
  · rfl
  · exact (he p hj hi).symm
  · exact he p hi hj
  · rfl

/-- On the same compact cylinder underlying the literal extended core,
round the first negative bend continuously at all cylinder times. -/
def leftBendCylinderTrack {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) : C(CylinderTrackDomain Q a,Stage Q 2) :=
  ContinuousMap.liftClosedCover (leftCylinderPieces a) (leftCylinderPiecesMap a)
    (leftCylinderPieces_agree a hs) (leftCylinderPieces_cover a) (leftCylinderPieces_closed a)
    (locallyFinite_of_finite _)

theorem leftBendCylinderTrack_local {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m u : unitInterval) (s : LeftBendParameter) :
    leftBendCylinderTrack a hs (m,leftBendMark a s,u) = leftBendLocalMotion a (m,u,s) := by
  have he := ContinuousMap.liftClosedCover_coe (S := leftCylinderPieces a)
    (φ := leftCylinderPiecesMap a) (hφ := leftCylinderPieces_agree a hs)
    (hcov := leftCylinderPieces_cover a) (hclosed := leftCylinderPieces_closed a)
    (hfinite := locallyFinite_of_finite _) (i := true)
    ⟨(m,leftBendMark a s,u),mem_range_self s⟩
  change leftBendCylinderTrack a hs (m,leftBendMark a s,u) =
    leftBendLocalMotion a (m,u,(leftBendOnMark a).symm ((leftBendOnMark a) s)) at he
  rw [(leftBendOnMark a).symm_apply_apply] at he
  exact he

theorem leftBendCylinderTrack_off_open {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (hp : p.1 ∉ leftBendOpenMark a) :
    leftBendCylinderTrack a hs (m,p) = extendedCoreCylinderStage Q a p :=
  ContinuousMap.liftClosedCover_coe (S := leftCylinderPieces a)
    (φ := leftCylinderPiecesMap a) (hφ := leftCylinderPieces_agree a hs)
    (hcov := leftCylinderPieces_cover a) (hclosed := leftCylinderPieces_closed a)
    (hfinite := locallyFinite_of_finite _) (i := false) ⟨(m,p),hp⟩

theorem leftBendCylinderTrack_initial {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (p : coreCylinderDomain Q a) :
    leftBendCylinderTrack a hs (0,p) = extendedCoreCylinderStage Q a p := by
  by_cases h : p.1 ∈ leftBendOpenMark a
  · obtain ⟨x,hx⟩ := leftBendOpenMark_subset a h
    rcases p with ⟨z,u⟩
    change leftBendMark a x = z at hx
    subst z
    rw [leftBendCylinderTrack_local a hs,leftBendLocalMotion_literal a hs]
  · exact leftBendCylinderTrack_off_open a hs 0 p h

theorem leftBendCylinderTrack_edge_fixed {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (ht : bendWidth p.2.val = 0) :
    leftBendCylinderTrack a hs (m,p) = extendedCoreCylinderStage Q a p := by
  by_cases h : p.1 ∈ leftBendOpenMark a
  · obtain ⟨x,hx⟩ := leftBendOpenMark_subset a h
    rcases p with ⟨z,u⟩
    change leftBendMark a x = z at hx
    subst z
    rw [leftBendCylinderTrack_local a hs,leftBendLocalMotion_fixed a m u x
      (ht ▸ abs_nonneg _),leftBendLocalMotion_literal a hs]
  · exact leftBendCylinderTrack_off_open a hs m p h

theorem leftBendCylinderTrack_off_lower {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (ht : 0 < p.2.val) :
    leftBendCylinderTrack a hs (m,p) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  by_cases h : p.1 ∈ leftBendOpenMark a
  · obtain ⟨x,hx⟩ := leftBendOpenMark_subset a h
    rcases p with ⟨z,u⟩
    change leftBendMark a x = z at hx
    subst z
    rw [leftBendCylinderTrack_local a hs]
    exact leftBendLocalMotion_off_lower a m u x ht
  · rw [leftBendCylinderTrack_off_open a hs m p h]
    exact extendedCoreCylinderStage_off Q a p.1 p.2 ht

end Poincare4D.A9X
