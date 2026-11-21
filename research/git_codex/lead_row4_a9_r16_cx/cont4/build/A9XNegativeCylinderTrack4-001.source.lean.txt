import A9XRightBendSupport4
import A9XLeftCylinderTrack4

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def rightBendLocalMotion {Q : LevelTree} (a : PortIndex Q 1) :
    C(LeftBendMotionDomain,Stage Q 2) := by
  have h : Continuous (fun p : LeftBendMotionDomain => (p.1.val,p.2.1.val,p.2.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact (rawCoreStage a).comp ⟨fun p =>
    ⟨rightBendRaw p.1.val p.2.1.val p.2.2.val,
      rightBendRaw_closedCross p.1 p.2.1 (leftBendParameter_bound p.2.2)⟩,
    (rightBendRaw_continuous.comp h).subtype_mk _⟩

theorem rightBendLocalMotion_literal {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (s : LeftBendParameter) :
    rightBendLocalMotion a (0,u,s) = extendedCoreCylinderStage Q a (rightBendMark a s,u) := by
  rw [rightBendMark_read]
  change rawCoreStage a ⟨rightBendRaw 0 u.val s.val,_⟩ =
    extendedCoreCylinderStage Q a (localCylinderPortParam a (rightBendTime s) u)
  apply rawCoreStage_generator a (rightBendTime s)
  rw [hs]
  exact (rightBendRaw_literal s.val (leftBendParameter_bound s) u).choose_spec

theorem rightBendLocalMotion_fixed {Q : LevelTree} (a : PortIndex Q 1)
    (m u : unitInterval) (s : LeftBendParameter) (h : bendWidth u.val ≤ |s.val|) :
    rightBendLocalMotion a (m,u,s) = rightBendLocalMotion a (0,u,s) := by
  change rawCoreStage a ⟨rightBendRaw m.val u.val s.val,_⟩ =
    rawCoreStage a ⟨rightBendRaw 0 u.val s.val,_⟩
  exact congrArg (rawCoreStage a) (Subtype.ext (rightBendRaw_stationary m.val u.val s.val h))

private def cylinderPieces {Q : LevelTree} (a : PortIndex Q 1) :
    Bool → Set ((unitInterval × coreCylinderDomain Q a))
  | true => (fun p => p.2.1) ⁻¹' rightBendClosedMark a
  | false => (fun p => p.2.1) ⁻¹' (rightBendOpenMark a)ᶜ

private def cylinderPieceMap {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) :
    ∀ b, C(cylinderPieces a b,Stage Q 2)
  | true => (rightBendLocalMotion a).comp ⟨fun p =>
      (p.val.1,p.val.2.2,rightBendRead a ⟨p.val.2.1,p.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          ((rightBendRead a).continuous.comp
            ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))⟩
  | false => (leftBendCylinderTrack a hs).comp ⟨Subtype.val,continuous_subtype_val⟩

private theorem cylinderPieces_closed {Q : LevelTree} (a : PortIndex Q 1)
    (b : Bool) : IsClosed (cylinderPieces a b) := by
  cases b
  · exact (rightBendOpenMark_open a).isClosed_compl.preimage (continuous_fst.comp continuous_snd)
  · exact (rightBendClosedMark_closed a).preimage (continuous_fst.comp continuous_snd)

private theorem cylinderPieces_cover {Q : LevelTree} (a : PortIndex Q 1) :
    ⋃ b, cylinderPieces a b = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases h : p.2.1 ∈ rightBendOpenMark a
  · exact mem_iUnion.mpr ⟨true,rightBendOpenMark_subset a h⟩
  · exact mem_iUnion.mpr ⟨false,h⟩

private theorem cylinderPieces_agree {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) :
    ∀ i j p (hi : p ∈ cylinderPieces a i) (hj : p ∈ cylinderPieces a j),
      cylinderPieceMap a hs i ⟨p,hi⟩ = cylinderPieceMap a hs j ⟨p,hj⟩ := by
  have he (p : (unitInterval × coreCylinderDomain Q a)) (h₁ : p ∈ cylinderPieces a true)
      (h₂ : p ∈ cylinderPieces a false) :
      cylinderPieceMap a hs true ⟨p,h₁⟩ = cylinderPieceMap a hs false ⟨p,h₂⟩ := by
    let s := rightBendRead a ⟨p.2.1,h₁⟩
    have hm : rightBendMark a s = p.2.1 := rightBendRead_apply a _
    have hw : |s.val| = 1/64 := rightBendMark_off_open_eq a s (hm.symm ▸ h₂)
    have hb : bendWidth p.2.2.val ≤ |s.val| := by
      rw [hw]
      linarith [(bendWidth_bounds p.2.2).2.1,p.2.2.property.2]
    have hl : p.2.1 ∉ leftBendOpenMark a :=
      fun h => Set.disjoint_left.mp (bendClosedMarks_disjoint a) (leftBendOpenMark_subset a h) h₁
    change rightBendLocalMotion a (p.1,p.2.2,s) = leftBendCylinderTrack a hs p
    rw [rightBendLocalMotion_fixed a p.1 p.2.2 s hb,rightBendLocalMotion_literal a hs,hm]
    exact (leftBendCylinderTrack_off_open a hs p.1 p.2 hl).symm
  intro i j p hi hj
  cases i <;> cases j
  · rfl
  · exact (he p hj hi).symm
  · exact he p hi hj
  · rfl

/-- The simultaneous rounding on the compact cylinder underlying the
negative extended core. The two angular bands are disjoint. -/
def negativeBendCylinderTrack {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) : C((unitInterval × coreCylinderDomain Q a),Stage Q 2) :=
  ContinuousMap.liftClosedCover (cylinderPieces a) (cylinderPieceMap a hs)
    (cylinderPieces_agree a hs) (cylinderPieces_cover a) (cylinderPieces_closed a)
    (locallyFinite_of_finite _)

theorem negativeBendCylinderTrack_right {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m u : unitInterval) (s : LeftBendParameter) :
    negativeBendCylinderTrack a hs (m,rightBendMark a s,u) = rightBendLocalMotion a (m,u,s) := by
  have hp : rightBendMark a s ∈ rightBendClosedMark a :=
    rightBendClosedMark_eq_range a ▸ mem_range_self s
  have he := ContinuousMap.liftClosedCover_coe (S := cylinderPieces a)
    (φ := cylinderPieceMap a hs) (hφ := cylinderPieces_agree a hs)
    (hcov := cylinderPieces_cover a) (hclosed := cylinderPieces_closed a)
    (hfinite := locallyFinite_of_finite _) (i := true) ⟨(m,rightBendMark a s,u),hp⟩
  change negativeBendCylinderTrack a hs (m,rightBendMark a s,u) =
    rightBendLocalMotion a (m,u,rightBendRead a ⟨rightBendMark a s,hp⟩) at he
  rwa [rightBendRead_at_mark] at he

theorem negativeBendCylinderTrack_off_right {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (h : p.1 ∉ rightBendOpenMark a) :
    negativeBendCylinderTrack a hs (m,p) = leftBendCylinderTrack a hs (m,p) :=
  ContinuousMap.liftClosedCover_coe (S := cylinderPieces a)
    (φ := cylinderPieceMap a hs) (hφ := cylinderPieces_agree a hs)
    (hcov := cylinderPieces_cover a) (hclosed := cylinderPieces_closed a)
    (hfinite := locallyFinite_of_finite _) (i := false) ⟨(m,p),h⟩

theorem negativeBendCylinderTrack_left {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m u : unitInterval) (s : LeftBendParameter) :
    negativeBendCylinderTrack a hs (m,leftBendMark a s,u) = leftBendLocalMotion a (m,u,s) := by
  have h : leftBendMark a s ∉ rightBendOpenMark a :=
    fun h => Set.disjoint_left.mp (bendClosedMarks_disjoint a) (mem_range_self s)
      (rightBendOpenMark_subset a h)
  rw [negativeBendCylinderTrack_off_right a hs m (leftBendMark a s,u) h,
    leftBendCylinderTrack_local a hs]

theorem negativeBendCylinderTrack_initial {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (p : coreCylinderDomain Q a) :
    negativeBendCylinderTrack a hs (0,p) = extendedCoreCylinderStage Q a p := by
  by_cases h : p.1 ∈ rightBendOpenMark a
  · have hm := rightBendOpenMark_subset a h
    rw [rightBendClosedMark_eq_range] at hm
    obtain ⟨x,hx⟩ := hm
    rcases p with ⟨z,u⟩
    change rightBendMark a x = z at hx
    subst z
    rw [negativeBendCylinderTrack_right a hs,rightBendLocalMotion_literal a hs]
  · rw [negativeBendCylinderTrack_off_right a hs 0 p h,leftBendCylinderTrack_initial a hs]

theorem negativeBendCylinderTrack_edge_fixed {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (ht : bendWidth p.2.val = 0) :
    negativeBendCylinderTrack a hs (m,p) = extendedCoreCylinderStage Q a p := by
  by_cases h : p.1 ∈ rightBendOpenMark a
  · have hm := rightBendOpenMark_subset a h
    rw [rightBendClosedMark_eq_range] at hm
    obtain ⟨x,hx⟩ := hm
    rcases p with ⟨z,u⟩
    change rightBendMark a x = z at hx
    subst z
    rw [negativeBendCylinderTrack_right a hs,rightBendLocalMotion_fixed a m u x
      (ht ▸ abs_nonneg _),rightBendLocalMotion_literal a hs]
  · rw [negativeBendCylinderTrack_off_right a hs m p h,
      leftBendCylinderTrack_edge_fixed a hs m p ht]

theorem negativeBendCylinderTrack_off_lower {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (ht : 0 < p.2.val) :
    negativeBendCylinderTrack a hs (m,p) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  by_cases h : p.1 ∈ rightBendOpenMark a
  · have hm := rightBendOpenMark_subset a h
    rw [rightBendClosedMark_eq_range] at hm
    obtain ⟨x,hx⟩ := hm
    rcases p with ⟨z,u⟩
    change rightBendMark a x = z at hx
    subst z
    rw [negativeBendCylinderTrack_right a hs]
    have hA := rightBendRaw_off_axes m u ht x.val
    exact rawCoreStage_off_lower a _ hA.1 hA.2
  · rw [negativeBendCylinderTrack_off_right a hs m p h]
    exact leftBendCylinderTrack_off_lower a hs m p ht

end Poincare4D.A9X
