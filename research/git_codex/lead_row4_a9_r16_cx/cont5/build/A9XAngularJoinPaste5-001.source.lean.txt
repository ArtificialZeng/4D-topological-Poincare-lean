import A9XJoinMotion5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

abbrev JoinCylinderDomain {Q : LevelTree} (a : PortIndex Q 1) :=
  unitInterval × coreCylinderDomain Q a

private def anglePieces {Q : LevelTree} (a : PortIndex Q 1) (j : Bool) :
    Bool → Set (JoinCylinderDomain a)
  | false => (fun p => p.2.1) ⁻¹' (ordinaryOpenMark a j)ᶜ
  | true => (fun p => p.2.1) ⁻¹' ordinaryClosedMark a j

private theorem anglePieces_closed {Q : LevelTree} (a : PortIndex Q 1) (j : Bool) (i : Bool) :
    IsClosed (anglePieces a j i) := by
  cases i
  · exact (ordinaryOpenMark_open a j).isClosed_compl.preimage (continuous_fst.comp continuous_snd)
  · exact (ordinaryClosedMark_closed a j).preimage (continuous_fst.comp continuous_snd)

private theorem anglePieces_cover {Q : LevelTree} (a : PortIndex Q 1) (j : Bool) :
    ⋃ b, anglePieces a j b = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases h : p.2.1 ∈ ordinaryOpenMark a j
  · exact mem_iUnion.mpr ⟨true,ordinaryOpenMark_subset a j h⟩
  · exact mem_iUnion.mpr ⟨false,h⟩

section Patch

variable {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
variable (K : C(JoinCylinderDomain a,Stage Q 2))
variable (hK : ∀ m u s, K (m,ordinaryJoinMark a j s,u) =
  extendedCoreCylinderStage Q a (ordinaryJoinMark a j s,u))

private def anglePieceMap : ∀ b, C(anglePieces a j b,Stage Q 2)
  | false => K.comp ⟨Subtype.val,continuous_subtype_val⟩
  | true => (ordinaryJoinMotion a j).comp ⟨fun p =>
      (p.val.1,p.val.2.2,(ordinaryReadMark a j).symm ⟨p.val.2.1,p.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          ((ordinaryReadMark a j).symm.continuous.comp
            ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))⟩

include hK in
private theorem anglePieces_agree :
    ∀ i k p (hi : p ∈ anglePieces a j i) (hk : p ∈ anglePieces a j k),
      anglePieceMap a j K i ⟨p,hi⟩ = anglePieceMap a j K k ⟨p,hk⟩ := by
  have he (p : JoinCylinderDomain a) (hi : p ∈ anglePieces a j true)
      (ho : p ∈ anglePieces a j false) :
      anglePieceMap a j K true ⟨p,hi⟩ = anglePieceMap a j K false ⟨p,ho⟩ := by
    let s := (ordinaryReadMark a j).symm ⟨p.2.1,hi⟩
    have hm : ordinaryJoinMark a j s = p.2.1 :=
      congrArg Subtype.val ((ordinaryReadMark a j).apply_symm_apply ⟨p.2.1,hi⟩)
    have hw : |s.val| = joinBandWidth (Q.sign 1 a.1 a.2) :=
      ordinaryMark_off_open_boundary a j s (hm.symm ▸ ho)
    have ht : joinTaperWidth (Q.sign 1 a.1 a.2) p.2.2.val ≤ |s.val| :=
      hw.symm ▸ (joinTaperWidth_bounds _ p.2.2).2
    change ordinaryJoinMotion a j (p.1,p.2.2,s) = K p
    rw [ordinaryJoinMotion_fixed a j p.1 p.2.2 s ht,ordinaryJoinMotion_literal]
    have h := hK p.1 p.2.2 s
    rw [hm] at h ⊢
    exact h.symm
  intro i k p hi hk
  cases i <;> cases k
  · rfl
  · exact (he p hk hi).symm
  · exact he p hi hk
  · rfl

/-- Replace one ordinary angular band of a compact cylinder track, agreeing
on its boundary because the taper lies inside that band. -/
def pasteOrdinaryJoin : C(JoinCylinderDomain a,Stage Q 2) :=
  ContinuousMap.liftClosedCover (anglePieces a j) (anglePieceMap a j K)
    (anglePieces_agree a j K hK) (anglePieces_cover a j) (anglePieces_closed a j)
    (locallyFinite_of_finite _)

theorem pasteOrdinaryJoin_on (m u : unitInterval)
    (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    pasteOrdinaryJoin a j K hK (m,ordinaryJoinMark a j s,u) = ordinaryJoinMotion a j (m,u,s) := by
  have he := ContinuousMap.liftClosedCover_coe (S := anglePieces a j)
    (φ := anglePieceMap a j K) (hφ := anglePieces_agree a j K hK) (hcov := anglePieces_cover a j)
    (hclosed := anglePieces_closed a j) (hfinite := locallyFinite_of_finite _) (i := true)
    ⟨(m,ordinaryJoinMark a j s,u),mem_range_self s⟩
  change pasteOrdinaryJoin a j K hK (m,ordinaryJoinMark a j s,u) =
    ordinaryJoinMotion a j (m,u,(ordinaryReadMark a j).symm ((ordinaryReadMark a j) s)) at he
  rwa [Homeomorph.symm_apply_apply] at he

theorem pasteOrdinaryJoin_off (m : unitInterval) (p : coreCylinderDomain Q a)
    (hp : p.1 ∉ ordinaryOpenMark a j) : pasteOrdinaryJoin a j K hK (m,p) = K (m,p) :=
  ContinuousMap.liftClosedCover_coe (S := anglePieces a j)
    (φ := anglePieceMap a j K) (hφ := anglePieces_agree a j K hK) (hcov := anglePieces_cover a j)
    (hclosed := anglePieces_closed a j) (hfinite := locallyFinite_of_finite _) (i := false) ⟨(m,p),hp⟩

theorem pasteOrdinaryJoin_initial (h0 : ∀ p, K (0,p) = extendedCoreCylinderStage Q a p)
    (p : coreCylinderDomain Q a) :
    pasteOrdinaryJoin a j K hK (0,p) = extendedCoreCylinderStage Q a p := by
  by_cases hp : p.1 ∈ ordinaryOpenMark a j
  · obtain ⟨s,he⟩ := ordinaryOpenMark_subset a j hp
    rcases p with ⟨z,u⟩
    change ordinaryJoinMark a j s = z at he
    subst z
    exact (pasteOrdinaryJoin_on a j K hK 0 u s).trans (ordinaryJoinMotion_literal a j u s)
  · exact (pasteOrdinaryJoin_off a j K hK 0 p hp).trans (h0 p)

theorem pasteOrdinaryJoin_edge (m : unitInterval) (p : coreCylinderDomain Q a)
    (hp : joinTaperWidth (Q.sign 1 a.1 a.2) p.2.val = 0) :
    pasteOrdinaryJoin a j K hK (m,p) = K (m,p) := by
  by_cases he : p.1 ∈ ordinaryOpenMark a j
  · obtain ⟨s,hs⟩ := ordinaryOpenMark_subset a j he
    rcases p with ⟨z,u⟩
    change ordinaryJoinMark a j s = z at hs
    subst z
    exact (pasteOrdinaryJoin_on a j K hK m u s).trans
      ((ordinaryJoinMotion_fixed a j m u s (hp ▸ abs_nonneg _)).trans
        ((ordinaryJoinMotion_literal a j u s).trans (hK m u s).symm))
  · exact pasteOrdinaryJoin_off a j K hK m p he

theorem pasteOrdinaryJoin_off_lower
    (hK' : ∀ m (p : coreCylinderDomain Q a), 0 < p.2.val →
      K (m,p) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1)
    (m : unitInterval) (p : coreCylinderDomain Q a) (hp : 0 < p.2.val) :
    pasteOrdinaryJoin a j K hK (m,p) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  by_cases he : p.1 ∈ ordinaryOpenMark a j
  · obtain ⟨s,hs⟩ := ordinaryOpenMark_subset a j he
    rcases p with ⟨z,u⟩
    change ordinaryJoinMark a j s = z at hs
    subst z
    rw [pasteOrdinaryJoin_on]
    exact ordinaryJoinMotion_interior a j m u s hp
  · rw [pasteOrdinaryJoin_off a j K hK m p he]
    exact hK' m p hp

end Patch

end Poincare4D.A9X
