import MarkedFingerBounds
import WholeCoreFingerMove

/-! The marked one-sided finger on the ENTIRE existing finite-kink core.
The initial map and whole outer marking are literally unchanged. The same
previously derived scale is used, with new explicit bounds verifying that
ALL normal parameters remain in the actual free chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.CoreReembedding.ActualMarkedFinger
open Set Metric Topology KinkyPlumbing ContinuousMap
open ActualConnectedFinger (Disk scale scale_pos scale_lt)
open WholeCoreFingerMove (OldDisk inner outer localCoordinate embedSource)
open MarkedFinger (Time)
variable {n : ℕ}

def coordinates (c : Time) (z : Disk) : FiniteNormalGerms.outsideSource n :=
  ⟨scale • MarkedFingerBounds.normalized c z,by
    have hb : ‖scale • MarkedFingerBounds.normalized c z‖ < 1/16 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale_pos]
      have h := mul_lt_mul_of_pos_left (MarkedFingerBounds.normalized_bound c z) scale_pos
      nlinarith [scale_lt]
    exact ⟨ActualFingerPair.small_mem_freeBase
      ⟨_,mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt hb)⟩,
      (norm_snd_le _).trans_lt (hb.trans (by norm_num [GlobalSelfPlumbing.normalRadius]))⟩⟩

def map (sign : Fin n → Bool) (c : Time) (z : Disk) : FiniteKinkPlumbing.Space sign :=
  FiniteNormalGerms.outsideChart sign (coordinates c z)

def initialTime : Time := ⟨0,le_rfl,by norm_num [MarkedFinger.maximum,MarkedFinger.a,RelativeConnectedFinger.a]⟩

theorem continuous_joint (sign : Fin n → Bool) : Continuous (fun p : Time × Disk => map sign p.1 p.2) := by
  have hn : Continuous (fun p : ℝ × Plane => MarkedFingerBounds.normalized p.1 p.2) :=
    (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.continuous.comp
      MarkedFinger.contDiff_joint.continuous
  have hp : Continuous (fun p : Time × Disk => scale • MarkedFingerBounds.normalized p.1 p.2) :=
    (continuous_const : Continuous (fun _ : Time × Disk => scale)).smul
      (hn.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  exact (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).continuous.comp
    (hp.subtype_mk (fun p => (coordinates p.1 p.2).2))

theorem map_initial (sign : Fin n → Bool) (z : Disk) : map sign initialTime z =
    FiniteKinkCore.coreDisk sign (embedSource z) := by
  change map sign initialTime z = FiniteKinkCore.coreDisk sign
    (ActualFingerPair.sourcePoint (ActualConnectedFinger.sourceParameter z))
  rw [← ActualConnectedFinger.map_initial_actualCore]
  apply congrArg (FiniteNormalGerms.outsideChart sign)
  apply Subtype.ext
  change scale • MarkedFingerBounds.normalized 0 z = ActualConnectedFinger.coordinateFamily (-RelativeConnectedFinger.a) z
  rw [MarkedFingerBounds.normalized_initial,ActualConnectedFinger.coordinateFamily_initial]
  simp

theorem map_fixed_outer (sign : Fin n → Bool) (c : Time) (z : Disk) (hz : 7/4 ≤ ‖(z : Plane)‖) :
    map sign c z = map sign initialTime z := by
  have he := MarkedFinger.fixed_of_norm_ge c hz
  apply congrArg (FiniteNormalGerms.outsideChart sign)
  apply Subtype.ext
  change scale • (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm (MarkedFinger.map c z) =
    scale • (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm (MarkedFinger.map 0 z)
  rw [he]

theorem map_eq_iff (sign : Fin n → Bool) (c : Time) (z v : Disk) :
    map sign c z = map sign c v ↔ MarkedFinger.map c z = MarkedFinger.map c v := by
  change FiniteNormalGerms.outsideChart sign (coordinates c z) =
    FiniteNormalGerms.outsideChart sign (coordinates c v) ↔ _
  rw [(FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective.eq_iff,Subtype.ext_iff]
  exact ((Homeomorph.smulOfNeZero scale (ne_of_gt scale_pos)).injective.eq_iff).trans
    (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.injective.eq_iff

theorem local_initial (sign : Fin n → Bool) (z : inner n) :
    map sign initialTime (localCoordinate z) = FiniteKinkCore.coreDisk sign z.1 := by
  rw [map_initial,WholeCoreFingerMove.embedSource_localCoordinate]

theorem local_boundary (sign : Fin n → Bool) (c : Time) (z : OldDisk n)
    (hi : z ∈ inner n) (ho : z ∈ outer n) :
    map sign c (localCoordinate ⟨z,hi⟩) = FiniteKinkCore.coreDisk sign z := by
  have he : ‖(z : Plane)‖ = 2*scale := le_antisymm hi ho
  have hc : ‖(localCoordinate ⟨z,hi⟩ : Plane)‖ = 2 := by
    rw [WholeCoreFingerMove.localCoordinate_norm,he,mul_div_cancel_right₀ _ (ne_of_gt scale_pos)]
  rw [map_fixed_outer sign c _ (by rw [hc];norm_num)]
  exact local_initial sign ⟨z,hi⟩

/-- Whole-old-core separation, including all old local plumbing pieces. -/
theorem local_eq_outer_iff (sign : Fin n → Bool) (c : Time) (z : inner n) (v : outer n) :
    map sign c (localCoordinate z) = FiniteKinkCore.coreDisk sign v.1 ↔ z.1=v.1 := by
  constructor
  · intro h
    have he := (ActualCoreFreeChart.outsideChart_eq_core_iff sign (coordinates c (localCoordinate z)) v.1).mp h
    by_cases hw : MarkedFinger.weight (localCoordinate z) = 0
    · have hi : map sign c (localCoordinate z) = map sign initialTime (localCoordinate z) := by
        apply congrArg (FiniteNormalGerms.outsideChart sign)
        apply Subtype.ext
        change scale • MarkedFingerBounds.normalized c (localCoordinate z) =
          scale • MarkedFingerBounds.normalized 0 (localCoordinate z)
        rw [MarkedFingerBounds.normalized_fixed c hw,MarkedFingerBounds.normalized_initial]
      exact WholeCoreFingerMove.old_core_injective_at_inner sign z v.1
        ((local_initial sign z).symm.trans (hi.symm.trans h))
    · have hn := MarkedFingerBounds.active_base_norm c hw
      have hb := congrArg Prod.fst he
      have hscaled : ‖(coordinates (n := n) c (localCoordinate z)).val.1‖ < (7/4)*scale := by
        change ‖scale • (MarkedFingerBounds.normalized c (localCoordinate z)).1‖ < _
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale_pos]
        nlinarith [scale_pos]
      rw [hb] at hscaled
      have hv := v.2
      change 2*scale ≤ ‖(v.1 : Plane)‖ at hv
      exfalso
      nlinarith [scale_pos]
  · intro h
    exact (local_boundary sign c z.1 z.2 (h.symm ▸ v.2)).trans
      (congrArg (FiniteKinkCore.coreDisk sign) h)

def pieces (n : ℕ) : Bool → Set (Time × OldDisk n)
  | false => {p | p.2 ∈ outer n}
  | true => {p | p.2 ∈ inner n}

def innerInput : C(pieces n true,Time × Disk) where
  toFun p := (p.1.1,localCoordinate ⟨p.1.2,p.2⟩)
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (WholeCoreFingerMove.continuous_localCoordinate.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))

def localFamily (sign : Fin n → Bool) : C(Time × Disk,FiniteKinkPlumbing.Space sign) :=
  ⟨fun p => map sign p.1 p.2,continuous_joint sign⟩

def innerMap (sign : Fin n → Bool) : C(pieces n true,FiniteKinkPlumbing.Space sign) :=
  (localFamily sign).comp innerInput
def outerMap (sign : Fin n → Bool) : C(pieces n false,FiniteKinkPlumbing.Space sign) :=
  ⟨fun p => FiniteKinkCore.coreDisk sign p.1.2,
    (FiniteKinkCore.coreDisk sign).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
def pieceMap (sign : Fin n → Bool) : ∀ b,C(pieces n b,FiniteKinkPlumbing.Space sign)
  | false => outerMap sign
  | true => innerMap sign

theorem pieceMap_compatible (sign : Fin n → Bool) (b d : Bool) (p : Time × OldDisk n)
    (hb : p ∈ pieces n b) (hd : p ∈ pieces n d) : pieceMap sign b ⟨p,hb⟩ = pieceMap sign d ⟨p,hd⟩ := by
  cases b <;> cases d
  · rfl
  · exact (local_boundary sign p.1 p.2 hd hb).symm
  · exact local_boundary sign p.1 p.2 hb hd
  · rfl

theorem pieces_cover (n : ℕ) : ⋃ b,pieces n b=univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total (2*scale) ‖(p.2 : Plane)‖ with h|h
  · exact mem_iUnion.mpr ⟨false,h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩
theorem isClosed_pieces (n : ℕ) (b : Bool) : IsClosed (pieces n b) := by
  cases b
  · exact isClosed_le continuous_const ((continuous_subtype_val.comp continuous_snd).norm)
  · exact isClosed_le ((continuous_subtype_val.comp continuous_snd).norm) continuous_const

def family (sign : Fin n → Bool) : C(Time × OldDisk n,FiniteKinkPlumbing.Space sign) :=
  ContinuousMap.liftClosedCover (pieces n) (pieceMap sign) (pieceMap_compatible sign)
    (pieces_cover n) (isClosed_pieces n) (locallyFinite_of_finite _)

theorem family_inner (sign : Fin n → Bool) (c : Time) (z : OldDisk n) (hz : z ∈ inner n) :
    family sign (c,z) = map sign c (localCoordinate ⟨z,hz⟩) :=
  ContinuousMap.liftClosedCover_coe (S := pieces n) (φ := pieceMap sign)
    (hφ := pieceMap_compatible sign) (hcov := pieces_cover n) (hclosed := isClosed_pieces n)
    (hfinite := locallyFinite_of_finite _) (i := true) ⟨(c,z),hz⟩
theorem family_outer (sign : Fin n → Bool) (c : Time) (z : OldDisk n) (hz : z ∈ outer n) :
    family sign (c,z) = FiniteKinkCore.coreDisk sign z :=
  ContinuousMap.liftClosedCover_coe (S := pieces n) (φ := pieceMap sign)
    (hφ := pieceMap_compatible sign) (hcov := pieces_cover n) (hclosed := isClosed_pieces n)
    (hfinite := locallyFinite_of_finite _) (i := false) ⟨(c,z),hz⟩

theorem family_initial (sign : Fin n → Bool) (z : OldDisk n) :
    family sign (initialTime,z) = FiniteKinkCore.coreDisk sign z := by
  by_cases hz : z ∈ inner n
  · rw [family_inner sign _ z hz,local_initial]
  · exact family_outer sign _ z (WholeCoreFingerMove.outer_of_not_inner hz)

theorem family_outerCircle (sign : Fin n → Bool) (c : Time)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    family sign (c,⟨z,mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp z.2).le⟩) =
      FiniteKinkPlumbing.outerMark sign (z,GlobalPlumbingCore.normalZero) := by
  rw [family_outer]
  · exact FiniteKinkCore.core_outerCircle sign z
  · change 2*scale ≤ ‖(z : Plane)‖
    rw [mem_sphere_zero_iff_norm.mp z.2]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [FiniteKinkPorts.outerRadius]
    linarith [scale_lt]


theorem local_final_fibers (sign : Fin n → Bool) (z v : Disk) :
    map sign MarkedFinger.finalTime z = map sign MarkedFinger.finalTime v ↔
      z=v ∨ ((z : Plane).im=(v : Plane).im ∧
        ((z : Plane).im=MarkedFinger.root ∨ (z : Plane).im= -MarkedFinger.root) ∧
        (((z : Plane).re=1 ∧ (v : Plane).re= -1) ∨ ((z : Plane).re= -1 ∧ (v : Plane).re=1))) := by
  rw [map_eq_iff]
  simpa only [MarkedFinger.finalTime,Subtype.coe_inj] using MarkedFinger.final_fibers (z : Plane) (v : Plane)

/-- The two new unordered pairs, in the literal rescaled source coordinates.
The membership proofs are propositions and do not add geometric input. -/
def newPair (z v : OldDisk n) : Prop :=
  ∃ (hz : z ∈ inner n) (hv : v ∈ inner n),
    (localCoordinate ⟨z,hz⟩ : Plane).im = (localCoordinate ⟨v,hv⟩ : Plane).im ∧
    ((localCoordinate ⟨z,hz⟩ : Plane).im = MarkedFinger.root ∨
      (localCoordinate ⟨z,hz⟩ : Plane).im = -MarkedFinger.root) ∧
    (((localCoordinate ⟨z,hz⟩ : Plane).re = 1 ∧
        (localCoordinate ⟨v,hv⟩ : Plane).re = -1) ∨
      ((localCoordinate ⟨z,hz⟩ : Plane).re = -1 ∧
        (localCoordinate ⟨v,hv⟩ : Plane).re = 1))

/-- Complete whole-source fibers: the old prescribed double pairs persist,
exactly two new pairs occur, and there are no other collisions. -/
theorem final_fibers (sign : Fin n → Bool) (z v : OldDisk n) :
    family sign (MarkedFinger.finalTime,z) =
      family sign (MarkedFinger.finalTime,v) ↔
    z = v ∨ (∃ k b, z = FiniteKinkCore.sourceCenter (k,b) ∧
      v = FiniteKinkCore.sourceCenter (k,!b)) ∨ newPair z v := by
  have hmain : family sign (MarkedFinger.finalTime,z) =
      family sign (MarkedFinger.finalTime,v) ↔
      FiniteKinkCore.coreDisk sign z = FiniteKinkCore.coreDisk sign v ∨ newPair z v := by
    constructor
    · intro h
      by_cases hz : z ∈ inner n <;> by_cases hv : v ∈ inner n
      · rw [family_inner sign _ z hz, family_inner sign _ v hv] at h
        rcases (local_final_fibers sign _ _).mp h with he | he
        · exact Or.inl (congrArg (FiniteKinkCore.coreDisk sign)
            ((WholeCoreFingerMove.embedSource_localCoordinate ⟨z,hz⟩).symm.trans
              ((congrArg embedSource he).trans (WholeCoreFingerMove.embedSource_localCoordinate ⟨v,hv⟩))))
        · exact Or.inr ⟨hz,hv,he⟩
      · have hvo : v ∈ outer n := WholeCoreFingerMove.outer_of_not_inner hv
        rw [family_inner sign _ z hz, family_outer sign _ v hvo] at h
        exact Or.inl (congrArg (FiniteKinkCore.coreDisk sign)
          ((local_eq_outer_iff sign _ ⟨z,hz⟩ ⟨v,hvo⟩).mp h))
      · have hzo : z ∈ outer n := WholeCoreFingerMove.outer_of_not_inner hz
        rw [family_outer sign _ z hzo, family_inner sign _ v hv] at h
        exact Or.inl (congrArg (FiniteKinkCore.coreDisk sign)
          ((local_eq_outer_iff sign _ ⟨v,hv⟩ ⟨z,hzo⟩).mp h.symm).symm)
      · rw [family_outer sign _ z (WholeCoreFingerMove.outer_of_not_inner hz), family_outer sign _ v (WholeCoreFingerMove.outer_of_not_inner hv)] at h
        exact Or.inl h
    · rintro (h | ⟨hz,hv,he⟩)
      · by_cases hz : z ∈ inner n
        · exact congrArg (fun x => family sign (MarkedFinger.finalTime,x))
            (WholeCoreFingerMove.old_core_injective_at_inner sign ⟨z,hz⟩ v h)
        · by_cases hv : v ∈ inner n
          · exact congrArg (fun x => family sign (MarkedFinger.finalTime,x))
              (WholeCoreFingerMove.old_core_injective_at_inner sign ⟨v,hv⟩ z h.symm).symm
          · rw [family_outer sign _ z (WholeCoreFingerMove.outer_of_not_inner hz), family_outer sign _ v (WholeCoreFingerMove.outer_of_not_inner hv)]
            exact h
      · rw [family_inner sign _ z hz, family_inner sign _ v hv]
        exact (local_final_fibers sign _ _).mpr (Or.inr he)
  rw [hmain, FiniteKinkCore.core_eq_iff]
  exact or_assoc


/-- A whole source annulus is fixed, so all original remote plumbing germs
are preserved, rather than just their distinguished source points. -/
theorem family_fixed_outer_annulus (sign : Fin n → Bool) (c : Time) (z : OldDisk n)
    (hz : (7/4)*scale ≤ ‖(z : Plane)‖) :
    family sign (c,z) = FiniteKinkCore.coreDisk sign z := by
  by_cases hi : z ∈ inner n
  · rw [family_inner sign c z hi,map_fixed_outer sign c]
    · exact local_initial sign ⟨z,hi⟩
    · rw [WholeCoreFingerMove.localCoordinate_norm]
      exact (le_div_iff₀ scale_pos).mpr hz
  · exact family_outer sign c z (WholeCoreFingerMove.outer_of_not_inner hi)

end Poincare4D.CoreReembedding.ActualMarkedFinger
