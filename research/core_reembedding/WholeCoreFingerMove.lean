import ActualConnectedFinger
import ActualCoreFreeChart
import NormalizedConnectedBounds

/-! A genuine continuous, boundary-relative pair birth on the ENTIRE existing
finite-kink core disk. The local family is pasted to the unchanged old core
on a closed cover. The base-radius inequality and the whole-old-core inverse
chart exclude any collision with its exterior except the identical seam point.
This is not yet the complement pi-one improvement of Freedman Lemma 3.1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WholeCoreFingerMove
open Set Metric Topology KinkyPlumbing ContinuousMap
open ActualConnectedFinger (Disk Time scale scale_pos scale_lt)
variable {n : ℕ}

abbrev OldDisk (n : ℕ) := FiniteKinkCore.SourceDisk n

def inner (n : ℕ) : Set (OldDisk n) := {z | ‖(z : Plane)‖ ≤ 2 * scale}
def outer (n : ℕ) : Set (OldDisk n) := {z | 2 * scale ≤ ‖(z : Plane)‖}

def localCoordinate (z : inner n) : Disk :=
  ⟨scale⁻¹ • (z.1 : Plane), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr scale_pos)]
    simpa only [inv_mul_eq_div] using (div_le_iff₀ scale_pos).mpr z.2)⟩

theorem localCoordinate_norm (z : inner n) :
    ‖(localCoordinate z : Plane)‖ = ‖(z.1 : Plane)‖ / scale := by
  change ‖scale⁻¹ • (z.1 : Plane)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr scale_pos), inv_mul_eq_div]

theorem continuous_localCoordinate : Continuous (localCoordinate (n := n)) := by
  exact ((continuous_const : Continuous (fun _ : inner n => scale⁻¹)).smul
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

def embedSource (z : Disk) : OldDisk n :=
  ActualFingerPair.sourcePoint (ActualConnectedFinger.sourceParameter z)

@[simp] theorem embedSource_val (z : Disk) : (embedSource (n := n) z : Plane) = scale • (z : Plane) := rfl

theorem embedSource_localCoordinate (z : inner n) : embedSource (localCoordinate z) = z.1 := by
  apply Subtype.ext
  change scale • (scale⁻¹ • (z.1 : Plane)) = (z.1 : Plane)
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt scale_pos), one_smul]

theorem local_initial (sign : Fin n → Bool) (z : inner n) :
    ActualConnectedFinger.map sign ActualConnectedFinger.initialTime (localCoordinate z) =
      FiniteKinkCore.coreDisk sign z.1 := by
  rw [ActualConnectedFinger.map_initial_actualCore]
  exact congrArg (FiniteKinkCore.coreDisk sign) (embedSource_localCoordinate z)

theorem local_boundary (sign : Fin n → Bool) (t : Time) (z : OldDisk n)
    (hi : z ∈ inner n) (ho : z ∈ outer n) :
    ActualConnectedFinger.map sign t (localCoordinate ⟨z, hi⟩) =
      FiniteKinkCore.coreDisk sign z := by
  have he : ‖(z : Plane)‖ = 2 * scale := le_antisymm hi ho
  have hc : ‖(localCoordinate ⟨z, hi⟩ : Plane)‖ = 2 := by
    rw [localCoordinate_norm, he, mul_div_cancel_right₀ _ (ne_of_gt scale_pos)]
  rw [ActualConnectedFinger.map_fixed_outer sign t _ (by rw [hc]; norm_num)]
  exact local_initial sign ⟨z, hi⟩

def pieces (n : ℕ) : Bool → Set (Time × OldDisk n)
  | false => {p | p.2 ∈ outer n}
  | true => {p | p.2 ∈ inner n}

def innerInput : C(pieces n true, Time × Disk) where
  toFun p := (p.1.1, localCoordinate ⟨p.1.2, p.2⟩)
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_localCoordinate.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))

def localFamily (sign : Fin n → Bool) : C(Time × Disk, FiniteKinkPlumbing.Space sign) :=
  ⟨fun p => ActualConnectedFinger.map sign p.1 p.2, ActualConnectedFinger.continuous_joint sign⟩

def innerMap (sign : Fin n → Bool) : C(pieces n true, FiniteKinkPlumbing.Space sign) :=
  (localFamily sign).comp innerInput

def outerMap (sign : Fin n → Bool) : C(pieces n false, FiniteKinkPlumbing.Space sign) :=
  ⟨fun p => FiniteKinkCore.coreDisk sign p.1.2,
    (FiniteKinkCore.coreDisk sign).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩

def pieceMap (sign : Fin n → Bool) : ∀ b, C(pieces n b, FiniteKinkPlumbing.Space sign)
  | false => outerMap sign
  | true => innerMap sign

theorem pieceMap_compatible (sign : Fin n → Bool) (b c : Bool) (p : Time × OldDisk n)
    (hb : p ∈ pieces n b) (hc : p ∈ pieces n c) :
    pieceMap sign b ⟨p, hb⟩ = pieceMap sign c ⟨p, hc⟩ := by
  cases b <;> cases c
  · rfl
  · exact (local_boundary sign p.1 p.2 hc hb).symm
  · exact local_boundary sign p.1 p.2 hb hc
  · rfl

theorem pieces_cover (n : ℕ) : ⋃ b, pieces n b = univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total (2 * scale) ‖(p.2 : Plane)‖ with h | h
  · exact mem_iUnion.mpr ⟨false, h⟩
  · exact mem_iUnion.mpr ⟨true, h⟩

theorem isClosed_pieces (n : ℕ) (b : Bool) : IsClosed (pieces n b) := by
  cases b
  · exact isClosed_le continuous_const ((continuous_subtype_val.comp continuous_snd).norm)
  · exact isClosed_le ((continuous_subtype_val.comp continuous_snd).norm) continuous_const

/-- The entire original source disk, with one jointly continuous family. -/
def family (sign : Fin n → Bool) : C(Time × OldDisk n, FiniteKinkPlumbing.Space sign) :=
  ContinuousMap.liftClosedCover (pieces n) (pieceMap sign) (pieceMap_compatible sign)
    (pieces_cover n) (isClosed_pieces n) (locallyFinite_of_finite _)

theorem family_inner (sign : Fin n → Bool) (t : Time) (z : OldDisk n) (hz : z ∈ inner n) :
    family sign (t, z) = ActualConnectedFinger.map sign t (localCoordinate ⟨z, hz⟩) :=
  ContinuousMap.liftClosedCover_coe (S := pieces n) (φ := pieceMap sign)
    (hφ := pieceMap_compatible sign) (hcov := pieces_cover n) (hclosed := isClosed_pieces n)
    (hfinite := locallyFinite_of_finite _) (i := true) ⟨(t, z), hz⟩

theorem family_outer (sign : Fin n → Bool) (t : Time) (z : OldDisk n) (hz : z ∈ outer n) :
    family sign (t, z) = FiniteKinkCore.coreDisk sign z :=
  ContinuousMap.liftClosedCover_coe (S := pieces n) (φ := pieceMap sign)
    (hφ := pieceMap_compatible sign) (hcov := pieces_cover n) (hclosed := isClosed_pieces n)
    (hfinite := locallyFinite_of_finite _) (i := false) ⟨(t, z), hz⟩

theorem family_initial (sign : Fin n → Bool) (z : OldDisk n) :
    family sign (ActualConnectedFinger.initialTime, z) = FiniteKinkCore.coreDisk sign z := by
  rcases le_total (2 * scale) ‖(z : Plane)‖ with h | h
  · exact family_outer sign _ z h
  · rw [family_inner sign _ z h]
    exact local_initial sign ⟨z, h⟩

/-- The original entire outer marking is unchanged at every time. -/
theorem family_outerCircle (sign : Fin n → Bool) (t : Time)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    family sign (t, ⟨z, mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp z.2).le⟩) =
      FiniteKinkPlumbing.outerMark sign (z, GlobalPlumbingCore.normalZero) := by
  rw [family_outer]
  · exact FiniteKinkCore.core_outerCircle sign z
  · change 2 * scale ≤ ‖(z : Plane)‖
    rw [mem_sphere_zero_iff_norm.mp z.2]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [FiniteKinkPorts.outerRadius]
    linarith [scale_lt]

/-- No hidden collision with ANY unchanged part of the old core. The exact
whole-old-core chart lemma handles local patches and quotient seams too. -/
theorem local_eq_outer_iff (sign : Fin n → Bool) (t : Time) (z : inner n) (v : outer n) :
    ActualConnectedFinger.map sign t (localCoordinate z) = FiniteKinkCore.coreDisk sign v.1 ↔
      z.1 = v.1 := by
  constructor
  · intro h
    have he := (ActualCoreFreeChart.outsideChart_eq_core_iff sign
      (ActualConnectedFinger.coordinates t (localCoordinate z)) v.1).mp h
    have hb : (ActualConnectedFinger.coordinateFamily t (localCoordinate z)).1 = (v.1 : Plane) :=
      congrArg Prod.fst he
    have hnorm := NormalizedConnectedBounds.scaled_base_norm_le t.2 scale scale_pos.le
      (localCoordinate z : Plane)
    change ‖(ActualConnectedFinger.coordinateFamily t (localCoordinate z)).1‖ ≤
      scale * ‖(localCoordinate z : Plane)‖ at hnorm
    have heq : scale * ‖(localCoordinate z : Plane)‖ = ‖(z.1 : Plane)‖ := by
      rw [localCoordinate_norm]
      field_simp [ne_of_gt scale_pos]
    rw [heq, hb] at hnorm
    have hrad : ‖(z.1 : Plane)‖ = 2 * scale := le_antisymm z.2 (v.2.trans hnorm)
    rw [local_boundary sign t z.1 z.2 hrad.ge] at h
    have hi := (ActualCoreFreeChart.outsideChart_eq_core_iff sign
      (ActualConnectedFinger.coordinates ActualConnectedFinger.initialTime (localCoordinate z)) v.1).mp
      ((local_initial sign z).trans h)
    change ActualConnectedFinger.coordinateFamily (-RelativeConnectedFinger.a)
      (localCoordinate z) = ((v.1 : Plane), 0) at hi
    rw [ActualConnectedFinger.coordinateFamily_initial] at hi
    have hbase : scale • (localCoordinate z : Plane) = (v.1 : Plane) := congrArg Prod.fst hi
    have hz : scale • (localCoordinate z : Plane) = (z.1 : Plane) :=
      congrArg Subtype.val (embedSource_localCoordinate z)
    exact Subtype.ext (hz.symm.trans hbase)
  · intro h
    have ho : z.1 ∈ outer n := h.symm ▸ v.2
    exact (local_boundary sign t z.1 z.2 ho).trans (congrArg (FiniteKinkCore.coreDisk sign) h)


theorem outer_of_not_inner {z : OldDisk n} (hz : z ∉ inner n) : z ∈ outer n :=
  le_of_not_ge (show ¬ ‖(z : Plane)‖ ≤ 2 * scale from hz)

/-- The old core has no nontrivial fiber through the replacement disk. -/
theorem old_core_injective_at_inner (sign : Fin n → Bool) (z : inner n)
    (v : OldDisk n) (h : FiniteKinkCore.coreDisk sign z.1 = FiniteKinkCore.coreDisk sign v) :
    z.1 = v := by
  have he := (ActualCoreFreeChart.outsideChart_eq_core_iff sign
    (ActualConnectedFinger.coordinates ActualConnectedFinger.initialTime (localCoordinate z)) v).mp
    ((local_initial sign z).trans h)
  change ActualConnectedFinger.coordinateFamily (-RelativeConnectedFinger.a)
    (localCoordinate z) = ((v : Plane), 0) at he
  rw [ActualConnectedFinger.coordinateFamily_initial] at he
  have hb := congrArg Prod.fst he
  have hz := congrArg Subtype.val (embedSource_localCoordinate z)
  exact Subtype.ext (hz.symm.trans hb)

/-- The two new unordered pairs, in the literal rescaled source coordinates.
The membership proofs are propositions and do not add geometric input. -/
def newPair (z v : OldDisk n) : Prop :=
  ∃ (hz : z ∈ inner n) (hv : v ∈ inner n),
    (localCoordinate ⟨z,hz⟩ : Plane).im = (localCoordinate ⟨v,hv⟩ : Plane).im ∧
    ((localCoordinate ⟨z,hz⟩ : Plane).im = 1/128 ∨
      (localCoordinate ⟨z,hz⟩ : Plane).im = -1/128) ∧
    (((localCoordinate ⟨z,hz⟩ : Plane).re = 1 ∧
        (localCoordinate ⟨v,hv⟩ : Plane).re = -1) ∨
      ((localCoordinate ⟨z,hz⟩ : Plane).re = -1 ∧
        (localCoordinate ⟨v,hv⟩ : Plane).re = 1))

/-- Complete whole-source fibers: the old prescribed double pairs persist,
exactly two new pairs occur, and there are no other collisions. -/
theorem final_fibers (sign : Fin n → Bool) (z v : OldDisk n) :
    family sign (ActualConnectedFinger.finalTime,z) =
      family sign (ActualConnectedFinger.finalTime,v) ↔
    z = v ∨ (∃ k b, z = FiniteKinkCore.sourceCenter (k,b) ∧
      v = FiniteKinkCore.sourceCenter (k,!b)) ∨ newPair z v := by
  have hmain : family sign (ActualConnectedFinger.finalTime,z) =
      family sign (ActualConnectedFinger.finalTime,v) ↔
      FiniteKinkCore.coreDisk sign z = FiniteKinkCore.coreDisk sign v ∨ newPair z v := by
    constructor
    · intro h
      by_cases hz : z ∈ inner n <;> by_cases hv : v ∈ inner n
      · rw [family_inner sign _ z hz, family_inner sign _ v hv] at h
        rcases (ActualConnectedFinger.final_fibers sign _ _).mp h with he | he
        · exact Or.inl (congrArg (FiniteKinkCore.coreDisk sign)
            ((embedSource_localCoordinate ⟨z,hz⟩).symm.trans
              ((congrArg embedSource he).trans (embedSource_localCoordinate ⟨v,hv⟩))))
        · exact Or.inr ⟨hz,hv,he⟩
      · have hvo : v ∈ outer n := outer_of_not_inner hv
        rw [family_inner sign _ z hz, family_outer sign _ v hvo] at h
        exact Or.inl (congrArg (FiniteKinkCore.coreDisk sign)
          ((local_eq_outer_iff sign _ ⟨z,hz⟩ ⟨v,hvo⟩).mp h))
      · have hzo : z ∈ outer n := outer_of_not_inner hz
        rw [family_outer sign _ z hzo, family_inner sign _ v hv] at h
        exact Or.inl (congrArg (FiniteKinkCore.coreDisk sign)
          ((local_eq_outer_iff sign _ ⟨v,hv⟩ ⟨z,hzo⟩).mp h.symm).symm)
      · rw [family_outer sign _ z (outer_of_not_inner hz), family_outer sign _ v (outer_of_not_inner hv)] at h
        exact Or.inl h
    · rintro (h | ⟨hz,hv,he⟩)
      · by_cases hz : z ∈ inner n
        · exact congrArg (fun x => family sign (ActualConnectedFinger.finalTime,x))
            (old_core_injective_at_inner sign ⟨z,hz⟩ v h)
        · by_cases hv : v ∈ inner n
          · exact congrArg (fun x => family sign (ActualConnectedFinger.finalTime,x))
              (old_core_injective_at_inner sign ⟨v,hv⟩ z h.symm).symm
          · rw [family_outer sign _ z (outer_of_not_inner hz), family_outer sign _ v (outer_of_not_inner hv)]
            exact h
      · rw [family_inner sign _ z hz, family_inner sign _ v hv]
        exact (ActualConnectedFinger.final_fibers sign _ _).mpr (Or.inr he)
  rw [hmain, FiniteKinkCore.core_eq_iff]
  exact or_assoc

end Poincare4D.CoreReembedding.WholeCoreFingerMove
