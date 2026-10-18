import AuxiliaryDiskFingerMove

/-! The auxiliary disk is placed in the SAME actual free chart and uses
exactly the scale of WholeCoreFingerMove. Its whole-disk image is bounded
explicitly, and the entire old core, including all local plumbing patches,
is included in the intersection classification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.CoreReembedding.ActualAuxiliaryDiskMove
open Set Metric Topology KinkyPlumbing
open RelativeConnectedFinger (a a_pos)
open ActualConnectedFinger (scale scale_pos scale_lt Time Disk)
open AuxiliaryDiskFingerMove (AuxDisk b vertical diskPoint)
variable {n : ℕ}

def xCoordinate (w : Plane) : ℝ := 1+8192*w.im

def normalized (w : Plane) : Ambient :=
  (ConnectedFingerStart.neighborhood a_pos).symm (diskPoint w)

theorem normalized_formula (w : Plane) : normalized w =
    ((⟨xCoordinate w,b⟩ : Plane),
      (⟨1-(xCoordinate w)^2,w.re-xCoordinate w*((xCoordinate w)^2-1)⟩ : Plane)) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [normalized,ConnectedFingerStart.neighborhood,ConnectedFingerStart.backward,
      diskPoint,vertical,xCoordinate,b,a] <;> ring

theorem xCoordinate_bounds (w : AuxDisk) : 3/4 ≤ xCoordinate w ∧ xCoordinate w ≤ 5/4 := by
  have hb := (Complex.abs_im_le_norm (w : Plane)).trans (mem_closedBall_zero_iff.mp w.2)
  have hh := abs_le.mp hb
  dsimp [xCoordinate]
  norm_num [a] at hh
  constructor <;> linarith

theorem base_bound (w : AuxDisk) : ‖(normalized w).1‖ < 2 := by
  rw [normalized_formula]
  have h := Complex.norm_le_abs_re_add_abs_im (⟨xCoordinate w,b⟩ : Plane)
  change ‖(⟨xCoordinate w,b⟩ : Plane)‖ ≤ |xCoordinate w|+|b| at h
  rw [abs_of_nonneg (by linarith [(xCoordinate_bounds w).1]),abs_of_pos (by norm_num [b])] at h
  have hx := (xCoordinate_bounds w).2
  change ‖(⟨xCoordinate w,b⟩ : Plane)‖ < 2
  exact h.trans_lt (by dsimp [b]; linarith)

theorem normal_bound (w : AuxDisk) : ‖(normalized w).2‖ < 8 := by
  rw [normalized_formula]
  have hx := xCoordinate_bounds w
  have hsq : |(xCoordinate w)^2-1| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hw := (Complex.abs_re_le_norm (w : Plane)).trans (mem_closedBall_zero_iff.mp w.2)
  have hmul : |xCoordinate w*((xCoordinate w)^2-1)| ≤ 5/4 := by
    rw [abs_mul,abs_of_nonneg (by linarith [hx.1])]
    nlinarith [abs_nonneg ((xCoordinate w)^2-1)]
  have hs : |w.val.re-xCoordinate w*((xCoordinate w)^2-1)| ≤ a/2+5/4 :=
    (abs_sub _ _).trans (add_le_add hw hmul)
  have h := Complex.norm_le_abs_re_add_abs_im
    (⟨1-(xCoordinate w)^2,w.val.re-xCoordinate w*((xCoordinate w)^2-1)⟩ : Plane)
  change ‖(⟨1-(xCoordinate w)^2,w.val.re-xCoordinate w*((xCoordinate w)^2-1)⟩ : Plane)‖ ≤
    |1-(xCoordinate w)^2|+|w.val.re-xCoordinate w*((xCoordinate w)^2-1)| at h
  rw [abs_sub_comm] at h
  norm_num [a] at hs
  linarith

theorem normalized_bound (w : AuxDisk) : ‖normalized w‖ < 8 := by
  rw [Prod.norm_def]
  exact max_lt (lt_trans (base_bound w) (by norm_num)) (normal_bound w)

def coordinate (w : AuxDisk) : FiniteNormalGerms.outsideSource n :=
  ⟨scale • normalized w,by
    have hb : ‖scale • normalized w‖ < 1/16 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale_pos]
      have h := mul_lt_mul_of_pos_left (normalized_bound w) scale_pos
      nlinarith [scale_lt]
    exact ⟨ActualFingerPair.small_mem_freeBase
      ⟨_,mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt hb)⟩,
      (norm_snd_le _).trans_lt (hb.trans (by norm_num [GlobalSelfPlumbing.normalRadius]))⟩⟩

def disk (sign : Fin n → Bool) : C(AuxDisk,FiniteKinkPlumbing.Space sign) where
  toFun w := FiniteNormalGerms.outsideChart sign (coordinate w)
  continuous_toFun := (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).continuous.comp (by
    apply Continuous.subtype_mk
    exact (continuous_const : Continuous (fun _ : AuxDisk => scale)).smul ((ConnectedFingerStart.neighborhood a_pos).symm.continuous.comp
      AuxiliaryDiskFingerMove.disk.continuous))

theorem isClosedEmbedding_disk (sign : Fin n → Bool) : IsClosedEmbedding (disk sign) := by
  apply (disk sign).continuous.isClosedEmbedding
  intro w v h
  have he := congrArg Subtype.val ((FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective h)
  have hn : normalized (w : Plane) = normalized (v : Plane) :=
    (Homeomorph.smulOfNeZero scale (ne_of_gt scale_pos)).injective he
  exact AuxiliaryDiskFingerMove.isClosedEmbedding_disk.injective
    ((ConnectedFingerStart.neighborhood a_pos).symm.injective hn)

theorem disk_base_bound (w : AuxDisk) : ‖(coordinate (n := n) w).val.1‖ < 2*scale := by
  change ‖scale • (normalized w).1‖ < _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale_pos]
  nlinarith [base_bound w,scale_pos]

/-- No intersection with any unchanged exterior point of the entire old core. -/
theorem old_outer_disjoint (sign : Fin n → Bool) (z : WholeCoreFingerMove.outer n) (w : AuxDisk) :
    FiniteKinkCore.coreDisk sign z.1 ≠ disk sign w := by
  intro h
  have he := (ActualCoreFreeChart.outsideChart_eq_core_iff sign (coordinate w) z.1).mp h.symm
  have hb := congrArg Prod.fst he
  have hn := disk_base_bound (n := n) w
  rw [hb] at hn
  exact (not_lt_of_ge z.2) hn

theorem local_intersection_iff (sign : Fin n → Bool) (t : Time) (z : Disk) (w : AuxDisk) :
    ActualConnectedFinger.map sign t z = disk sign w ↔
      (z : Plane) = ConnectedFinger.positiveSource b ∧
        (w : Plane) = vertical (-(t.val+a)) := by
  have h : ActualConnectedFinger.map sign t z = disk sign w ↔
      RelativeConnectedFinger.map t z = diskPoint w := by
    change FiniteNormalGerms.outsideChart sign (ActualConnectedFinger.coordinates t z) =
      FiniteNormalGerms.outsideChart sign (coordinate w) ↔ _
    rw [(FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective.eq_iff,Subtype.ext_iff]
    exact ((Homeomorph.smulOfNeZero scale (ne_of_gt scale_pos)).injective.eq_iff).trans
      (ConnectedFingerStart.neighborhood a_pos).symm.injective.eq_iff
  rw [h]
  exact AuxiliaryDiskFingerMove.map_eq_disk_iff t z w

def centerSource : Disk := ⟨ConnectedFinger.positiveSource b,mem_closedBall_zero_iff.mpr (by
  have h := Complex.norm_le_abs_re_add_abs_im (ConnectedFinger.positiveSource b)
  change ‖ConnectedFinger.positiveSource b‖ ≤ 2
  exact h.trans (by norm_num [b]))⟩

/-- ENTIRE original core source, not just the finger patch. -/
theorem whole_intersection_iff (sign : Fin n → Bool) (t : Time)
    (z : WholeCoreFingerMove.OldDisk n) (w : AuxDisk) :
    WholeCoreFingerMove.family sign (t,z) = disk sign w ↔
      z = WholeCoreFingerMove.embedSource centerSource ∧
        (w : Plane) = vertical (-(t.val+a)) := by
  constructor
  · intro h
    by_cases hz : z ∈ WholeCoreFingerMove.inner n
    · rw [WholeCoreFingerMove.family_inner sign t z hz] at h
      have he := (local_intersection_iff sign t _ w).mp h
      have he' : WholeCoreFingerMove.localCoordinate ⟨z,hz⟩ = centerSource := Subtype.ext he.1
      exact ⟨(WholeCoreFingerMove.embedSource_localCoordinate ⟨z,hz⟩).symm.trans
        (congrArg WholeCoreFingerMove.embedSource he'),he.2⟩
    · have ho := WholeCoreFingerMove.outer_of_not_inner hz
      rw [WholeCoreFingerMove.family_outer sign t z ho] at h
      exact (old_outer_disjoint sign ⟨z,ho⟩ w h).elim
  · rintro ⟨rfl,hw⟩
    have hz : WholeCoreFingerMove.embedSource (n := n) centerSource ∈ WholeCoreFingerMove.inner n := by
      change ‖scale • (centerSource : Plane)‖ ≤ 2*scale
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale_pos]
      nlinarith [mem_closedBall_zero_iff.mp centerSource.2,scale_pos]
    rw [WholeCoreFingerMove.family_inner sign t _ hz]
    apply (local_intersection_iff sign t _ w).mpr
    refine ⟨?_,hw⟩
    change scale⁻¹ • (scale • (centerSource : Plane)) = ConnectedFinger.positiveSource b
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt scale_pos),one_smul]
    rfl

theorem initial_intersection_iff (sign : Fin n → Bool)
    (z : WholeCoreFingerMove.OldDisk n) (w : AuxDisk) :
    WholeCoreFingerMove.family sign (ActualConnectedFinger.initialTime,z) = disk sign w ↔
      z = WholeCoreFingerMove.embedSource centerSource ∧ (w : Plane) = 0 := by
  simpa [ActualConnectedFinger.initialTime] using whole_intersection_iff sign ActualConnectedFinger.initialTime z w

theorem final_disjoint (sign : Fin n → Bool) (z : WholeCoreFingerMove.OldDisk n) (w : AuxDisk) :
    WholeCoreFingerMove.family sign (ActualConnectedFinger.finalTime,z) ≠ disk sign w := by
  intro h
  have he := (whole_intersection_iff sign ActualConnectedFinger.finalTime z w).mp h
  have hn := (Complex.abs_im_le_norm (w : Plane)).trans (mem_closedBall_zero_iff.mp w.2)
  rw [he.2] at hn
  change |-(a+a)| ≤ a/2 at hn
  have hp : 0 < a := a_pos
  rw [abs_of_nonpos (by linarith : -(a+a) ≤ 0)] at hn
  linarith

/-- The actual intersection follows the same complete marked exit arc. -/
theorem follows_exitArc (sign : Fin n → Bool) (u : unitInterval) :
    WholeCoreFingerMove.family sign (AuxiliaryDiskFingerMove.exitTime u,
      WholeCoreFingerMove.embedSource centerSource) = disk sign (AuxiliaryDiskFingerMove.exitArc u) := by
  apply (whole_intersection_iff sign _ _ _).mpr
  refine ⟨rfl,?_⟩
  change vertical (-(u.val*(a/2))) = vertical (-((-a+u.val*(a/2))+a))
  congr 1
  ring

end Poincare4D.CoreReembedding.ActualAuxiliaryDiskMove
