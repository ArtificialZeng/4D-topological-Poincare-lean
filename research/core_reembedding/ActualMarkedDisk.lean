import ActualMarkedFinger
import MarkedDiskBounds
import MarkedDiskIntersection

/-! The complete marked auxiliary disk and connected-source move in the
actual finite-kink plumbing. Whole-source collision exclusion includes the
old core outside the tiny replacement disk. All marked boundary parameters
are preserved, and the final whole intersection is exactly the fixed arc. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ActualMarkedDisk
open Set Metric Topology KinkyPlumbing
open ActualConnectedFinger (scale scale_pos scale_lt)
open MarkedFinger (Time)
open MarkedAuxiliaryDisk (Disk b lowerPoint)
open WholeCoreFingerMove (OldDisk inner outer localCoordinate embedSource)
variable {n : ℕ}

def coordinates (p : Disk) : FiniteNormalGerms.outsideSource n :=
  ⟨scale • MarkedDiskBounds.normalized p,by
    have hb : ‖scale • MarkedDiskBounds.normalized p‖ < 1/16 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale_pos]
      have h := mul_lt_mul_of_pos_left (MarkedDiskBounds.whole_norm p) scale_pos
      nlinarith [scale_lt]
    exact ⟨ActualFingerPair.small_mem_freeBase
      ⟨_,mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt hb)⟩,
      (norm_snd_le _).trans_lt (hb.trans (by norm_num [GlobalSelfPlumbing.normalRadius]))⟩⟩

def disk (sign : Fin n → Bool) : C(Disk,FiniteKinkPlumbing.Space sign) where
  toFun p := FiniteNormalGerms.outsideChart sign (coordinates p)
  continuous_toFun := (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).continuous.comp (by
    apply Continuous.subtype_mk
    exact (continuous_const : Continuous (fun _ : Disk => scale)).smul
      ((ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.continuous.comp
        MarkedAuxiliaryDisk.diskMap.continuous))

theorem isClosedEmbedding_disk (sign : Fin n → Bool) : IsClosedEmbedding (disk sign) := by
  apply (disk sign).continuous.isClosedEmbedding
  intro p v h
  have he := congrArg Subtype.val ((FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective h)
  have hn : MarkedDiskBounds.normalized p = MarkedDiskBounds.normalized v :=
    (Homeomorph.smulOfNeZero scale (ne_of_gt scale_pos)).injective he
  exact MarkedAuxiliaryDisk.injective_diskMap
    ((ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.injective hn)

theorem old_outer_disjoint (sign : Fin n → Bool) (z : outer n) (p : Disk) :
    FiniteKinkCore.coreDisk sign z.1 ≠ disk sign p := by
  intro h
  have he := (ActualCoreFreeChart.outsideChart_eq_core_iff sign (coordinates p) z.1).mp h.symm
  have hb := congrArg Prod.fst he
  have hn : ‖(coordinates (n := n) p).val.1‖ < (7/4)*scale := by
    change ‖scale • (MarkedDiskBounds.normalized p).1‖ < _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale_pos]
    nlinarith [MarkedDiskBounds.base_norm p,scale_pos]
  rw [hb] at hn
  have hz := z.2
  change 2*scale ≤ ‖(z.1 : Plane)‖ at hz
  nlinarith [scale_pos]

theorem local_intersection_iff (sign : Fin n → Bool) (c : Time)
    (z : ActualConnectedFinger.Disk) (p : Disk) :
    ActualMarkedFinger.map sign c z = disk sign p ↔ MarkedFinger.map c z = MarkedAuxiliaryDisk.diskMap p := by
  change FiniteNormalGerms.outsideChart sign (ActualMarkedFinger.coordinates c z) =
    FiniteNormalGerms.outsideChart sign (coordinates p) ↔ _
  rw [(FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective.eq_iff,Subtype.ext_iff]
  exact ((Homeomorph.smulOfNeZero scale (ne_of_gt scale_pos)).injective.eq_iff).trans
    (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.injective.eq_iff

/-- The two whole source arcs, with literal source parameters. -/
def sourceParameter (positive : Bool) (u : Icc (-b/16) (b/16)) : ActualConnectedFinger.Disk :=
  ⟨if positive then ConnectedFinger.positiveSource (b+u) else ConnectedFinger.negativeSource (b+u),
    mem_closedBall_zero_iff.mpr (by
      have hh := MarkedAuxiliaryDisk.height_in_plateau u
      cases positive
      · have h := Complex.norm_le_abs_re_add_abs_im (ConnectedFinger.negativeSource (b+u))
        simp only [ConnectedFinger.negativeSource_re,ConnectedFinger.negativeSource_im,abs_neg,abs_one] at h
        exact h.trans (by linarith)
      · have h := Complex.norm_le_abs_re_add_abs_im (ConnectedFinger.positiveSource (b+u))
        simp only [ConnectedFinger.positiveSource_re,ConnectedFinger.positiveSource_im,abs_one] at h
        exact h.trans (by linarith))⟩

theorem sourceParameter_mem_inner (positive : Bool) (u : Icc (-b/16) (b/16)) :
    embedSource (n := n) (sourceParameter positive u) ∈ inner n := by
  change ‖scale • (sourceParameter positive u : Plane)‖ ≤ 2*scale
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale_pos]
  nlinarith [mem_closedBall_zero_iff.mp (sourceParameter positive u).2,scale_pos]

theorem localCoordinate_sourceParameter (positive : Bool) (u : Icc (-b/16) (b/16)) :
    localCoordinate ⟨embedSource (n := n) (sourceParameter positive u),sourceParameter_mem_inner positive u⟩ =
      sourceParameter positive u := by
  apply Subtype.ext
  change scale⁻¹ • (scale • (sourceParameter positive u : Plane)) = _
  rw [smul_smul,inv_mul_cancel₀ (ne_of_gt scale_pos),one_smul]

/-- Exact all-time intersection with the ENTIRE old core source. -/
theorem whole_intersection_iff (sign : Fin n → Bool) (c : Time) (z : OldDisk n) (p : Disk) :
    ActualMarkedFinger.family sign (c,z) = disk sign p ↔
      (z=embedSource (sourceParameter false p.1) ∧ (p.2 : ℝ)=0) ∨
      (z=embedSource (sourceParameter true p.1) ∧ (p.1 : ℝ)*(p.2 : ℝ)=0 ∧
        (p.2 : ℝ)=2*((b+(p.1 : ℝ))^2+RelativeConnectedFinger.a)-c.val) := by
  constructor
  · intro h
    by_cases hz : z ∈ inner n
    · rw [ActualMarkedFinger.family_inner sign c z hz,local_intersection_iff,
        MarkedDiskIntersection.whole_intersection_iff] at h
      rcases h with ⟨he,hp⟩|⟨he,hp,hq⟩
      · left
        have he' : localCoordinate ⟨z,hz⟩ = sourceParameter false p.1 := Subtype.ext he
        exact ⟨(WholeCoreFingerMove.embedSource_localCoordinate ⟨z,hz⟩).symm.trans
          (congrArg embedSource he'),hp⟩
      · right
        have he' : localCoordinate ⟨z,hz⟩ = sourceParameter true p.1 := Subtype.ext he
        exact ⟨(WholeCoreFingerMove.embedSource_localCoordinate ⟨z,hz⟩).symm.trans
          (congrArg embedSource he'),hp,hq⟩
    · have ho := WholeCoreFingerMove.outer_of_not_inner hz
      rw [ActualMarkedFinger.family_outer sign c z ho] at h
      exact (old_outer_disjoint sign ⟨z,ho⟩ p h).elim
  · rintro (⟨rfl,hp⟩|⟨rfl,hp,hq⟩)
    all_goals
      rw [ActualMarkedFinger.family_inner sign c _ (sourceParameter_mem_inner _ _),
        localCoordinate_sourceParameter,local_intersection_iff,MarkedDiskIntersection.whole_intersection_iff]
    · exact Or.inl ⟨rfl,hp⟩
    · exact Or.inr ⟨rfl,hp,hq⟩

/-- Every point of the prescribed auxiliary boundary arc is stationary. -/
theorem marked_boundary_fixed (sign : Fin n → Bool) (c : Time) (u : Icc (-b/16) (b/16)) :
    ActualMarkedFinger.family sign (c,embedSource (sourceParameter false u)) = disk sign (lowerPoint u) := by
  exact (whole_intersection_iff sign c _ _).mpr (Or.inl ⟨rfl,rfl⟩)

/-- The final whole intersection is exactly the marked edge. No incidental
boundary contact or extra source preimage remains. -/
theorem final_whole_intersection_iff (sign : Fin n → Bool) (z : OldDisk n) (p : Disk) :
    ActualMarkedFinger.family sign (MarkedFinger.finalTime,z) = disk sign p ↔
      z=embedSource (sourceParameter false p.1) ∧ (p.2 : ℝ)=0 := by
  constructor
  · intro h
    by_cases hz : z ∈ inner n
    · rw [ActualMarkedFinger.family_inner sign _ z hz,local_intersection_iff] at h
      have he := (MarkedDiskIntersection.final_whole_intersection_iff _ p).mp h
      have he' : localCoordinate ⟨z,hz⟩ = sourceParameter false p.1 := Subtype.ext he.1
      exact ⟨(WholeCoreFingerMove.embedSource_localCoordinate ⟨z,hz⟩).symm.trans
        (congrArg embedSource he'),he.2⟩
    · have ho := WholeCoreFingerMove.outer_of_not_inner hz
      rw [ActualMarkedFinger.family_outer sign _ z ho] at h
      exact (old_outer_disjoint sign ⟨z,ho⟩ p h).elim
  · rintro ⟨rfl,hp⟩
    exact (whole_intersection_iff sign _ _ _).mpr (Or.inl ⟨rfl,hp⟩)

theorem final_interior_disjoint (sign : Fin n → Bool) (z : OldDisk n) (p : Disk) (hp : 0<(p.2 : ℝ)) :
    ActualMarkedFinger.family sign (MarkedFinger.finalTime,z) ≠ disk sign p := by
  intro h
  exact hp.ne' ((final_whole_intersection_iff sign z p).mp h).2


def centerU : Icc (-b/16) (b/16) := ⟨0,by constructor <;> linarith [MarkedAuxiliaryDisk.b_pos]⟩
def exitTime (u : unitInterval) : Time :=
  ⟨u.val*(5*RelativeConnectedFinger.a/2),by
    constructor
    · exact mul_nonneg u.2.1 (by linarith [RelativeConnectedFinger.a_pos])
    · have hu := u.2.2
      dsimp [MarkedFinger.maximum]
      nlinarith [RelativeConnectedFinger.a_pos]⟩

/-- The actual interior intersection reaches the actual prescribed marked
boundary arc at the exact exit time, with every source parameter retained. -/
theorem intersection_tracks_exitArc (sign : Fin n → Bool) (u : unitInterval) :
    ActualMarkedFinger.family sign (exitTime u,embedSource (sourceParameter true centerU)) =
      disk sign (MarkedAuxiliaryDisk.exitArc u) := by
  rw [ActualMarkedFinger.family_inner sign _ _ (sourceParameter_mem_inner _ _),
    localCoordinate_sourceParameter,local_intersection_iff]
  simpa [exitTime,sourceParameter,centerU] using MarkedDiskIntersection.intersection_tracks_exitArc u

end Poincare4D.CoreReembedding.ActualMarkedDisk
