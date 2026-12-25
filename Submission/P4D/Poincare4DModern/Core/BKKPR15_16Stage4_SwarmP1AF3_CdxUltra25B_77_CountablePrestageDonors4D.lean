import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_76_UniformPrestageDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_02A_Prop162ParallelCopiesAndTagging4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Closed angular reserve without a universal positive offset floor.
The angular clearance of the puncture is independent of the offset.
Thus each receiver can choose its countably many donor copies below
its own transverse-hit stability bound, before the demand is known.
The shell is a closed obstacle, not a locally finite family of
infinitely many donors at one point. Only a finite subset per label
will be assigned to actual hits. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter SwarmV5
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private childALead_uPunc childALead_puncDiffeoMargin childALead_puncDiffeoMargin_spec
  childALead_pinch_near_uPunc_eq_self childALead_puncShiftMargin_le from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_02A_Prop162ParallelCopiesAndTagging4D
open private cdxUltra25B_donor_hits_avoid_maxExcision_before_stage1 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_76_UniformPrestageDonors4D

-- Angular part of the reserve proof in ChildALead_02A, generalized to
-- arbitrary positive offsets. No fixed numeric lower bound is necessary.
def cdxUltra25B_angularReserveShell : Set Euc4 :=
  {w ∈ sub24ModelNarrowClosedShell |
    (childALead_puncShiftMargin ≤ ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w - torusBaseE0‖ ∨
     childALead_puncShiftMargin ≤ ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w - torusBaseE0‖)}

lemma cdxUltra25B_angularReserveShell_sub_narrow :
    cdxUltra25B_angularReserveShell ⊆ sub24ModelNarrowClosedShell :=
  fun _ hz => hz.1

lemma isCompact_cdxUltra25B_angularReserveShell :
    IsCompact cdxUltra25B_angularReserveShell := by
  have hnf_pos : ∀ w ∈ sub24ModelNarrowClosedShell, ‖euc4FstCLM w‖ ≠ 0 := fun w hw => by
    have h63 := hw.1.2.2
    linarith
  have hns_pos : ∀ w ∈ sub24ModelNarrowClosedShell, ‖euc4SndCLM w‖ ≠ 0 := fun w hw => by
    have h63 := s24cModelParTorusShell_snd_gt_63_128 hw.1
    linarith
  have hU_open : IsOpen {w : Euc4 | ‖euc4FstCLM w‖ ≠ 0 ∧ ‖euc4SndCLM w‖ ≠ 0} :=
    (isOpen_ne.preimage euc4FstCLM.continuous.norm).inter
      (isOpen_ne.preimage euc4SndCLM.continuous.norm)
  have hf_cont : ContinuousOn (fun w : Euc4 => ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w - torusBaseE0‖)
      sub24ModelNarrowClosedShell :=
    (((euc4FstCLM.continuous.norm.continuousOn.inv₀ hnf_pos).smul
      euc4FstCLM.continuous.continuousOn).sub continuousOn_const).norm
  have hs_cont : ContinuousOn (fun w : Euc4 => ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w - torusBaseE0‖)
      sub24ModelNarrowClosedShell :=
    (((euc4SndCLM.continuous.norm.continuousOn.inv₀ hns_pos).smul
      euc4SndCLM.continuous.continuousOn).sub continuousOn_const).norm
  have hcl_sub : IsClosed {w : sub24ModelNarrowClosedShell |
      (childALead_puncShiftMargin ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖ ∨
       childALead_puncShiftMargin ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖)} := by
    have h2 : IsClosed {w : sub24ModelNarrowClosedShell |
        childALead_puncShiftMargin ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖} :=
      isClosed_le continuous_const (hf_cont.comp_continuous continuous_subtype_val fun w => w.2)
    have h3 : IsClosed {w : sub24ModelNarrowClosedShell |
        childALead_puncShiftMargin ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖} :=
      isClosed_le continuous_const (hs_cont.comp_continuous continuous_subtype_val fun w => w.2)
    exact h2.union h3
  have : CompactSpace sub24ModelNarrowClosedShell :=
    isCompact_iff_compactSpace.mp isCompact_sub24ModelNarrowClosedShell
  have hEq : cdxUltra25B_angularReserveShell = Subtype.val '' {w : sub24ModelNarrowClosedShell |
      (childALead_puncShiftMargin ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖ ∨
       childALead_puncShiftMargin ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖)} := by
    ext w; constructor
    · intro hw; exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩
    · rintro ⟨⟨w, hw1⟩, hw2, rfl⟩; exact ⟨hw1, hw2⟩
  rw [hEq]
  exact hcl_sub.isCompact.image continuous_subtype_val

/-- Every point of `cdxUltra25B_angularReserveShell` lies off `DiffTop.ModelWhitneyQuarter`. -/
lemma cdxUltra25B_angularReserveShell_disj_whitneyQuarter :
    Disjoint cdxUltra25B_angularReserveShell DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  intro w hw hW
  have hnf_pos : 0 < ‖euc4FstCLM w‖ := by linarith [hw.1.1.2.2]
  have hns_pos : 0 < ‖euc4SndCLM w‖ := by linarith [s24cModelParTorusShell_snd_gt_63_128 hw.1.1]
  have hunit_eq : ∀ u : Euc 2, 0 < ‖u‖ → 0 ≤ u 0 → u 1 = 0 → ‖u‖⁻¹ • u = torusBaseE0 := by
    intro u hu h0 h1
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two, h1] at hsq
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hsq
    have hu0 : u 0 = ‖u‖ := by nlinarith
    ext i; fin_cases i <;> simp [torusBaseE0, hu0, h1, inv_mul_cancel₀ hu.ne']
  have hf_e0 : ‖euc4FstCLM w‖⁻¹ • euc4FstCLM w = torusBaseE0 :=
    hunit_eq (euc4FstCLM w) hnf_pos hW.1 hW.2.1
  have hs_e0 : ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w = torusBaseE0 :=
    hunit_eq (euc4SndCLM w) hns_pos hW.2.2.1 hW.2.2.2
  rcases hw.2 with h1 | h2
  · rw [hf_e0, sub_self, norm_zero] at h1; linarith [childALead_puncShiftMargin_pos]
  · rw [hs_e0, sub_self, norm_zero] at h2; linarith [childALead_puncShiftMargin_pos]

/-- Every punctured parallel torus copy with positive offset in the allowed band
lies inside `cdxUltra25B_angularReserveShell`. -/
lemma cdxUltra25B_parTorus_punctured_sub_angularReserveShell (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα_hi : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D ⊆ cdxUltra25B_angularReserveShell := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  rintro _ ⟨z, hz, rfl⟩
  have hz_full := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
  refine ⟨sub24_parTorus_subset_narrowClosedShell sgn hα0 hα_hi hρ0 hρ ⟨z, hz_full, rfl⟩, ?_⟩
  · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    set vf := swarmParFlipV1 sgn v.1
    set vn := normalStripMap α ρ vf
    have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα16 hρ0 hρ32 (by rw [norm_swarmParFlipV1]; exact hv)
    have hvn0 : |vn 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn
    have hvn1 : |vn 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn
    have hp1 : 0 < 1 + (vn 0 + vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).1]
    have hp2 : 0 < 1 + (vn 0 - vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).2]
    set θ' := swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ.1)
    set φ' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ.1)
    have hθ' : ‖θ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
    have hφ' : ‖φ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
    have hval : swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1) =
        euc2ProdToEuc4
          ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
           (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ')) := by
      unfold swarmParTorusMap
      rw [swarmParStrip4D_on_thick sgn α ρ hθ hφ hv,
        a4CliffordTwist_torusThickMap hθ' hφ' (by linarith) (by linarith)]
      unfold swarmPsiShift
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [swarmAngleShift2D_smul_pos hp1, swarmAngleShift2D_smul_pos hp2]
    have hfst_unit :
        ‖euc4FstCLM (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1))‖⁻¹ •
          euc4FstCLM (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1)) =
          swarmAngleShift2D (-θ') := by
      rw [hval]
      have h1 : euc4FstCLM (euc2ProdToEuc4
          ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
           (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ'))) =
          (1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ') := by
        simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, norm_smul, Real.norm_of_nonneg hp1.le, norm_swarmAngleShift2D, norm_neg, hθ',
        mul_one, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
    have hsnd_unit :
        ‖euc4SndCLM (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1))‖⁻¹ •
          euc4SndCLM (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1)) =
          swarmAngleShift2D (-φ') := by
      rw [hval]
      have h2 : euc4SndCLM (euc2ProdToEuc4
          ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
           (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ'))) =
          (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ') := by
        simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h2, norm_smul, Real.norm_of_nonneg hp2.le, norm_swarmAngleShift2D, norm_neg, hφ',
        mul_one, smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
    have hlamθ := thetaPinchScale_bounds hρ0 (by linarith : ρ ≤ 1) vf
    have hlamφ := phiPinchScale_bounds hρ0 (by linarith : ρ ≤ 1) vf
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 at hq
    have hcases : (1 / 32 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 ∨
        (1 / 32 : ℝ) ≤ ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := by
      by_contra hnot; push Not at hnot; linarith
    rcases hcases with hθ_ge | hφ_ge
    · left
      rw [hfst_unit]
      apply childALead_puncShiftMargin_le hθ'
      by_contra hlt; push Not at hlt
      have hnear : ‖θ' - childALead_uPunc‖ < 1 / 100 :=
        hlt.trans_le childALead_puncDiffeoMargin_spec.2.1
      have hfix := childALead_pinch_near_uPunc_eq_self (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2
        (by rw [norm_swarmPuncDiskDiffeo2D, hθ]) hnear
      have hge := childALead_puncDiffeoMargin_spec.2.2 θ.1 hθ hθ_ge
      rw [hfix] at hge; linarith
    · right
      rw [hsnd_unit]
      apply childALead_puncShiftMargin_le hφ'
      by_contra hlt; push Not at hlt
      have hnear : ‖φ' - childALead_uPunc‖ < 1 / 100 :=
        hlt.trans_le childALead_puncDiffeoMargin_spec.2.1
      have hfix := childALead_pinch_near_uPunc_eq_self (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2
        (by rw [norm_swarmPuncDiskDiffeo2D, hφ]) hnear
      have hge := childALead_puncDiffeoMargin_spec.2.2 φ.1 hφ hφ_ge
      rw [hfix] at hge; linarith


section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

def cdxUltra25B_angularReserveUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell

lemma cdxUltra25B_angularReserveUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall) :
    IsClosed (cdxUltra25B_angularReserveUnion Qv) := by
  have hball (m : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ cdxUltra25B_angularReserveShell) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1.1))
  refine (hCorner_lf.subset fun m => ?_).isClosed_iUnion fun m => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, hball m hz, rfl⟩
  · exact (isCompact_cdxUltra25B_angularReserveShell.image_of_continuousOn
      ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le
        |>.mono fun _ hz => hball m hz)).isClosed

/-- **Admissibility for Stage-1 Pre-Reservation**: `cdxUltra25B_angularReserveUnion Qv` is
disjoint from EVERY Whitney core `Set.range (Qv.Q.S.whitney k).core` and EVERY outer collar
`Set.range (Qv.Q.S.outerCollar k).collarMap`, so it can be added directly into `Z_extra` for
`V0Sub1_Stage1NeckHandoffV3`! -/
theorem cdxUltra25B_angularReserveUnion_admissible
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    IsClosed (cdxUltra25B_angularReserveUnion Qv) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core)
      (cdxUltra25B_angularReserveUnion Qv)) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (cdxUltra25B_angularReserveUnion Qv)) := by
  refine ⟨cdxUltra25B_angularReserveUnion_isClosed Qv hFull.cornerChart_lf, ?_, ?_⟩
  · intro k
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hlk : l = k
    · subst hlk
      rw [Set.disjoint_left]
      rintro y hyW ⟨z, hz, rfl⟩
      have hyBP : (Qv.Q.cornerChart l).chart.scaledEmbed z ∈
          (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
        s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz.1.1, rfl⟩
      obtain ⟨w, ⟨hwQ, hw4⟩, hEq⟩ := Qv.body_own_whitney_model l ⟨hyW, hyBP⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hz.1.1))
      have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      have hzw : w = z := hInj4 hw4 hz4 hEq
      exact Set.disjoint_left.mp cdxUltra25B_angularReserveShell_disj_whitneyQuarter hz (hzw ▸ hwQ)
    · have hsub : (Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell ⊆
          (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
        (Set.image_mono (by exact fun _ hz => hz.1.1)).trans (s24cParTorusShell_sub_carrier Qv hLift l)
      exact (Disjoint.union_left
        (Qv.body_foreign_whitney_clear l k hlk)
        ((Qv.Q.puncture_avoids_whitney l).mono_right
          (Set.subset_iUnion (fun i => Set.range (Qv.Q.S.whitney i).core) k))).symm.mono_right hsub
  · intro k
    refine disjoint_iUnion_right.mpr fun l => ?_
    have hsub : (Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell ⊆
        (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
      (Set.image_mono (by exact fun _ hz => hz.1.1)).trans (s24cParTorusShell_sub_carrier Qv hLift l)
    exact (Disjoint.union_left
      ((Qv.Q.transverse_full_collar_clear l k).mono_left (subset_union_left.trans subset_union_left))
      (Qv.torusPuncture_collar_clear l k)).symm.mono_right hsub


end Actual

section Joint
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A countable-per-label, pairwise disjoint collection of literal punctured
transverse donors can be reserved in advance at every receiver,
independently of any later finite demand. A uniform (per-label) offset ceiling and the
closed angular reserve containing all donors are valid input to Stage-1 construction.
For ANY closed-local Stage-1 handoff made with those inputs, the entire
reserve clears the actual Stage-1 carriers and the removed poles still
meet the retained receiving base. The same donor maps retain exact
B-dual clearance under every subsequent legal separator. -/
theorem cdxUltra25B_reserve_countable_before_stage1
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZcl : IsClosed Z)
    (hZwhit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZcol : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (α w : Qv.Q.S.κ → ℕ → ℝ)
      (ha : ∀ l i, |α l i| ≤ 1/16) (hw : ∀ l i, 0 < w l i)
      (hw' : ∀ l i, w l i ≤ 1/32)
      (T : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l false (α l i) (w l i)
        (ha l i) (hw l i) (hw' l i))
      (E : SwarmV5.SwarmV4CapLabel Qv → ℝ),
      let F := fun p : Qv.Q.S.κ × ℕ => (T p.1 p.2).torusMap ∘ torusNormalScale (1/2)
      let D := fun p => F p '' modelPuncturedTorus4D
      let R := cdxUltra25B_angularReserveUnion Qv
      (∀ i, 0 < E i ∧ E i ≤ ε i) ∧ IsClosed R ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) R ∧
        Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) R) ∧
      Pairwise (fun p q : Qv.Q.S.κ × ℕ => Disjoint
        ((T p.1 p.2).torusMap '' swarmFullThickTorus4D)
        ((T q.1 q.2).torusMap '' swarmFullThickTorus4D)) ∧
      Pairwise (Disjoint on D) ∧ (∀ p, D p ⊆ R) ∧
      (∀ {J : Type} (lab : J → Qv.Q.S.κ) (slot : J → ℕ),
        (∀ l, {j : J | lab j = l}.Finite) → LocallyFinite (fun j => D (lab j,slot j))) ∧
      (∀ p, Disjoint (D p) (v0AllCapBdy Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D p) ∧
        ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
          ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F p) U ∧
          (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z)) ∧
          InjOn (F p) modelPuncturedTorus4D) ∧
      (∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        V0Stage1ClearV3_ClosedLoc E (Z ∪ R) S1) ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc E (Z ∪ R) S1 →
        (∀ p k, Disjoint (D p) (S1.T k).stage.toThickened.thickening) ∧
        (∀ p : Qv.Q.S.κ × ℕ, ∃ u : ClosedD2, ‖(u : Euc2)‖ < Qv.Q.bandStart p.1 ∧
          (∀ j : Fin (S1.C p.1).g, (S1.δ p.1).1 j < ‖u.1 - (S1.C p.1).u j‖) ∧
          (Qv.Q.S.whitney p.1).core u = (T p.1 p.2).torusMap (torusChordMap 0) ∧
          (Qv.Q.S.whitney p.1).core u ≠ Qv.Q.q p.1 ∧
          (T p.1 p.2).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ p.1 ∧
          IsManifoldTransverseAt 4 (fun q : Euc2 =>
            (T p.1 p.2).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney p.1)) 0 u.1) ∧
        ∀ {η_c η_p η_s : ControlRadius} {oc : Sub24OutwardCapsGen η_c η_p Qv hLift}
          (sep : Extra05Round1SeparatedCapsV2Gen η_c η_p η_s Qv hLift oc S1) p m,
          Disjoint (D p) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  classical
  choose aMax haMax hcut using cdxUltra25B_donor_hits_avoid_maxExcision_before_stage1 (Qv := Qv)
  choose x₀ aTrans zOf haTrans h200 hOrig hLo hBand hUnique hZero hTrans using
    SwarmV5.swarmS1_whitney_hits_parTorus_transverse Qv hLift
  let d (l : Qv.Q.S.κ) := min 1 (min (aMax l) (aTrans l))
  have hd (l) : 0 < d l := lt_min one_pos (lt_min (haMax l) (haTrans l))
  let α (l : Qv.Q.S.κ) (i : ℕ) := d l * childALead_resAlpha i
  let w (l : Qv.Q.S.κ) (i : ℕ) := d l * childALead_resRho i
  have hnum (l i) : 0 < α l i ∧ α l i ≤ min (aMax l) (aTrans l) ∧
      α l i ≤ 1/200 ∧ w l i ≤ α l i / 8 := by
    have hbase := childALead_resAlpha_bounds i
    have hbase0 := childALead_resAlpha_pos i
    have hd1 : d l ≤ 1 := min_le_left _ _
    have hd2 : d l ≤ min (aMax l) (aTrans l) := min_le_right _ _
    refine ⟨mul_pos (hd l) hbase0,
      (mul_le_of_le_one_right (hd l).le (hbase.2.trans (by norm_num))).trans hd2,
      (mul_le_of_le_one_left hbase0.le hd1).trans hbase.2,?_⟩
    dsimp [α,w]
    linarith [mul_le_mul_of_nonneg_left (childALead_resRho_bounds i).2 (hd l).le]
  have ha (l i) : |α l i| ≤ 1/16 := by rw [abs_of_pos (hnum l i).1]; linarith [(hnum l i).2.2.1]
  have hw (l i) : 0 < w l i := mul_pos (hd l) (childALead_resRho_bounds i).1
  have hw' (l i) : w l i ≤ 1/32 := by linarith [(hnum l i).2.2.1,(hnum l i).2.2.2]
  let T (l i) := SwarmV5.swarmLiftParTorus Qv hLift l false (ha l i) (hw l i) (hw' l i)
  have hsep (l : Qv.Q.S.κ) {i j : ℕ} (hij : i < j) :
      α l i + 2*w l i < α l j - 2*w l j := by
    have h := mul_lt_mul_of_pos_left (childALead_resBand_lt_of_lt hij) (hd l)
    dsimp [α,w]; linarith
  have hpw : Pairwise (fun p q : Qv.Q.S.κ × ℕ =>
      Disjoint ((T p.1 p.2).torusMap '' swarmFullThickTorus4D)
        ((T q.1 q.2).torusMap '' swarmFullThickTorus4D)) := by
    rintro ⟨l,i⟩ ⟨m,j⟩ hne
    by_cases hm : l = m
    · subst m
      have hne' : i ≠ j := fun h => hne (congrArg (Prod.mk l) h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift l false false
          (hnum l i).1 (hnum l i).2.2.1 (hw l i) (hnum l i).2.2.2
          (hnum l j).1 (hnum l j).2.2.1 (hw l j) (hnum l j).2.2.2 (hsep l hlt)
      · exact (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift l false false
          (hnum l j).1 (hnum l j).2.2.1 (hw l j) (hnum l j).2.2.2
          (hnum l i).1 (hnum l i).2.2.1 (hw l i) (hnum l i).2.2.2 (hsep l hgt)).symm
    · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift hm false false
        (ha l i) (hw l i) (hw' l i) (ha m j) (hw m j) (hw' m j)
  let b (l : Qv.Q.S.κ) := d l / 300
  have hb (l) : 0 < b l := div_pos (hd l) (by norm_num)
  have hbα (l i) : b l ≤ α l i := by
    dsimp [b,α]
    linarith [mul_le_mul_of_nonneg_left (childALead_resAlpha_bounds i).1 (hd l).le]
  let E (i : SwarmV5.SwarmV4CapLabel Qv) := min (ε i) (2*b i.1)
  let F (p : Qv.Q.S.κ × ℕ) := (T p.1 p.2).torusMap ∘ torusNormalScale (1/2)
  let D (p : Qv.Q.S.κ × ℕ) := F p '' modelPuncturedTorus4D
  let R := cdxUltra25B_angularReserveUnion Qv
  have hE (i) : 0 < E i := lt_min (hε i) (mul_pos (by norm_num) (hb i.1))
  have hDsub (p : Qv.Q.S.κ × ℕ) : D p ⊆ (T p.1 p.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz),rfl⟩
  have hReg (p : Qv.Q.S.κ × ℕ) := cdxUltra25_transfer_thinLiteral_regular_clear hFull
    (hnum p.1 p.2).1 (hnum p.1 p.2).2.2.1 (hnum p.1 p.2).2.2.2 (T p.1 p.2)
    (by norm_num : (0:ℝ) < 1/2) le_rfl
  have hDR (p : Qv.Q.S.κ × ℕ) : D p ⊆ R := by
    rintro _ ⟨z,hz,rfl⟩
    have hzin := torusNormalScale_mem_torus (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz
    have hi := cdxUltra25B_parTorus_punctured_sub_angularReserveShell false
      (hnum p.1 p.2).1 (hnum p.1 p.2).2.2.1 (hw p.1 p.2) (hnum p.1 p.2).2.2.2
      ⟨_,hzin,rfl⟩
    change (T p.1 p.2).torusMap (torusNormalScale (1/2) z) ∈ R
    rw [(T p.1 p.2).torusMap_eq]
    exact mem_iUnion.mpr ⟨p.1,_,hi,rfl⟩
  obtain ⟨hRcl,hWh,hCol⟩ := cdxUltra25B_angularReserveUnion_admissible Qv hLift hFull
  have hlfChosen {J : Type} (lab : J → Qv.Q.S.κ) (slot : J → ℕ)
      (hfinLab : ∀ l, {j : J | lab j = l}.Finite) :
      LocallyFinite (fun j => D (lab j,slot j)) := by
    intro z
    obtain ⟨U,hU,hfin⟩ := hFull.cornerChart_lf z
    refine ⟨U,hU,(hfin.biUnion (fun k _ => hfinLab k)).subset ?_⟩
    rintro j ⟨m,hm,hmU⟩
    refine mem_biUnion (x := lab j) ⟨m,?_,hmU⟩ rfl
    obtain ⟨v,hv,rfl⟩ := hDsub (lab j,slot j) hm
    change (T (lab j) (slot j)).torusMap v ∈ _
    rw [(T (lab j) (slot j)).torusMap_eq]
    exact (Qv.Q.cornerChart (lab j)).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart (lab j)).scale_four.le
      ⟨_,Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 false
        (ha (lab j) (slot j)) (hw (lab j) (slot j)) (hw' (lab j) (slot j)) hv),rfl⟩
  have hClearAny := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η_fill Qv hLift E hE (Z ∪ R)
    (hZcl.union hRcl) (fun k => (hZwhit k).union_right (hWh k))
    (fun k => (hZcol k).union_right (hCol k))
  refine ⟨α,w,ha,hw,hw',T,E,fun i => ⟨hE i,min_le_left _ _⟩,hRcl,
    fun k => ⟨hWh k,hCol k⟩,hpw,fun p q hpq => (hpw hpq).mono (hDsub p) (hDsub q),
    hDR,hlfChosen,?_,hClearAny,?_⟩
  · intro p
    obtain ⟨U,hU,hDom,hCD,hBij,hInj,_,hWall,_,hSmall⟩ := hReg p
    exact ⟨hWall,hSmall,U,hU,hDom,hCD,hBij,hInj⟩
  intro S1 hClear
  have hStage1 (p : Qv.Q.S.κ × ℕ) (k : Qv.Q.S.κ) : Disjoint (D p) (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    refine ((hClear.1.1.2.2.2.2.1 k).mono_right
      ((hDR p).trans subset_union_right)).symm.union_right (disjoint_iUnion_right.mpr ?_)
    intro j
    have hk := hClear.1.1.2.2.2.1 k j
    have hkKind := hClear.1.1.2.2.1 k j
    cases hkind : S1.kind k j with
    | localFill V fill ht hlr hlot hloc hfor hsm =>
      rw [hkind] at hk
      exact (hk.2.mono_right
        ((hDR p).trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
    | parallelTorus m s a v hab hv hv' hA hB =>
      rw [hkind] at hk hkKind
      obtain ⟨N,_,hSub,hN⟩ := hk
      have hN' : Disjoint (D p) N := (hN.mono_right
        ((hDR p).trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
      have hiss : S1.isParTorus k j := by
        unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus
        rw [hkind]
        trivial
      have hx := hClear.1.1.1 ⟨k,⟨j,hiss⟩⟩
      dsimp only at hx
      obtain ⟨hlab,hs,hα,hρ⟩ := S1.parTorus_eq_of_kind k j hkind hiss
      have hPar : Disjoint ((T p.1 p.2).torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift m s hab hv hv').torusMap '' swarmFullThickTorus4D) := by
        by_cases hm : p.1 = m
        · have hbε : |8 * S1.parTorusAlpha k j hiss| < 2*b m := by
            apply hx.2.2.2.1.trans_le
            exact (min_le_right _ _).trans (by change 2*b (S1.parTorusLabel k j hiss) ≤ 2*b m; rw [hlab])
          rw [hα,abs_of_pos (mul_pos (by norm_num) hkKind.1)] at hbε
          have hbnd : a + 2*v < α p.1 p.2 - 2*w p.1 p.2 := by
            rw [← hm] at hbε
            linarith [hkKind.2.2.1,hbα p.1 p.2,(hnum p.1 p.2).2.2.2,(hnum p.1 p.2).1]
          have heq : (T p.1 p.2).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift p.1 false
            (ha p.1 p.2) (hw p.1 p.2) (hw' p.1 p.2)).torusMap := funext (T p.1 p.2).torusMap_eq
          rw [heq]
          clear hlab
          subst m
          exact (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift p.1 s false
            hkKind.1 hkKind.2.1 hv hkKind.2.2.1
            (hnum p.1 p.2).1 (hnum p.1 p.2).2.2.1 (hw p.1 p.2) (hnum p.1 p.2).2.2.2 hbnd).symm
        · rw [show (T p.1 p.2).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift p.1 false
            (ha p.1 p.2) (hw p.1 p.2) (hw' p.1 p.2)).torusMap from funext (T p.1 p.2).torusMap_eq]
          exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift hm false s
            (ha p.1 p.2) (hw p.1 p.2) (hw' p.1 p.2) hab hv hv'
      exact (hN'.union_right (hPar.mono_left (hDsub p))).mono_right hSub
  refine ⟨hStage1,?_,?_⟩
  · intro p
    have ht := hTrans p.1 (α p.1 p.2) ⟨(hnum p.1 p.2).1,
      (hnum p.1 p.2).2.1.trans (min_le_right _ _)⟩
    have hZ := ht.2.2.2 (w p.1 p.2) (hw p.1 p.2) (hw' p.1 p.2) (ha p.1 p.2)
    rw [← show (T p.1 p.2).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift p.1 false
      (ha p.1 p.2) (hw p.1 p.2) (hw' p.1 p.2)).torusMap from funext (T p.1 p.2).torusMap_eq] at hZ
    have hStrict := hcut p.1 false (ha p.1 p.2) (hw p.1 p.2) (hw' p.1 p.2) (T p.1 p.2)
      ((abs_of_pos (hnum p.1 p.2).1).trans_le ((hnum p.1 p.2).2.1.trans (min_le_left _ _))) _ hZ.1
    have hStrict' (j : Fin (S1.C p.1).g) : (S1.δ p.1).1 j < ‖(zOf p.1 (α p.1 p.2)).1 - (S1.C p.1).u j‖ :=
      ((S1.δ p.1).2 j).2.trans_lt (hStrict j)
    let q : StandardHandle := (zOf p.1 (α p.1 p.2),⟨0,mem_closedBall_self zero_le_one⟩)
    have hNonprivate : (Qv.Q.S.whitney p.1).core q.1 ≠ Qv.Q.q p.1 := by
      intro he
      exact ht.2.1 (congrArg Prod.snd (hUnique p.1 p.1 q.1 he))
    exact ⟨q.1,ht.1,hStrict',hZ.1,hNonprivate,
      ⟨handleToEuc4 q,⟨q,fun j => (hStrict' j).le,rfl⟩,
        (S1.B.swarmF_core_eq S1.ρ p.1 q.1).trans hZ.1⟩,hZ.2⟩
  · intro _ _ _ oc sep p m
    apply Disjoint.mono_left (hDsub p)
    rw [show (T p.1 p.2).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift p.1 false
      (ha p.1 p.2) (hw p.1 p.2) (hw' p.1 p.2)).torusMap from funext (T p.1 p.2).torusMap_eq]
    exact SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m p.1
      (sep.M_B1 m) (sep.validMB1.hCollar m) false (hnum p.1 p.2).1
      (hnum p.1 p.2).2.2.1 (hw p.1 p.2) (hnum p.1 p.2).2.2.2
      (sep.validMB1.hCoreDisjPar m p.1 false (hnum p.1 p.2).1
        (hnum p.1 p.2).2.2.1 (hw p.1 p.2) (hnum p.1 p.2).2.2.2).symm


#print axioms cdxUltra25B_angularReserveShell
#print axioms isCompact_cdxUltra25B_angularReserveShell
#print axioms cdxUltra25B_parTorus_punctured_sub_angularReserveShell
#print axioms cdxUltra25B_angularReserveUnion_admissible
#print axioms cdxUltra25B_reserve_countable_before_stage1
end Joint
end Poincare4DModern.Core
