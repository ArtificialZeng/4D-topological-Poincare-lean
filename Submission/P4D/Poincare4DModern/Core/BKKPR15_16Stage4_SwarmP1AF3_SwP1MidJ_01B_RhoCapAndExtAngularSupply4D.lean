/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01A_EnrichedSepSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `SwP1MidJ_01B`: Extended Angular Reserve Shell & `ρ_user`-Capped Enriched Supply
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01B_RhoCapAndExtAngularSupply4D`)

Zero-extra-hypothesis `S1.ρ k` cap & donor-collar clearance upgrade of `SwM1Donor_01A`:
1. **`swP1MidJ_exists_extAngularReserveUnion`**:
   For ANY per-label radius `0 < r_res l ≤ 1/4`, produces a closed admissible reserve set
   `Z_res ⊇ cdxUltra25B_angularReserveUnion Qv` avoiding all Whitney cores and outer collars, and
   containing `T.torusMap (torusChordMap z)` on the ENTIRE donor collar `{r_res l ≤ ‖z.1‖ ≤ 1, ‖z.2‖ ≤ 1}`
   for all positive-offset donors (`0 < α ≤ 1/200, 0 < w ≤ α / 8`).
2. **`swP1MidJ_exists_monotone_S1_sep_extra_with_rhoCap`**:
   Drop-in upgrade of `SwM1Donor_01A.swM1Donor_exists_monotone_S1_sep_and_extra_avoiding` enforcing
   arbitrary `Qv`-only `(S1.ρ k).1 ≤ ρ_user k` via `Sub24Prot_02C2`'s `ρ_cap_extra` slot!
3. **`swP1MidJ_monotoneExtAngularSupply_with_rhoCap_uncond`**:
   Combines (1) + (2) unconditionally for arbitrary `(r_res, ρ_user)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private childALead_uPunc childALead_pinch_near_uPunc_eq_self
  childALead_continuousOn_swarmAngleShift2D_sphere childALead_swarmAngleShift2D_neg_uPunc from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_02A_Prop162ParallelCopiesAndTagging4D

section ExtendedAngularReserve

private lemma swP1MidJ_exists_angular_margin {δ_q : ℝ} (hδ0 : 0 < δ_q) (hδ4 : δ_q ≤ 1 / 4) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ childALead_puncShiftMargin ∧
      ∀ {θ : Euc 2}, ‖θ‖ = 1 → δ_q ^ 2 / 2 ≤ ‖θ - torusBaseE0‖ ^ 2 →
        ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 →
          μ ≤ ‖swarmAngleShift2D (-(swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv θ))) -
            torusBaseE0‖ := by
  let S₁ : Set (Euc 2) := Metric.sphere (0 : Euc 2) 1 ∩ {θ : Euc 2 | δ_q ^ 2 / 2 ≤ ‖θ - torusBaseE0‖ ^ 2}
  have hS1_cpt : IsCompact S₁ :=
    (isCompact_sphere (0 : Euc 2) 1).inter_right
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm.pow 2))
  have hS1_ne : S₁.Nonempty := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0, by
    change δ_q ^ 2 / 2 ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2
    have h4 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0]; norm_num
    rw [h4]; nlinarith⟩
  let f₁ : Euc 2 → ℝ := fun θ => ‖swarmPuncDiskDiffeo2D.toEquiv θ - childALead_uPunc‖
  obtain ⟨θ₀, hθ₀, hmin₁⟩ := hS1_cpt.exists_isMinOn hS1_ne
    (((swarmPuncDiskDiffeo2D.contDiff_toFun.continuous).sub continuous_const).norm : Continuous f₁).continuousOn
  have hc1_pos : 0 < ‖swarmPuncDiskDiffeo2D.toEquiv θ₀ - childALead_uPunc‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq => by
      have he := swarmPuncDiskDiffeo2D.toEquiv.injective hEq
      have hge : δ_q ^ 2 / 2 ≤ ‖θ₀ - torusBaseE0‖ ^ 2 := hθ₀.2
      rw [he, sub_self, norm_zero] at hge; nlinarith)
  let c₁ : ℝ := min ‖swarmPuncDiskDiffeo2D.toEquiv θ₀ - childALead_uPunc‖ (1 / 100)
  have hc10 : 0 < c₁ := lt_min hc1_pos (by norm_num)
  let S₂ : Set (Euc 2) := Metric.sphere (0 : Euc 2) 1 ∩ {w : Euc 2 | c₁ ≤ ‖w - childALead_uPunc‖}
  have hS2_cpt : IsCompact S₂ :=
    (isCompact_sphere (0 : Euc 2) 1).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hS2_ne : S₂.Nonempty := ⟨-childALead_uPunc, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg]; unfold childALead_uPunc; rw [norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0]), by
    change c₁ ≤ ‖-childALead_uPunc - childALead_uPunc‖
    have h2 : ‖-childALead_uPunc - childALead_uPunc‖ = 2 := by
      rw [show -childALead_uPunc - childALead_uPunc = (-2 : ℝ) • childALead_uPunc by module,
        norm_smul, Real.norm_eq_abs]; unfold childALead_uPunc
      rw [norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0]; norm_num
    rw [h2]; linarith [min_le_right ‖swarmPuncDiskDiffeo2D.toEquiv θ₀ - childALead_uPunc‖ (1 / 100)]⟩
  let f₂ : Euc 2 → ℝ := fun w => ‖swarmAngleShift2D (-w) - torusBaseE0‖
  obtain ⟨w₀, hw₀, hmin₂⟩ := hS2_cpt.exists_isMinOn hS2_ne
    (((childALead_continuousOn_swarmAngleShift2D_sphere.mono inter_subset_left).sub continuousOn_const).norm :
      ContinuousOn f₂ S₂)
  have hμ0 : 0 < ‖swarmAngleShift2D (-w₀) - torusBaseE0‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq => by
      have hw0n : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀.1
      have hinj : swarmAngleShift2D (-w₀) = swarmAngleShift2D (-childALead_uPunc) :=
        hEq.trans childALead_swarmAngleShift2D_neg_uPunc.symm
      have heq_neg : -w₀ = -childALead_uPunc := by
        have h := swarmPsiShift_injOn
          (show euc2ProdToEuc4 (-w₀, torusBaseE0) ∈ a4TorusAnnulusDom by
            refine ⟨?_, ?_, ?_, ?_⟩ <;>
              (simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hw0n, norm_torusBaseE0]; norm_num))
          (show euc2ProdToEuc4 (-childALead_uPunc, torusBaseE0) ∈ a4TorusAnnulusDom by
            have hu1 : ‖childALead_uPunc‖ = 1 := by
              unfold childALead_uPunc; rw [norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0]
            refine ⟨?_, ?_, ?_, ?_⟩ <;>
              (simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hu1, norm_torusBaseE0]; norm_num))
          (by unfold swarmPsiShift; simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hinj])
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM h
      have hge : c₁ ≤ ‖w₀ - childALead_uPunc‖ := hw₀.2
      rw [neg_inj.mp heq_neg, sub_self, norm_zero] at hge; linarith)
  refine ⟨min ‖swarmAngleShift2D (-w₀) - torusBaseE0‖ childALead_puncShiftMargin,
    lt_min hμ0 childALead_puncShiftMargin_pos, min_le_right _ _, fun {θ} hθ hge {lam} hlam0 hlam1 => ?_⟩
  set θ' := swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv θ)
  have hθ' : ‖θ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
  have hc1_le : c₁ ≤ ‖θ' - childALead_uPunc‖ := by
    by_contra hlt; push Not at hlt
    have hfix := childALead_pinch_near_uPunc_eq_self hlam0 hlam1
      (by rw [norm_swarmPuncDiskDiffeo2D, hθ]) (hlt.trans_le (min_le_right _ _))
    have hle1 : f₁ θ₀ ≤ f₁ θ := hmin₁ ⟨mem_sphere_zero_iff_norm.mpr hθ, hge⟩
    have hmin : c₁ ≤ ‖swarmPuncDiskDiffeo2D.toEquiv θ - childALead_uPunc‖ := (min_le_left _ _).trans hle1
    rw [hfix] at hmin; linarith
  have hle2 : f₂ w₀ ≤ f₂ θ' := hmin₂ ⟨mem_sphere_zero_iff_norm.mpr hθ', hc1_le⟩
  exact (min_le_left _ _).trans hle2

/-- Generalized model angular reserve shell with arbitrary margin `μ > 0`. -/
def swP1MidJ_angularReserveShell (μ : ℝ) : Set Euc4 :=
  {w ∈ sub24ModelNarrowClosedShell |
    (μ ≤ ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w - torusBaseE0‖ ∨
     μ ≤ ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w - torusBaseE0‖)}

lemma swP1MidJ_isCompact_angularReserveShell (μ : ℝ) :
    IsCompact (swP1MidJ_angularReserveShell μ) := by
  have hnf : ∀ w ∈ sub24ModelNarrowClosedShell, ‖euc4FstCLM w‖ ≠ 0 := fun w hw => by linarith [hw.1.2.2]
  have hns : ∀ w ∈ sub24ModelNarrowClosedShell, ‖euc4SndCLM w‖ ≠ 0 := fun w hw => by
    linarith [s24cModelParTorusShell_snd_gt_63_128 hw.1]
  have hf : ContinuousOn (fun w : Euc4 => ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w - torusBaseE0‖)
      sub24ModelNarrowClosedShell :=
    (((euc4FstCLM.continuous.norm.continuousOn.inv₀ hnf).smul euc4FstCLM.continuous.continuousOn).sub
      continuousOn_const).norm
  have hs : ContinuousOn (fun w : Euc4 => ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w - torusBaseE0‖)
      sub24ModelNarrowClosedShell :=
    (((euc4SndCLM.continuous.norm.continuousOn.inv₀ hns).smul euc4SndCLM.continuous.continuousOn).sub
      continuousOn_const).norm
  have : CompactSpace sub24ModelNarrowClosedShell :=
    isCompact_iff_compactSpace.mp isCompact_sub24ModelNarrowClosedShell
  have hcl : IsClosed {w : sub24ModelNarrowClosedShell |
      μ ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖ ∨
      μ ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖} :=
    (isClosed_le continuous_const (hf.comp_continuous continuous_subtype_val fun w => w.2)).union
      (isClosed_le continuous_const (hs.comp_continuous continuous_subtype_val fun w => w.2))
  have hEq : swP1MidJ_angularReserveShell μ = Subtype.val '' {w : sub24ModelNarrowClosedShell |
      μ ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖ ∨
      μ ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖} := by
    ext w; exact ⟨fun h => ⟨⟨w, h.1⟩, h.2, rfl⟩, by rintro ⟨⟨w, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩⟩
  rw [hEq]; exact hcl.isCompact.image continuous_subtype_val

lemma swP1MidJ_angularReserveShell_disj_whitneyQuarter {μ : ℝ} (hμ : 0 < μ) :
    Disjoint (swP1MidJ_angularReserveShell μ) DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]; intro w hw hW
  have hnf : 0 < ‖euc4FstCLM w‖ := by linarith [hw.1.1.2.2]
  have hns : 0 < ‖euc4SndCLM w‖ := by linarith [s24cModelParTorusShell_snd_gt_63_128 hw.1.1]
  have hunit : ∀ u : Euc 2, 0 < ‖u‖ → 0 ≤ u 0 → u 1 = 0 → ‖u‖⁻¹ • u = torusBaseE0 := fun u hu h0 h1 => by
    have hsq := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, h1] at hsq
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    have hu0 : u 0 = ‖u‖ := by nlinarith
    ext i; fin_cases i <;> simp [torusBaseE0, hu0, h1, inv_mul_cancel₀ hu.ne']
  rcases hw.2 with h1 | h2
  · rw [hunit _ hnf hW.1 hW.2.1, sub_self, norm_zero] at h1; linarith
  · rw [hunit _ hns hW.2.2.1 hW.2.2.2, sub_self, norm_zero] at h2; linarith

/-- **Admissible Per-Label Extended Angular Reserve Union (`swP1MidJ_exists_extAngularReserveUnion`)**. -/
theorem swP1MidJ_exists_extAngularReserveUnion
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (r_res : Qv.Q.S.κ → ℝ) (hr_pos : ∀ l, 0 < r_res l) (hr_le : ∀ l, r_res l ≤ 1 / 4) :
    ∃ Z_res : Set M,
      IsClosed Z_res ∧
      cdxUltra25B_angularReserveUnion Qv ⊆ Z_res ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_res) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_res) ∧
      ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w : ℝ} (_hα0 : 0 < α) (_hα_hi : α ≤ 1 / 200)
        (hw0 : 0 < w) (_hw_le : w ≤ α / 8)
        (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32)
        {z : Euc4}, r_res l ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
          T.torusMap (torusChordMap z) ∈ Z_res := by
  classical
  have hM (l : Qv.Q.S.κ) := swP1MidJ_exists_angular_margin (hr_pos l) (hr_le l)
  choose μ hμ0 hμle hμspec using hM
  let Z_res : Set M := ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' swP1MidJ_angularReserveShell (μ l)
  have hball (l : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ swP1MidJ_angularReserveShell (μ l)) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1.1))
  refine ⟨Z_res, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hFull.cornerChart_lf.subset fun l => ?_).isClosed_iUnion fun l => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨z, hball l hz, rfl⟩
    · exact ((swP1MidJ_isCompact_angularReserveShell (μ l)).image_of_continuousOn
        ((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le
          |>.mono fun _ hz => hball l hz)).isClosed
  · refine Set.iUnion_mono fun l => Set.image_mono ?_
    refine fun w hw => ⟨hw.1, ?_⟩
    exact hw.2.imp (fun h => (hμle l).trans h) (fun h => (hμle l).trans h)
  · intro k; refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hlk : l = k
    · subst hlk; rw [Set.disjoint_left]; rintro y hyW ⟨z, hz, rfl⟩
      have hyBP := s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz.1.1, rfl⟩
      obtain ⟨w, ⟨hwQ, hw4⟩, hEq⟩ := Qv.body_own_whitney_model l ⟨hyW, hyBP⟩
      have hzw := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le hw4 (hball l hz) hEq
      exact Set.disjoint_left.mp (swP1MidJ_angularReserveShell_disj_whitneyQuarter (hμ0 l)) hz (hzw ▸ hwQ)
    · have hsub := (Set.image_mono fun _ (hz : _ ∈ swP1MidJ_angularReserveShell (μ l)) => hz.1.1).trans
        (s24cParTorusShell_sub_carrier Qv hLift l)
      exact (Disjoint.union_left (Qv.body_foreign_whitney_clear l k hlk)
        ((Qv.Q.puncture_avoids_whitney l).mono_right (subset_iUnion (fun i => Set.range (Qv.Q.S.whitney i).core) k))).symm.mono_right hsub
  · intro k; refine disjoint_iUnion_right.mpr fun l => ?_
    have hsub := (Set.image_mono fun _ (hz : _ ∈ swP1MidJ_angularReserveShell (μ l)) => hz.1.1).trans
      (s24cParTorusShell_sub_carrier Qv hLift l)
    exact (Disjoint.union_left ((Qv.Q.transverse_full_collar_clear l k).mono_left
      (subset_union_left.trans subset_union_left)) (Qv.torusPuncture_collar_clear l k)).symm.mono_right hsub
  · intro l sgn α w hα0 hα_hi hw0 hw_le hα16 hw32 T z hq_lo hq_hi hv
    rw [T.torusMap_eq]
    refine mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α w (torusChordMap z), ?_, rfl⟩
    have hz_full : torusChordMap z ∈ swarmFullThickTorus4D := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D hq_hi hv
    refine ⟨sub24_parTorus_subset_narrowClosedShell sgn hα0 hα_hi hw0 hw_le ⟨_, hz_full, rfl⟩, ?_⟩
    set q := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_hi).trans (by norm_num)
    have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_hi).trans (by norm_num)
    have hθ : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 hq0
    have hφ : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 hq1
    set vf := swarmParFlipV1 sgn v; set vn := normalStripMap α w vf
    have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα16 hw0 hw32 (by rw [norm_swarmParFlipV1]; exact hv)
    have hvn0 : |vn 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn
    have hvn1 : |vn 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn
    have hp1 : 0 < 1 + (vn 0 + vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).1]
    have hp2 : 0 < 1 + (vn 0 - vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).2]
    set θ' := swarmNarrowPinchMap (thetaPinchScale w vf) (swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0)))
    set φ' := swarmNarrowPinchMap (phiPinchScale w vf) (swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1)))
    have hθ' : ‖θ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
    have hφ' : ‖φ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
    have hval : swarmParTorusMap sgn α w (torusChordMap z) =
        euc2ProdToEuc4 ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
          (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ')) := by
      unfold swarmParTorusMap torusChordMap
      rw [swarmParStrip4D_on_thick sgn α w hθ hφ hv,
        a4CliffordTwist_torusThickMap hθ' hφ' (by linarith) (by linarith)]
      unfold swarmPsiShift
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [swarmAngleShift2D_smul_pos hp1, swarmAngleShift2D_smul_pos hp2]
    have hfst : ‖euc4FstCLM (swarmParTorusMap sgn α w (torusChordMap z))‖⁻¹ •
        euc4FstCLM (swarmParTorusMap sgn α w (torusChordMap z)) = swarmAngleShift2D (-θ') := by
      rw [hval]; simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hp1.le, norm_swarmAngleShift2D,
        norm_neg, hθ', mul_one, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
    have hsnd : ‖euc4SndCLM (swarmParTorusMap sgn α w (torusChordMap z))‖⁻¹ •
        euc4SndCLM (swarmParTorusMap sgn α w (torusChordMap z)) = swarmAngleShift2D (-φ') := by
      rw [hval]; simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hp2.le, norm_swarmAngleShift2D,
        norm_neg, hφ', mul_one, smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
    have hsum : r_res l ^ 2 ≤ ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 := by
      rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1, ← euc2_norm_sq_expand]
      nlinarith [hr_pos l]
    have hlamθ := thetaPinchScale_bounds hw0 (by linarith : w ≤ 1) vf
    have hlamφ := phiPinchScale_bounds hw0 (by linarith : w ≤ 1) vf
    rcases le_or_gt (r_res l ^ 2 / 2) (‖chordS1 (q 0) - torusBaseE0‖ ^ 2) with h0 | h0
    · left; rw [hfst]; exact hμspec l hθ h0 (lt_of_lt_of_le hw0 hlamθ.1) hlamθ.2
    · right; rw [hsnd]; exact hμspec l hφ (by linarith) (lt_of_lt_of_le hw0 hlamφ.1) hlamφ.2

end ExtendedAngularReserve

section RhoCapSupply

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Drop-in `ρ_user`-Capped Enriched Stage-1 Supply (`swP1MidJ_exists_monotone_S1_sep_extra_with_rhoCap`)**. -/
theorem swP1MidJ_exists_monotone_S1_sep_extra_with_rhoCap
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (Z_user : Set M) (hZuser_cl : IsClosed Z_user)
    (hZuser_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_user)
    (hZuser_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_user)
    (ρ_user : Qv.Q.S.κ → ℝ) (hρ_user : ∀ k, 0 < ρ_user k) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_user) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep ∧
      (∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ ρ_user k) := by
  classical
  have hFull := hEx.toFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by cases c <;> [exact min_le_left _ _; exact le_rfl]
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun _ => min_le_right _ _
  let Z_core : Set M := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_user
  have hZextra_cl : IsClosed Z_extra :=
    ((oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)).union hZuser_cl
  have hZcar_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) oc.toF3S2.clean.carrierUnion :=
    fun k => disjoint_iUnion_right.mpr fun m =>
      Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm (oc.toF3S2.clean.capB_disj_whitney m k).symm
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((hZcar_whit k).union_right (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right (hZuser_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    ((((disjoint_iUnion_right.mpr fun m => Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
        (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right (hZuser_col k))
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  have hSphUnion_cl := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph₀
  obtain ⟨bundle⟩ := sub24_exists_preS1_narrowBundle Qv hLift hEx
    oc.toF3S2.carrierUnion_closed (fun k => (hZcar_whit k).symm) sph₀ hSphUnion_cl
  let ρ_eff : Qv.Q.S.κ → ℝ := fun k => min (bundle.ρ_cap k) (ρ_user k)
  obtain ⟨S1, hClearV3_CL, hHalfway, hSphTor, hSphForRet, hSphLoc, hρ_le_eff, hδ_le, hZfor_disj⟩ :=
    sub24Prot_exists_monotone_stage1_handoff_V3 η_fill Qv hLift hEx oc sph₀
      ε (fun i => (hε_bounds i).1) Z_extra hZextra_cl hZextra_whit hZextra_col
      bundle.Z_for bundle.hZfor_cl bundle.hZfor_whit bundle.hZfor_col
      ρ_eff (fun k => lt_min (bundle.hρ_cap k) (hρ_user k)) bundle.δ_cap bundle.hδ_cap
  have hρ_le : ∀ k, (S1.ρ k).1 ≤ bundle.ρ_cap k := fun k => (hρ_le_eff k).trans (min_le_left _ _)
  have hρ_user_le : ∀ k, (S1.ρ k).1 ≤ ρ_user k := fun k => (hρ_le_eff k).trans (min_le_right _ _)
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearV3_CL.1.1.1 x).2.2.2.1, (hClearV3_CL.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx, label := F.label, sgn := F.sgn, offset := F.offset, width := F.width,
    offset_le := F.offset_le, width_pos := F.width_pos, width_le := F.width_le,
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a)),
    finite_fiber := F.finite_fiber }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra :=
    Set.subset_union_right.trans Set.subset_union_left
  have hClear_car : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClearV3_CL.1.1
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_bounds hε_capA
    S1 hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClear_car C0
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    sub24_pass012A_rawFamily_narrowShell_256 Qv hLift hEx oc probe sph₀ bundle
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.2
      hSphTor hSphForRet hSphLoc hρ_le hδ_le hZfor_disj C0 B
  let sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅ := fun m =>
    (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  let G_all := fun l : Qv.Q.S.κ => sub24_mk_pass2A_narrowGuardData hEx bundle S1 hρ_le hδ_le hZfor_disj l
  have hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) :=
    fun k j hpar => sub24_guardData_nar_disj_notCar hEx bundle S1 hρ_le hδ_le hZfor_disj k j
      (hHalfway.parTorus_not_mem_carrier k j hpar)
  obtain ⟨sep, hExtra⟩ :=
    swM1Donor_exact_sep_with_extra_of_pass2A Qv hLift hFull oc probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.1.2.2.1 hClearV3_CL.2
      hHalfway sph G_all hPar_disj_Dnar hZsl_cl hZsl_disj C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s
  exact ⟨oc, probe, ε, hε_bounds, hε_capA, S1, sep, hClearV3_CL, hHalfway, hExtra, hρ_user_le⟩

/-- **Unconditional `ρ_user`-Capped + Extended Angular-Reserve Enriched Supply**. -/
theorem swP1MidJ_monotoneExtAngularSupply_with_rhoCap_uncond
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (r_res : Qv.Q.S.κ → ℝ) (hr_pos : ∀ l, 0 < r_res l) (hr_le : ∀ l, r_res l ≤ 1 / 4)
    (ρ_user : Qv.Q.S.κ → ℝ) (hρ_user : ∀ k, 0 < ρ_user k) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (Z_res : Set M),
      cdxUltra25B_angularReserveUnion Qv ⊆ Z_res ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep ∧
      (∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ ρ_user k) ∧
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res) ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w : ℝ} (_hα0 : 0 < α) (_hα_hi : α ≤ 1 / 200)
        (hw0 : 0 < w) (_hw_le : w ≤ α / 8)
        (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32)
        {z : Euc4}, r_res l ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T.torusMap (torusChordMap z) ∈ Z_res) := by
  obtain ⟨Z_res, hZcl, hZsub, hZwhit, hZcol, hZcont⟩ :=
    swP1MidJ_exists_extAngularReserveUnion Qv hLift hEx.toFull r_res hr_pos hr_le
  obtain ⟨oc, probe, ε, hε, hεA, S1, sep, hClear, hHalf, hExtra, hρ⟩ :=
    swP1MidJ_exists_monotone_S1_sep_extra_with_rhoCap η_fill Qv hLift hEx
      Z_res hZcl hZwhit hZcol ρ_user hρ_user
  have hRetClear : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res := fun m =>
    (hClear.1.1.2.2.2.2.1 m).mono_right Set.subset_union_right
  exact ⟨oc, probe, ε, hε, hεA, S1, sep, Z_res, hZsub, hClear, hHalf, hExtra, hρ, hRetClear, hZcont⟩

end RhoCapSupply

#print axioms swP1MidJ_exists_extAngularReserveUnion
#print axioms swP1MidJ_exists_monotone_S1_sep_extra_with_rhoCap
#print axioms swP1MidJ_monotoneExtAngularSupply_with_rhoCap_uncond

end Poincare4DModern.Core
