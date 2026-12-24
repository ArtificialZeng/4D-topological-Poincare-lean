import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02B_LogCollarStraighten4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02C3_OutwardUTurnRegularity4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02D_OutwardCapB4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 02D1: Universal Outward A-Cap Helper Engine
(`BKKPR15_16Stage4_SwarmTorusV5Close_02D1_OutwardCapAHelpers4D`)

Provides the core geometric building blocks for the universal outward A-cap repair (`02D2`):
1. `v5c_swarmMeridianAExt_cliffRhoSq_gt_of_gt_one` & `v5c_swarmMeridianAExt_clear_pos`:
   strict Clifford radius outwardness on `{1 < ‖fst z‖, ‖snd z‖ ≤ 3/2}` and positivity of
   coordinates `2, 3` (`0 < z 2`, `1/64 < z 3`).
2. `v5c_exists_delta_whitney_z3_clear`: uniform `δ_w > 0` separating `{cliffRhoSq < (cliffR0 + δ_w)²,
   1/64 ≤ z 3}` from `Set.range (Qv.Q.S.whitney k).core` via `Qv.body_own_whitney_model k`.
3. `v5c_exists_pullback_capA_collar`: local `C^∞` inverse `invA` of `scaledEmbed ∘ swarmMeridianAExt`
   on an open neighborhood `W_A ⊇ v5cAttachingEuc4`, pulling back `C_A.disc.extMap` to `H : Euc4 → Euc4`
   with `H = id` and bijective `fderiv` on `v5cAttachingEuc4`.
4. `v5c_collar_norm_sign_of_radial_deriv`: MVT + tube-lemma sign lemma translating `a(z) < 0`
   (resp. `0 < a(z)`) on `v5cAttachingEuc4` into `1 < ‖fst (H z)‖` (resp. `‖fst (H z)‖ < 1`)
   uniformly on `{1 - ε₁ ≤ ‖fst z‖ < 1, ‖snd z‖ ≤ 1}`.
5. `v5c_outward_capA_finish_from_collar`: shared radial-reparam + thinning + radial push-out +
   cap-diffeo splicer turning ANY outward-collar A-cap into a full outward A-cap clearing `D_thick k`,
   all `swarmLiftParTorus k`, `torusPuncture k`, and `whitney k .core`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section OutwardCapAHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical A-cap index of the genus-1 transverse surface at `k`. -/
abbrev v5cCapAIdx
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    PreparedCapIndex (Qv.Q.transverseSurface k) :=
  Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)

private lemma v5c_cos_add_sin_pos_of_abs_le_3_16 {β : ℝ} (hβ : |β| ≤ 3 / 16) :
    0 < Real.cos β + Real.sin β ∧ 0 < Real.cos β - Real.sin β := by
  have h1 : 1 - β ^ 2 / 2 ≤ Real.cos β := Real.one_sub_sq_div_two_le_cos
  have h2 : |Real.sin β| ≤ |β| := Real.abs_sin_le_abs
  have hβ2 : β ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hβ, abs_nonneg β]
  have hs := abs_le.mp (h2.trans hβ)
  constructor <;> linarith

/-- Exact radial norms of `swarmMeridianAExt z` whenever `‖euc4SndCLM z‖ ≤ 3 / 2`. -/
lemma v5c_swarmMeridianAExt_norms {z : Euc4} (hw : ‖euc4SndCLM z‖ ≤ 3 / 2) :
    ‖euc4FstCLM (swarmMeridianAExt z)‖ =
      ‖euc4FstCLM z‖ * (1 + (Real.cos (euc4SndCLM z 1 / 8) + Real.sin (euc4SndCLM z 1 / 8)) / 64) ∧
    ‖euc4SndCLM (swarmMeridianAExt z)‖ =
      1 + (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64 := by
  have hw1 : |euc4SndCLM z 1 / 8| ≤ 3 / 16 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans hw
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcs := v5c_cos_add_sin_pos_of_abs_le_3_16 hw1
  have hp1 : 0 < 1 + (Real.cos (euc4SndCLM z 1 / 8) + Real.sin (euc4SndCLM z 1 / 8)) / 64 := by linarith [hcs.1]
  have hp2 : 0 < 1 + (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64 := by linarith [hcs.2]
  constructor
  · unfold swarmMeridianAExt; dsimp only
    rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_swarmDiskShift2D, norm_neg,
      Real.norm_of_nonneg hp1.le, mul_comm]
  · unfold swarmMeridianAExt; dsimp only
    rw [euc4SndCLM_euc2ProdToEuc4, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
      Real.norm_of_nonneg hp2.le]

/-- Whenever `1 < ‖euc4FstCLM z‖` and `‖euc4SndCLM z‖ ≤ 3 / 2`, `swarmMeridianAExt z` lies strictly
outside the Clifford thickening (`cliffR0² < cliffRhoSq (swarmMeridianAExt z)`). -/
lemma v5c_swarmMeridianAExt_cliffRhoSq_gt_of_gt_one {z : Euc4}
    (hu : 1 < ‖euc4FstCLM z‖) (hw : ‖euc4SndCLM z‖ ≤ 3 / 2) :
    SwarmV5Geom.cliffR0 ^ 2 < SwarmV5Geom.cliffRhoSq (swarmMeridianAExt z) := by
  obtain ⟨h1, h2⟩ := v5c_swarmMeridianAExt_norms hw
  have hw1 : |euc4SndCLM z 1 / 8| ≤ 3 / 16 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans hw
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcs := v5c_cos_add_sin_pos_of_abs_le_3_16 hw1
  set c := Real.cos (euc4SndCLM z 1 / 8)
  set s := Real.sin (euc4SndCLM z 1 / 8)
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hgt : (c + s) / 64 < ‖euc4FstCLM (swarmMeridianAExt z)‖ - 1 := by
    rw [h1]; nlinarith [hcs.1]
  have heq : SwarmV5Geom.cliffR0 ^ 2 = ((c + s) / 64) ^ 2 + ((c - s) / 64) ^ 2 := by
    rw [SwarmV5Geom.cliffR0_sq]
    calc (2 : ℝ) / 64 ^ 2 = 2 * (c ^ 2 + s ^ 2) / 64 ^ 2 := by rw [hsc]; ring
      _ = _ := by ring
  unfold SwarmV5Geom.cliffRhoSq
  rw [heq, h2]
  have hsub2 : 1 + (c - s) / 64 - 1 = (c - s) / 64 := by ring
  rw [hsub2]
  nlinarith [hcs.1]

/-- Positivity and ball-2 bounds for `swarmMeridianAExt z` on `‖fst z‖ ≤ 5 / 4, ‖snd z‖ ≤ 9 / 8`. -/
lemma v5c_swarmMeridianAExt_clear_pos {z : Euc4}
    (hu : ‖euc4FstCLM z‖ ≤ 5 / 4) (hw : ‖euc4SndCLM z‖ ≤ 9 / 8) :
    swarmMeridianAExt z ∈ Metric.ball (0 : Euc4) 2 ∧
    0 < (swarmMeridianAExt z) 2 ∧
    (1 / 64 : ℝ) < (swarmMeridianAExt z) 3 ∧
    0 < SwarmV5Geom.cliffRhoSq (swarmMeridianAExt z) := by
  obtain ⟨h1, h2⟩ := v5c_swarmMeridianAExt_norms (hw.trans (by norm_num))
  have hw0 : |euc4SndCLM z 0 / 8| ≤ 9 / 64 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans hw
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hw1 : |euc4SndCLM z 1 / 8| ≤ 3 / 16 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans hw
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcs := v5c_cos_add_sin_pos_of_abs_le_3_16 hw1
  have hR2_gt1 : 1 < ‖euc4SndCLM (swarmMeridianAExt z)‖ := by rw [h2]; linarith [hcs.2]
  have hR1_le : ‖euc4FstCLM (swarmMeridianAExt z)‖ ≤ 4 / 3 := by
    rw [h1]
    have hc := (abs_le.mp (Real.abs_cos_le_one (euc4SndCLM z 1 / 8))).2
    have hs := (abs_le.mp (Real.abs_sin_le_one (euc4SndCLM z 1 / 8))).2
    nlinarith [norm_nonneg (euc4FstCLM z)]
  have hR2_le : ‖euc4SndCLM (swarmMeridianAExt z)‖ ≤ 4 / 3 := by
    rw [h2]
    have hc := (abs_le.mp (Real.abs_cos_le_one (euc4SndCLM z 1 / 8))).2
    have hs := (abs_le.mp (Real.abs_sin_le_one (euc4SndCLM z 1 / 8))).1
    linarith
  have hball : swarmMeridianAExt z ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq := euc4_norm_sq_eq_fst_snd (swarmMeridianAExt z)
    nlinarith [norm_nonneg (swarmMeridianAExt z), norm_nonneg (euc4FstCLM (swarmMeridianAExt z)),
      norm_nonneg (euc4SndCLM (swarmMeridianAExt z))]
  have hsh_lo : (1 / 48 : ℝ) < swarmShiftAngle (euc4SndCLM z 0 / 8) := by
    have hmono := strictMono_swarmShiftAngle.monotone (abs_le.mp hw0).1
    have hsin : (9 / 64 : ℝ) - (9 / 64 : ℝ) ^ 3 / 6 < Real.sin (9 / 64) :=
      Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 9 / 64)
    have hlo : (1 / 48 : ℝ) < swarmShiftAngle (-(9 / 64)) := by
      unfold swarmShiftAngle; rw [Real.sin_neg]; linarith
    linarith
  have hsh_hi : swarmShiftAngle (euc4SndCLM z 0 / 8) < 1 / 4 := by
    have hmono := strictMono_swarmShiftAngle.monotone (abs_le.mp hw0).2
    have hsin : (9 / 64 : ℝ) - (9 / 64 : ℝ) ^ 3 / 6 < Real.sin (9 / 64) :=
      Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 9 / 64)
    have hhi : swarmShiftAngle (9 / 64) < 1 / 4 := by unfold swarmShiftAngle; linarith
    linarith
  have hcos_pos : 0 < Real.cos (swarmShiftAngle (euc4SndCLM z 0 / 8)) := by
    have hpi := Real.two_le_pi
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_gt : (1 / 64 : ℝ) < Real.sin (swarmShiftAngle (euc4SndCLM z 0 / 8)) := by
    have h1 := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < swarmShiftAngle (euc4SndCLM z 0 / 8))
    have hmono : Real.sin (1 / 48) ≤ Real.sin (swarmShiftAngle (euc4SndCLM z 0 / 8)) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
        ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ hsh_lo.le
    have h148 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 48)
    nlinarith
  have hz2 : (swarmMeridianAExt z) 2 =
      (1 + (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64) *
        Real.cos (swarmShiftAngle (euc4SndCLM z 0 / 8)) := by
    unfold swarmMeridianAExt; dsimp only; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
  have hz3 : (swarmMeridianAExt z) 3 =
      (1 + (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64) *
        Real.sin (swarmShiftAngle (euc4SndCLM z 0 / 8)) := by
    unfold swarmMeridianAExt; dsimp only; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
  have hp2 : 1 < 1 + (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64 := by linarith [hcs.2]
  refine ⟨hball, by rw [hz2]; exact mul_pos (by linarith) hcos_pos, by rw [hz3]; nlinarith, ?_⟩
  unfold SwarmV5Geom.cliffRhoSq
  nlinarith [sq_nonneg (‖euc4FstCLM (swarmMeridianAExt z)‖ - 1)]

/-- Compactness margin separating `{cliffRhoSq < (cliffR0 + δ_w)² ∧ 1/64 ≤ z 3}` from `whitney k .core`. -/
lemma v5c_exists_delta_whitney_z3_clear
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    ∃ δ_w : ℝ, 0 < δ_w ∧ δ_w ≤ 1 / 16 ∧
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
          {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ_w) ^ 2 ∧ (1 / 64 : ℝ) ≤ z 3})
        (Set.range (Qv.Q.S.whitney k).core) := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hInj4 := C.scaledEmbed_injOn hR4.le
  let B : Set Euc4 := {z : Euc4 | SwarmV5Geom.cliffRhoSq z ≤ (SwarmV5Geom.cliffR0 + 1 / 16) ^ 2 ∧ (1 / 64 : ℝ) ≤ z 3}
  have hB_sub2 : B ⊆ Metric.ball (0 : Euc4) 2 := fun z hz =>
    (SwarmV5Geom.cliffRhoSq_lt_bounds (by linarith [SwarmV5Geom.cliffR0_pos])
      (by linarith [SwarmV5Geom.cliffR0_lt_16]) hz.1).2.2.2.2
  have hB_cl : IsClosed B :=
    (isClosed_le SwarmV5Geom.continuous_cliffRhoSq continuous_const).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)
  have hB_cpt : IsCompact B :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hB_cl fun z hz => Metric.ball_subset_closedBall (hB_sub2 hz)
  have hCB_cont : ContinuousOn C.scaledEmbed B :=
    (OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.mono
      fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hB_sub2 hz)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hW_cl : IsClosed (Set.range (Qv.Q.S.whitney k).core) :=
    (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed
  let S : Set Euc4 := {z : Euc4 | z ∈ B ∧ C.scaledEmbed z ∈ Set.range (Qv.Q.S.whitney k).core}
  have hS_cpt : IsCompact S :=
    hB_cpt.of_isClosed_subset (hCB_cont.preimage_isClosed_of_isClosed hB_cpt.isClosed hW_cl) fun _ hz => hz.1
  by_cases hne : S.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hS_cpt.exists_isMinOn hne SwarmV5Geom.continuous_cliffRhoSq.continuousOn
    have hz₀_gt : SwarmV5Geom.cliffR0 ^ 2 < SwarmV5Geom.cliffRhoSq z₀ := by
      refine lt_of_not_ge fun hle => ?_
      have hmem_dp : C.scaledEmbed z₀ ∈ (Qv.Q.transverseSurface k).body.thickening ∪
          Set.range (Qv.Q.torusPuncture k).framing := by
        rcases SwarmV5Geom.cliffRhoSq_le_mem_stage_union_puncture hle with hD | ⟨p, hp⟩
        · left; rw [hLift.body_thickening_eq k]; exact ⟨z₀, hD, rfl⟩
        · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩
      obtain ⟨w, hwQ, hwEq⟩ := Qv.body_own_whitney_model k ⟨hz₀.2, hmem_dp⟩
      have hz0_eq : w = z₀ := hInj4 hwQ.2 (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hB_sub2 hz₀.1))) hwEq
      have hw3 : z₀ 3 = 0 := hz0_eq ▸ hwQ.1.2.2.2
      linarith [hz₀.1.2]
    have hrt_gt : SwarmV5Geom.cliffR0 < Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) := by
      have h1 : SwarmV5Geom.cliffR0 ^ 2 < Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) ^ 2 := by
        rw [Real.sq_sqrt (SwarmV5Geom.cliffRhoSq_nonneg z₀)]; exact hz₀_gt
      nlinarith [SwarmV5Geom.cliffR0_pos, Real.sqrt_nonneg (SwarmV5Geom.cliffRhoSq z₀)]
    let δ_w : ℝ := min (1 / 16) ((Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) - SwarmV5Geom.cliffR0) / 2)
    have hδ0 : 0 < δ_w := lt_min (by norm_num) (by linarith)
    have hδ16 : δ_w ≤ 1 / 16 := min_le_left _ _
    refine ⟨δ_w, hδ0, hδ16, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hz1, hz3⟩, rfl⟩ hzW
    have hzB : z ∈ B := ⟨(le_of_lt hz1).trans (by nlinarith [SwarmV5Geom.cliffR0_pos, hδ0, hδ16]), hz3⟩
    have hle : SwarmV5Geom.cliffRhoSq z₀ ≤ SwarmV5Geom.cliffRhoSq z := hmin ⟨hzB, hzW⟩
    have hlt : SwarmV5Geom.cliffR0 + δ_w < Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) := by
      linarith [min_le_right (1 / 16 : ℝ) ((Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) - SwarmV5Geom.cliffR0) / 2)]
    have hlt_sq : (SwarmV5Geom.cliffR0 + δ_w) ^ 2 < SwarmV5Geom.cliffRhoSq z₀ := by
      have h := mul_self_lt_mul_self (by linarith [SwarmV5Geom.cliffR0_pos]) hlt
      rwa [← sq, ← sq, Real.sq_sqrt (SwarmV5Geom.cliffRhoSq_nonneg z₀)] at h
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 16, by norm_num, le_rfl, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hz1, hz3⟩, rfl⟩ hzW
    have : z ∈ S := ⟨⟨le_of_lt hz1, hz3⟩, hzW⟩
    rw [hne] at this; exact this

private lemma v5c_exists_open_swarmMeridianAExt_regular :
    ∃ U_A : Set Euc4, IsOpen U_A ∧ v5cAttachingEuc4 ⊆ U_A ∧
      ∀ z ∈ U_A, swarmMeridianAExt z ∈ Metric.ball (0 : Euc4) 2 ∧
        Function.Bijective (fderiv ℝ swarmMeridianAExt z) := by
  have hloc : ∀ z ∈ v5cAttachingEuc4, ∃ ρ > 0,
      ∀ w ∈ Metric.ball z ρ, swarmMeridianAExt w ∈ Metric.ball (0 : Euc4) 2 ∧
        Function.Bijective (fderiv ℝ swarmMeridianAExt w) := by
    intro z hz
    let p : StandardHandle :=
      (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
       ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩)
    have hzp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hbij : Function.Bijective (fderiv ℝ swarmMeridianAExt z) := hzp ▸ swarmMeridianAExt_bijective_fderiv p
    have hball : swarmMeridianAExt z ∈ Metric.ball (0 : Euc4) 2 :=
      hzp ▸ swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩
    let L₀ := fderiv ℝ swarmMeridianAExt z
    let e₀ : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective L₀.toLinearMap hbij).toContinuousLinearEquiv
    have hC_pos : 0 < ‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ + 1 := by linarith [norm_nonneg (e₀.symm : Euc4 →L[ℝ] Euc4)]
    have hopen : IsOpen ({w : Euc4 | ‖fderiv ℝ swarmMeridianAExt w - L₀‖ < (‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹} ∩
        swarmMeridianAExt ⁻¹' Metric.ball (0 : Euc4) 2) :=
      (isOpen_lt ((contDiff_swarmMeridianAExt.continuous_fderiv (by simp)).sub continuous_const).norm continuous_const).inter
        (Metric.isOpen_ball.preimage contDiff_swarmMeridianAExt.continuous)
    have hmem : z ∈ {w : Euc4 | ‖fderiv ℝ swarmMeridianAExt w - L₀‖ < (‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹} ∩
        swarmMeridianAExt ⁻¹' Metric.ball (0 : Euc4) 2 :=
      ⟨by change ‖L₀ - L₀‖ < _; rw [sub_self, norm_zero]; exact inv_pos.mpr hC_pos, hball⟩
    obtain ⟨ρ, hρ0, hsub⟩ := Metric.isOpen_iff.mp hopen z hmem
    refine ⟨ρ, hρ0, fun w hw => ⟨(hsub hw).2, ?_⟩⟩
    have hclose : ‖fderiv ℝ swarmMeridianAExt w - L₀‖ < (‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹ := (hsub hw).1
    have hinj : Function.Injective (fderiv ℝ swarmMeridianAExt w) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv_ne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hLv : L₀ v = (L₀ - fderiv ℝ swarmMeridianAExt w) v := by simp [hv]
      have hv_eq : v = (e₀.symm : Euc4 →L[ℝ] Euc4) ((L₀ - fderiv ℝ swarmMeridianAExt w) v) := by
        rw [← hLv]; exact (e₀.symm_apply_apply v).symm
      have hbd1 : ‖v‖ ≤ ‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ swarmMeridianAExt w - L₀‖ * ‖v‖ := by
        calc ‖v‖ = ‖(e₀.symm : Euc4 →L[ℝ] Euc4) ((L₀ - fderiv ℝ swarmMeridianAExt w) v)‖ := by rw [← hv_eq]
          _ ≤ ‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ * ‖(L₀ - fderiv ℝ swarmMeridianAExt w) v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ * (‖L₀ - fderiv ℝ swarmMeridianAExt w‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ swarmMeridianAExt w - L₀‖ * ‖v‖ := by
              rw [norm_sub_rev, mul_assoc]
      have hprod_lt : ‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ swarmMeridianAExt w - L₀‖ < 1 := by
        have h1 : (‖(e₀.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖fderiv ℝ swarmMeridianAExt w - L₀‖ < 1 := by
          have h := mul_lt_mul_of_pos_left hclose hC_pos
          rwa [mul_inv_cancel₀ hC_pos.ne'] at h
        nlinarith [norm_nonneg (fderiv ℝ swarmMeridianAExt w - L₀)]
      nlinarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  choose ρ_loc hρ_pos hρ_ok using fun z : v5cAttachingEuc4 => hloc z.1 z.2
  refine ⟨⋃ z : v5cAttachingEuc4, Metric.ball z.1 (ρ_loc z), isOpen_iUnion fun _ => Metric.isOpen_ball,
    fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ_pos ⟨z, hz⟩)⟩, fun z hz => ?_⟩
  rcases Set.mem_iUnion.mp hz with ⟨w, hw⟩; exact hρ_ok w z hw

omit [SecondCountableTopology M] in
private lemma v5c_bij_fderiv_of_comp_eq_nhds
    {F_A G : Euc4 → M} {H : Euc4 → Euc4} {W U_A : Set Euc4} {z : Euc4}
    (hUA : IsOpen U_A) (hW : IsOpen W) (hzU : z ∈ U_A) (hzW : z ∈ W)
    (hFA : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_A U_A)
    (hH : ContDiffOn ℝ ∞ H W) (hHz : H z = z)
    (hEq : ∀ q ∈ W, F_A (H q) = G q)
    (hG_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) :
    Function.Bijective (fderiv ℝ H z) := by
  have hGz : F_A z = G z := (congrArg F_A hHz.symm).trans (hEq z hzW)
  have hFA_H_ev : ((chartAt Euc4 (G z) ∘ F_A) ∘ H) =ᶠ[𝓝 z] (chartAt Euc4 (G z) ∘ G) :=
    Filter.eventually_of_mem (hW.mem_nhds hzW) fun q hq => by
      simp only [Function.comp_apply, hEq q hq]
  have hchFA_diff : DifferentiableAt ℝ (chartAt Euc4 (G z) ∘ F_A) z := by
    have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G z) ∘ F_A) z :=
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (by rw [hGz]; exact mem_chart_source Euc4 _))).comp z
        (hFA.contMDiffAt (hUA.mem_nhds hzU))
    exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
  have hH_diff : DifferentiableAt ℝ H z :=
    (hH.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp)
  have hchFA_fd : HasFDerivAt (chartAt Euc4 (G z) ∘ F_A)
      (fderiv ℝ (chartAt Euc4 (G z) ∘ F_A) z) (H z) := by
    rw [hHz]; exact hchFA_diff.hasFDerivAt
  have hcomp : HasFDerivAt (chartAt Euc4 (G z) ∘ G)
      ((fderiv ℝ (chartAt Euc4 (G z) ∘ F_A) z).comp (fderiv ℝ H z)) z :=
    (hchFA_fd.comp z hH_diff.hasFDerivAt).congr_of_eventuallyEq hFA_H_ev.symm
  have hfd_eq : fderiv ℝ (chartAt Euc4 (G z) ∘ F_A) z ∘L fderiv ℝ H z =
      fderiv ℝ (chartAt Euc4 (G z) ∘ G) z := hcomp.fderiv.symm
  have hinj : Function.Injective (fderiv ℝ H z) := by
    intro v₁ v₂ hv
    apply hG_bij.1
    rw [← hfd_eq]
    simp only [ContinuousLinearMap.comp_apply, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

omit [SecondCountableTopology M] in
private lemma v5c_comp_openChart4D_regular
    (φ : OpenChart4D_A4 M) {f : Euc4 → Euc4} (hf : ContDiff ℝ ∞ f)
    {U : Set Euc4} (hU_dom : ∀ z ∈ U, f z ∈ φ.dom)
    (hU_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ f z)) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ.map ∘ f) U ∧
    ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 ((φ.map ∘ f) z) ∘ (φ.map ∘ f)) z) :=
  ⟨φ.smooth_on.comp (hf.contMDiff.contMDiffOn (s := U)) hU_dom,
   fun z hz => φ.comp_regular hf.contDiffAt (hU_dom z hz) (hU_bij z hz)⟩

/-- Pull back `C_A.disc.extMap` into `Euc4` along the local `C^∞` inverse `invA` of
`C.scaledEmbed ∘ swarmMeridianAExt` on an open neighborhood of `v5cAttachingEuc4`. -/
lemma v5c_exists_pullback_capA_collar
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    ∃ (W_A W : Set Euc4) (invA : M → Euc4) (H : Euc4 → Euc4),
      IsOpen W_A ∧ v5cAttachingEuc4 ⊆ W_A ∧
      (∀ z ∈ W_A, swarmMeridianAExt z ∈ Metric.ball (0 : Euc4) 2 ∧
        Function.Bijective (fderiv ℝ swarmMeridianAExt z)) ∧
      Set.InjOn ((Qv.Q.cornerChart k).chart.scaledEmbed ∘ swarmMeridianAExt) W_A ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ invA
        (((Qv.Q.cornerChart k).chart.scaledEmbed ∘ swarmMeridianAExt) '' W_A) ∧
      (∀ z ∈ W_A, invA ((Qv.Q.cornerChart k).chart.scaledEmbed (swarmMeridianAExt z)) = z) ∧
      (∀ y ∈ ((Qv.Q.cornerChart k).chart.scaledEmbed ∘ swarmMeridianAExt) '' W_A,
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmMeridianAExt (invA y)) = y) ∧
      IsOpen W ∧ v5cAttachingEuc4 ⊆ W ∧
      ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ W, H z ∈ W_A ∧
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmMeridianAExt (H z)) =
          (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.extMap z) ∧
      (∀ z ∈ v5cAttachingEuc4, H z = z ∧ Function.Bijective (fderiv ℝ H z)) := by
  let jA := v5cCapAIdx Qv k
  let C_A := Qv.capSmooth k jA
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  let φ := OpenChart4D_A4.ofSmoothChart4D C hR4
  let F_A : Euc4 → M := φ.map ∘ swarmMeridianAExt
  obtain ⟨U_A, hUA_open, hAtt_UA, hUA_ok⟩ := v5c_exists_open_swarmMeridianAExt_regular
  have hUA_dom : ∀ z ∈ U_A, swarmMeridianAExt z ∈ φ.dom := fun z hz =>
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hUA_ok z hz).1
  obtain ⟨hFA_cd, hFA_bij⟩ := v5c_comp_openChart4D_regular φ contDiff_swarmMeridianAExt
    hUA_dom (fun z hz => (hUA_ok z hz).2)
  have hFA_inj : Set.InjOn F_A v5cAttachingEuc4 := by
    intro z₁ hz₁ z₂ hz₂ hEq
    let p₁ : StandardHandle := (⟨euc4FstCLM z₁, mem_closedBall_zero_iff.mpr hz₁.1.le⟩,
      ⟨euc4SndCLM z₁, mem_closedBall_zero_iff.mpr hz₁.2⟩)
    let p₂ : StandardHandle := (⟨euc4FstCLM z₂, mem_closedBall_zero_iff.mpr hz₂.1.le⟩,
      ⟨euc4SndCLM z₂, mem_closedBall_zero_iff.mpr hz₂.2⟩)
    have h1 : handleToEuc4 p₁ = z₁ := euc2ProdToEuc4_euc4ToEuc2Prod z₁
    have h2 : handleToEuc4 p₂ = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
    have hInj4 := C.scaledEmbed_injOn hR4.le
    have hEq' := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (hUA_ok z₁ (hAtt_UA hz₁)).1))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (hUA_ok z₂ (hAtt_UA hz₂)).1)) hEq
    rw [← h1, ← h2] at hEq'
    rw [← h1, ← h2, swarmMeridianA_handle_injective hEq']
  obtain ⟨W_A, invA, hWA_open, hAtt_WA, hWA_UA, hWA_inj, hFAWA_open, hinvA_cd, hinv_l, hinv_r⟩ :=
    exists_open_diffeo_of_compact_injOn hUA_open v5cAttachingEuc4_isCompact hAtt_UA hFA_cd hFA_bij hFA_inj
  let H : Euc4 → Euc4 := invA ∘ C_A.disc.extMap
  let W : Set Euc4 := C_A.disc.extMap ⁻¹' (F_A '' W_A)
  have hW_open : IsOpen W := hFAWA_open.preimage C_A.disc.contMDiff_extMap.continuous
  have hCA_eq_FA : ∀ z ∈ v5cAttachingEuc4, C_A.disc.extMap z = F_A z := by
    intro z hz
    let p : attachingRegion :=
      ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
        ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hzp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hzp, C_A.disc.extMap_eq p.1, C_A.disc.agrees_boundary p, hLift.basisA_map_eq k p]
    change C.scaledEmbed ((swarmModelStage.toThickened.basisA swarmModelIdx0).map p) =
      C.scaledEmbed (swarmMeridianAExt (handleToEuc4 p.1))
    rw [← swarmModelMeridianA.agrees_boundary p]; rfl
  have hAtt_W : v5cAttachingEuc4 ⊆ W := fun z hz => ⟨z, hAtt_WA hz, (hCA_eq_FA z hz).symm⟩
  have hH_cd : ContDiffOn ℝ ∞ H W := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hinvA_cd.comp C_A.disc.contMDiff_extMap.contMDiffOn fun _ hz => hz
  have hH_in : ∀ z ∈ W, H z ∈ W_A ∧ F_A (H z) = C_A.disc.extMap z := by
    intro z hz
    rcases hz with ⟨w, hw, hEq⟩
    have hHz : H z = w := by dsimp only [H, Function.comp_apply]; rw [← hEq, hinv_l w hw]
    exact ⟨hHz ▸ hw, hHz.symm ▸ hEq⟩
  have hH_att : ∀ z ∈ v5cAttachingEuc4, H z = z ∧ Function.Bijective (fderiv ℝ H z) := by
    intro z hz
    have hHz : H z = z := by dsimp only [H, Function.comp_apply]; rw [hCA_eq_FA z hz, hinv_l z (hAtt_WA hz)]
    let p : StandardHandle := (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩)
    have hzp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    exact ⟨hHz, v5c_bij_fderiv_of_comp_eq_nhds hUA_open hW_open (hAtt_UA hz) (hAtt_W hz)
      hFA_cd hH_cd hHz (fun q hq => (hH_in q hq).2) (hzp ▸ C_A.bij_fderiv p)⟩
  exact ⟨W_A, W, invA, H, hWA_open, hAtt_WA, fun z hz => hUA_ok z (hWA_UA hz), hWA_inj,
    hinvA_cd, hinv_l, hinv_r, hW_open, hAtt_W, hH_cd, hH_in, hH_att⟩

/-- MVT + tube-lemma sign lemma: if `0 < sgn * ⟨u, fst (DH z (u, 0))⟩` everywhere on `v5cAttachingEuc4`
(`sgn = 1` or `-1`), then on a uniform inner collar `1 - ε₁ ≤ ‖u‖ < 1, ‖w‖ ≤ 1`,
`sgn * (1 - ‖fst (H z)‖²) > 0` and `‖snd (H z)‖ ≤ 3 / 2`. -/
lemma v5c_collar_norm_sign_of_radial_deriv {W : Set Euc4} {H : Euc4 → Euc4}
    (hW_open : IsOpen W) (hAtt_sub : v5cAttachingEuc4 ⊆ W)
    (hH_cd : ContDiffOn ℝ ∞ H W) (hH_id : ∀ z ∈ v5cAttachingEuc4, H z = z)
    {sgn : ℝ}
    (hpos : ∀ z ∈ v5cAttachingEuc4,
      0 < sgn * inner ℝ (euc4FstCLM z) (euc4FstCLM (fderiv ℝ H z (euc2ProdToEuc4 (euc4FstCLM z, 0))))) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 4 ∧
      ∀ z : Euc4, 1 - ε₁ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
        z ∈ W ∧ 0 < sgn * (1 - ‖euc4FstCLM (H z)‖ ^ 2) ∧ ‖euc4SndCLM (H z)‖ ≤ 3 / 2 := by
  let pt : Euc4 × ℝ → Euc4 := fun q => q.1 - q.2 • euc2ProdToEuc4 (euc4FstCLM q.1, (0 : Euc 2))
  have hpt_cont : Continuous pt :=
    continuous_fst.sub (continuous_snd.smul
      (contDiff_euc2ProdToEuc4.continuous.comp ((euc4FstCLM.continuous.comp continuous_fst).prodMk continuous_const)))
  let D : Euc4 × ℝ → ℝ := fun q =>
    2 * sgn * inner ℝ (euc4FstCLM (H (pt q)))
      (euc4FstCLM (fderiv ℝ H (pt q) (euc2ProdToEuc4 (euc4FstCLM q.1, (0 : Euc 2)))))
  let U : Set (Euc4 × ℝ) := {q | pt q ∈ W ∧ 0 < D q ∧ ‖euc4SndCLM (H (pt q))‖ < 3 / 2}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqW, hqD, hqS⟩
    have hptW : pt ⁻¹' W ∈ 𝓝 q := (hW_open.preimage hpt_cont).mem_nhds hqW
    have hH_cont : ContinuousAt (fun x => H (pt x)) q :=
      (hH_cd.contDiffAt (hW_open.mem_nhds hqW)).continuousAt.comp hpt_cont.continuousAt
    have hfd_cont : ContinuousAt (fun x => fderiv ℝ H (pt x)) q :=
      ((hH_cd.contDiffAt (hW_open.mem_nhds hqW)).continuousAt_fderiv (by simp)).comp hpt_cont.continuousAt
    have hvec_cont : ContinuousAt (fun x : Euc4 × ℝ => euc2ProdToEuc4 (euc4FstCLM x.1, (0 : Euc 2))) q :=
      (contDiff_euc2ProdToEuc4.continuous.comp ((euc4FstCLM.continuous.comp continuous_fst).prodMk continuous_const)).continuousAt
    have hD_cont : ContinuousAt D q :=
      continuousAt_const.mul ((euc4FstCLM.continuous.continuousAt.comp hH_cont).inner
        (euc4FstCLM.continuous.continuousAt.comp (hfd_cont.clm_apply hvec_cont)))
    have hS_cont : ContinuousAt (fun x => ‖euc4SndCLM (H (pt x))‖) q :=
      (euc4SndCLM.continuous.norm.continuousAt).comp hH_cont
    filter_upwards [hptW, hD_cont.eventually (Ioi_mem_nhds hqD), hS_cont.eventually (Iio_mem_nhds hqS)] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  have hprod_sub : v5cAttachingEuc4 ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨z, τ⟩ ⟨hz, hτ⟩
    dsimp only at hz hτ; rw [mem_singleton_iff.mp hτ]
    have hpt0 : pt (z, 0) = z := by dsimp only [pt]; simp
    refine ⟨by rw [hpt0]; exact hAtt_sub hz, ?_, ?_⟩
    · dsimp only [D]; rw [hpt0, hH_id z hz]; linarith [hpos z hz]
    · rw [hpt0, hH_id z hz]; linarith [hz.2]
  obtain ⟨V, T, _, hTo, hsubV, hsubT, hVT⟩ :=
    generalized_tube_lemma v5cAttachingEuc4_isCompact isCompact_singleton hU_open hprod_sub
  obtain ⟨ρ, hρ0, hball⟩ := Metric.isOpen_iff.mp hTo 0 (hsubT rfl)
  let ε₁ : ℝ := min (ρ / 2) (1 / 8)
  have hε₁0 : 0 < ε₁ := lt_min (half_pos hρ0) (by norm_num)
  have hε₁4 : ε₁ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨ε₁, hε₁0, hε₁4, fun z hlo hlt hw => ?_⟩
  let r := ‖euc4FstCLM z‖
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  let zp : Euc4 := euc2ProdToEuc4 (r⁻¹ • euc4FstCLM z, euc4SndCLM z)
  have hzp_att : zp ∈ v5cAttachingEuc4 :=
    ⟨by rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne'],
     by rw [euc4SndCLM_euc2ProdToEuc4]; exact hw⟩
  let t : ℝ := 1 - r
  have ht_pos : 0 < t := by dsimp only [t, r]; linarith
  have ht_le : t ≤ ε₁ := by dsimp only [t, r]; linarith
  have hpt_t : pt (zp, t) = z := by
    dsimp only [pt, zp, t, r]
    rw [euc4FstCLM_euc2ProdToEuc4, ← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change euc2ProdToEuc4CLM (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, euc4SndCLM z) -
        (1 - ‖euc4FstCLM z‖) • euc2ProdToEuc4CLM (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, 0) =
      euc2ProdToEuc4CLM (euc4FstCLM z, euc4SndCLM z)
    rw [← map_smul euc2ProdToEuc4CLM, ← map_sub euc2ProdToEuc4CLM]
    apply congrArg euc2ProdToEuc4CLM
    refine Prod.ext ?_ (by simp)
    dsimp only [Prod.fst_sub, Prod.smul_fst]
    have hcalc : ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z - (1 - ‖euc4FstCLM z‖) • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) =
        (‖euc4FstCLM z‖ * ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z := by
      rw [smul_smul, ← sub_smul]; congr 1; ring
    rw [hcalc, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hmemU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (zp, τ) ∈ U := fun τ ⟨hτ0, hτt⟩ =>
    hVT ⟨hsubV hzp_att, hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ0]; linarith [min_le_left (ρ / 2) (1 / 8)])⟩
  have hztU := hmemU t ⟨ht_pos.le, le_rfl⟩
  refine ⟨hpt_t ▸ hztU.1, ?_, (hpt_t ▸ hztU.2.2).le⟩
  let φ : ℝ → ℝ := fun τ => sgn * (1 - ‖euc4FstCLM (H (pt (zp, τ)))‖ ^ 2)
  have hφ_hd : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt φ (D (zp, τ)) τ := by
    intro τ hτ
    have hpt_hd : HasDerivAt (fun x : ℝ => pt (zp, x)) (-euc2ProdToEuc4 (euc4FstCLM zp, (0 : Euc 2))) τ := by
      have h1 := (hasDerivAt_const τ zp).fun_sub ((hasDerivAt_id' τ).smul_const (euc2ProdToEuc4 (euc4FstCLM zp, (0 : Euc 2))))
      simpa [pt] using h1
    have hH_fd := ((hH_cd.contDiffAt (hW_open.mem_nhds (hmemU τ hτ).1)).differentiableAt (by simp)).hasFDerivAt
    have hH_hd : HasDerivAt (fun x : ℝ => H (pt (zp, x)))
        (fderiv ℝ H (pt (zp, τ)) (-euc2ProdToEuc4 (euc4FstCLM zp, (0 : Euc 2)))) τ :=
      hH_fd.comp_hasDerivAt τ hpt_hd
    have hfst_hd : HasDerivAt (fun x : ℝ => euc4FstCLM (H (pt (zp, x))))
        (euc4FstCLM (fderiv ℝ H (pt (zp, τ)) (-euc2ProdToEuc4 (euc4FstCLM zp, (0 : Euc 2))))) τ :=
      euc4FstCLM.hasFDerivAt.comp_hasDerivAt τ hH_hd
    have hnsq_hd : HasDerivAt (fun x : ℝ => ‖euc4FstCLM (H (pt (zp, x)))‖ ^ 2)
        (-(2 * inner ℝ (euc4FstCLM (H (pt (zp, τ))))
          (euc4FstCLM (fderiv ℝ H (pt (zp, τ)) (euc2ProdToEuc4 (euc4FstCLM zp, (0 : Euc 2))))))) τ := by
      have hEq : (fun x : ℝ => ‖euc4FstCLM (H (pt (zp, x)))‖ ^ 2) =
          fun x => @inner ℝ (Euc 2) _ (euc4FstCLM (H (pt (zp, x)))) (euc4FstCLM (H (pt (zp, x)))) :=
        funext fun x => (real_inner_self_eq_norm_sq _).symm
      rw [hEq]
      have h1 := hfst_hd.inner ℝ hfst_hd
      have hval : inner ℝ (euc4FstCLM (H (pt (zp, τ)))) (euc4FstCLM (fderiv ℝ H (pt (zp, τ)) (-euc2ProdToEuc4 (euc4FstCLM zp, 0)))) +
          inner ℝ (euc4FstCLM (fderiv ℝ H (pt (zp, τ)) (-euc2ProdToEuc4 (euc4FstCLM zp, 0)))) (euc4FstCLM (H (pt (zp, τ)))) =
          -(2 * inner ℝ (euc4FstCLM (H (pt (zp, τ)))) (euc4FstCLM (fderiv ℝ H (pt (zp, τ)) (euc2ProdToEuc4 (euc4FstCLM zp, 0))))) := by
        rw [map_neg, map_neg, inner_neg_right, inner_neg_left,
          real_inner_comm (euc4FstCLM (fderiv ℝ H (pt (zp, τ)) (euc2ProdToEuc4 (euc4FstCLM zp, 0))))]; ring
      rwa [hval] at h1
    have hφ' := ((hasDerivAt_const τ (1 : ℝ)).fun_sub hnsq_hd).const_mul sgn
    have hval : sgn * (0 - -(2 * inner ℝ (euc4FstCLM (H (pt (zp, τ))))
        (euc4FstCLM (fderiv ℝ H (pt (zp, τ)) (euc2ProdToEuc4 (euc4FstCLM zp, 0)))))) = D (zp, τ) := by
      dsimp only [D]; ring
    rwa [hval] at hφ'
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := fun τ hτ => (hφ_hd τ hτ).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ (fun τ => D (zp, τ)) ht_pos hφ_cont
    fun τ hτ => hφ_hd τ (Ioo_subset_Icc_self hτ)
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    have hpt0 : pt (zp, 0) = zp := by dsimp only [pt]; simp
    rw [hpt0, hH_id zp hzp_att, hzp_att.1]; ring
  have hDξ_pos : 0 < D (zp, ξ) := (hmemU ξ (Ioo_subset_Icc_self hξ_mem)).2.1
  have hφt_pos : 0 < φ t := by
    rw [hφ0, sub_zero, sub_zero] at hξ_eq
    have h1 : φ t = D (zp, ξ) * t := by rw [hξ_eq, div_mul_cancel₀ _ ht_pos.ne']
    rw [h1]; exact mul_pos hDξ_pos ht_pos
  simpa only [φ, hpt_t] using hφt_pos

/-- **Shared Outward A-Cap Finishing Engine (`v5c_outward_capA_finish_from_collar`)**:
Given ANY intermediate A-cap `C_mid : SmoothCap4D b_A` that is strictly outward on `{r₁ ≤ ‖p.1‖ < 1}`
and avoids `clifford k .torus` on its core as well as `torusPuncture k` and `whitney k .core`,
performs radial reparameterization + normal thinning + manifold radial push-out + cap-diffeo splicing
to produce a genuine `SmoothCap4D b_A` clearing `D_thick k` AND ALL `swarmLiftParTorus k`! -/
theorem v5c_outward_capA_finish_from_collar
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z_fix : Set M}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hδ_disj : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2})
      (Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F'))
    (C_mid : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (v5cCapAIdx Qv k)))
    {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hMid_sub : Set.range C_mid.disc.framing ⊆
      Set.range (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.framing ∪
        (Qv.Q.cornerChart k).chart.scaledEmbed ''
          {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2})
    (hMid_punc : Disjoint (Set.range C_mid.disc.framing) (Set.range (Qv.Q.torusPuncture k).framing))
    (hMid_whit : Disjoint (Set.range C_mid.disc.framing) (Set.range (Qv.Q.S.whitney k).core))
    (hMid_core_tor : Disjoint (Set.range C_mid.disc.core) (Qv.Q.clifford k).torus)
    (hMid_out : ∀ p : StandardHandle, r₁ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      ∃ z ∈ Metric.ball (0 : Euc4) 2,
        SwarmV5Geom.cliffR0 ^ 2 < SwarmV5Geom.cliffRhoSq z ∧
        C_mid.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed z)
    (hMid_bdy : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 →
      ∃ z ∈ Metric.ball (0 : Euc4) 2,
        SwarmV5Geom.cliffR0 ^ 2 ≤ SwarmV5Geom.cliffRhoSq z ∧
        C_mid.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed z) :
    ∃ C_outA : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (v5cCapAIdx Qv k)),
      Set.range C_outA.disc.framing ⊆
        Set.range (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.framing ∪
          (Qv.Q.cornerChart k).chart.scaledEmbed ''
            {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2} ∧
      Disjoint (Set.range C_outA.disc.framing) (Set.range (Qv.Q.torusPuncture k).framing) ∧
      Disjoint (Set.range C_outA.disc.framing) (Set.range (Qv.Q.S.whitney k).core) ∧
      Disjoint (C_outA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening ∧
      (∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        Disjoint (C_outA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) := by
  let jA := v5cCapAIdx Qv k
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hInj4 := C.scaledEmbed_injOn hR4.le
  obtain ⟨C_rep, hrep_pt, hrep_sub, hrep_core_sub⟩ := v5c_smoothCap_radReparam C_mid hr₁0 hr₁1
  have hRep_half_tor : Disjoint (C_rep.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      (Qv.Q.clifford k).torus := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hT
    rw [Qv.Q.clifford_torus k] at hT; rcases hT with ⟨w, hwCT, hwEq⟩
    obtain ⟨u', hEq, hOpen, hge⟩ := hrep_pt p
    rw [hEq] at hwEq
    have hz_ex : ∃ z ∈ Metric.ball (0 : Euc4) 2, SwarmV5Geom.cliffR0 ^ 2 ≤ SwarmV5Geom.cliffRhoSq z ∧
        C_mid.disc.framing (u', p.2) = C.scaledEmbed z := by
      by_cases hlt : ‖(u' : Euc 2)‖ < 1
      · obtain ⟨z, hz2, hgt, hzEq⟩ := hMid_out (u', p.2) (hge hp) hlt
        exact ⟨z, hz2, hgt.le, hzEq⟩
      · have h1 : ‖(u' : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u'.2) (not_lt.mp hlt)
        exact hMid_bdy (u', p.2) h1
    rcases hz_ex with ⟨z, hz2, hrho_ge, hzEq⟩
    rw [hzEq] at hwEq
    have hzw := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (SwarmV5Geom.v5geom_cliffordTorus_subset_ball2 hwCT)))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)) hwEq
    rw [← hzw, SwarmV5Geom.v5geom_cliffordTorus_rho0 hwCT] at hrho_ge
    nlinarith [SwarmV5Geom.cliffR0_pos]
  obtain ⟨C_thin, hthin_half, hthin_tor, hthin_sub, _, _⟩ :=
    C_rep.exists_thinHalfCollar_avoids_closed_v5 (SwarmV5Geom.v5geom_isClosed_clifford_torus Qv k)
      hRep_half_tor (hMid_core_tor.mono_left hrep_core_sub)
  -- Compactness margin `δ₁ ∈ (0, δ]` so `C_thin` on `{1/2 ≤ ‖p.1‖ ≤ 3/5}` stays outside `{cliffRhoSq ≤ (cliffR0 + δ₁)²}`!
  have hδ₁_ex : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧
      ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ 3 / 5 →
        C_thin.disc.framing p ∉ C.scaledEmbed '' {z : Euc4 | SwarmV5Geom.cliffRhoSq z ≤ (SwarmV5Geom.cliffR0 + δ₁) ^ 2} := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let K_ann : Set M := C_thin.disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ 3 / 5}
    have hKann_cl : IsClosed K_ann :=
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact.image
        C_thin.disc.framing.continuous).isClosed
    let B : Set Euc4 := {z : Euc4 | SwarmV5Geom.cliffRhoSq z ≤ (SwarmV5Geom.cliffR0 + δ) ^ 2}
    have hB_sub2 : B ⊆ Metric.ball (0 : Euc4) 2 := fun z hz =>
      (SwarmV5Geom.cliffRhoSq_lt_bounds (by linarith [SwarmV5Geom.cliffR0_pos])
        (by linarith [SwarmV5Geom.cliffR0_lt_16]) hz).2.2.2.2
    have hB_cpt : IsCompact B :=
      (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
        (isClosed_le SwarmV5Geom.continuous_cliffRhoSq continuous_const)
        fun z hz => Metric.ball_subset_closedBall (hB_sub2 hz)
    have hCB_cont : ContinuousOn C.scaledEmbed B :=
      (OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.mono
        fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hB_sub2 hz)
    let S : Set Euc4 := {z : Euc4 | z ∈ B ∧ C.scaledEmbed z ∈ K_ann}
    have hS_cpt : IsCompact S :=
      hB_cpt.of_isClosed_subset (hCB_cont.preimage_isClosed_of_isClosed hB_cpt.isClosed hKann_cl) fun _ hz => hz.1
    by_cases hne : S.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hS_cpt.exists_isMinOn hne SwarmV5Geom.continuous_cliffRhoSq.continuousOn
      have hz₀_gt : SwarmV5Geom.cliffR0 ^ 2 < SwarmV5Geom.cliffRhoSq z₀ := by
        rcases hz₀.2 with ⟨p, ⟨hp1, hp2⟩, hpEq⟩
        rw [hthin_half p hp1] at hpEq
        obtain ⟨u', hEq, hOpen, hge⟩ := hrep_pt p
        rw [hEq] at hpEq
        have hu_lt : ‖(u' : Euc 2)‖ < 1 := mem_ball_zero_iff.mp (hOpen (mem_ball_zero_iff.mpr (by linarith)))
        obtain ⟨z, hz2, hgt, hzEq⟩ := hMid_out (u', p.2) (hge hp1) hu_lt
        rw [hzEq] at hpEq
        have hzz₀ := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hB_sub2 hz₀.1))) hpEq
        exact hzz₀ ▸ hgt
      have hrt_gt : SwarmV5Geom.cliffR0 < Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) := by
        have h1 : SwarmV5Geom.cliffR0 ^ 2 < Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) ^ 2 := by
          rw [Real.sq_sqrt (SwarmV5Geom.cliffRhoSq_nonneg z₀)]; exact hz₀_gt
        nlinarith [SwarmV5Geom.cliffR0_pos, Real.sqrt_nonneg (SwarmV5Geom.cliffRhoSq z₀)]
      let δ₁ : ℝ := min δ ((Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) - SwarmV5Geom.cliffR0) / 2)
      have hδ₁0 : 0 < δ₁ := lt_min hδ0 (by linarith)
      have hδ₁_le' : δ₁ ≤ δ := min_le_left _ _
      have hsq_le' : (SwarmV5Geom.cliffR0 + δ₁) ^ 2 ≤ (SwarmV5Geom.cliffR0 + δ) ^ 2 := by
        nlinarith only [SwarmV5Geom.cliffR0_pos, hδ₁0, hδ₁_le']
      refine ⟨δ₁, hδ₁0, hδ₁_le', fun p hp1 hp2 ⟨z, hz_rho, hzEq⟩ => ?_⟩
      have hzB : z ∈ B := show SwarmV5Geom.cliffRhoSq z ≤ (SwarmV5Geom.cliffR0 + δ) ^ 2 from
        le_trans hz_rho hsq_le'
      have hle : SwarmV5Geom.cliffRhoSq z₀ ≤ SwarmV5Geom.cliffRhoSq z := hmin ⟨hzB, ⟨p, ⟨hp1, hp2⟩, hzEq.symm⟩⟩
      have hlt : SwarmV5Geom.cliffR0 + δ₁ < Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) := by
        linarith [min_le_right δ ((Real.sqrt (SwarmV5Geom.cliffRhoSq z₀) - SwarmV5Geom.cliffR0) / 2)]
      have hlt_sq : (SwarmV5Geom.cliffR0 + δ₁) ^ 2 < SwarmV5Geom.cliffRhoSq z₀ := by
        have h := mul_self_lt_mul_self (by linarith [SwarmV5Geom.cliffR0_pos]) hlt
        rwa [← sq, ← sq, Real.sq_sqrt (SwarmV5Geom.cliffRhoSq_nonneg z₀)] at h
      have hz_rho' : SwarmV5Geom.cliffRhoSq z ≤ (SwarmV5Geom.cliffR0 + δ₁) ^ 2 := hz_rho
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨δ, hδ0, le_rfl, fun p hp1 hp2 ⟨z, hz_rho, hzEq⟩ => ?_⟩
      have : z ∈ S := ⟨hz_rho, ⟨p, ⟨hp1, hp2⟩, hzEq.symm⟩⟩
      rw [hne] at this; exact this
  obtain ⟨δ₁, hδ₁0, hδ₁_le, hStrip⟩ := hδ₁_ex
  have hδ₁16 : δ₁ ≤ 1 / 16 := hδ₁_le.trans hδ16
  let X_in : Set M := C_thin.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2}
  have hXin_cpt : IsCompact X_in := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    exact (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
      C_thin.disc.framing.continuous
  have hThin_sub_mid : Set.range C_thin.disc.framing ⊆ Set.range C_mid.disc.framing := hthin_sub.trans hrep_sub
  obtain ⟨Φ, hΦ_supp, _, hΦ_punc, hΦ_whit, _, hΦ_body, hΦ_par⟩ :=
    SwarmV5Geom.exists_v5geom_clifford_radial_pushOut_manifold Qv hLift k hXin_cpt
      (hthin_tor.mono_left (Set.image_subset_range _ _))
      (hMid_punc.mono_left ((Set.image_subset_range _ _).trans hThin_sub_mid))
      (hMid_whit.mono_left ((Set.image_subset_range _ _).trans hThin_sub_mid))
      hδ₁0 hδ₁16
  let F_cl : Set M := C.scaledEmbed '' {w : Euc4 | SwarmV5Geom.cliffRhoSq w ≤ (SwarmV5Geom.cliffR0 + δ₁) ^ 2}
  have hFcl_sub2 : {w : Euc4 | SwarmV5Geom.cliffRhoSq w ≤ (SwarmV5Geom.cliffR0 + δ₁) ^ 2} ⊆ Metric.ball (0 : Euc4) 2 :=
    fun w hw => (SwarmV5Geom.cliffRhoSq_lt_bounds (by linarith [SwarmV5Geom.cliffR0_pos])
      (by linarith [SwarmV5Geom.cliffR0_lt_16]) hw).2.2.2.2
  have hFcl_cl : IsClosed F_cl :=
    (((isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      (isClosed_le SwarmV5Geom.continuous_cliffRhoSq continuous_const)
      fun w hw => Metric.ball_subset_closedBall (hFcl_sub2 hw)).image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.mono
          fun w hw => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hFcl_sub2 hw))).isClosed
  have hsq_le_δ : (SwarmV5Geom.cliffR0 + δ₁) ^ 2 ≤ (SwarmV5Geom.cliffR0 + δ) ^ 2 := by
    nlinarith only [SwarmV5Geom.cliffR0_pos, hδ₁0, hδ₁_le]
  have hΦ_supp_δ : ∀ x ∉ C.scaledEmbed '' {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2},
      Φ x = x := fun x hx => hΦ_supp x fun ⟨z, hz, hzEq⟩ =>
    hx ⟨z, show SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2 from lt_of_lt_of_le hz hsq_le_δ, hzEq⟩
  have hΦ_fix_ZO : ∀ x ∈ Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F', Φ x = x := fun x hx =>
    hΦ_supp_δ x fun hmem => Set.disjoint_left.mp hδ_disj hmem hx
  have hK_in : Disjoint (Φ '' X_in) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨p, _, rfl⟩, rfl⟩ hK
    have hfix : Φ (C_thin.disc.framing p) = C_thin.disc.framing p := Φ.injective (hΦ_fix_ZO _ (Or.inr hK))
    rw [hfix] at hK; exact Set.disjoint_left.mp C_thin.disc.disjoint_K ⟨p, rfl⟩ hK
  have hbA_sub : Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) jA).map ⊆
      (Qv.Q.transverseSurface k).body.thickening :=
    (Qv.Q.transverseSurface k).body.basisA_subset ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  obtain ⟨C_outA, hout_ge, hout_le⟩ := SwarmV5Geom.exists_v5geom_splice_cap_with_diffeo C_thin Φ hFcl_cl
    (fun x hx => hΦ_supp x fun ⟨w, hw, hwEq⟩ =>
      hx ⟨w, show SwarmV5Geom.cliffRhoSq w ≤ (SwarmV5Geom.cliffR0 + δ₁) ^ 2 from le_of_lt hw, hwEq⟩)
    hStrip hK_in (hΦ_body.mono_right hbA_sub)
  have hOut_open_body : Disjoint (C_outA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hD
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hout_le p hp] at hD; exact Set.disjoint_left.mp hΦ_body ⟨C_thin.disc.framing p, ⟨p, hp, rfl⟩, rfl⟩ hD
    · push Not at hp
      rw [hout_ge p hp.le, hthin_half p hp.le, hLift.body_thickening_eq k] at hD
      rcases hD with ⟨w, hwD, hwEq⟩
      obtain ⟨u', hEq, hOpen', hge⟩ := hrep_pt p
      rw [hEq] at hwEq
      obtain ⟨z, hz2, hgt, hzEq⟩ := hMid_out (u', p.2) (hge hp.le) (mem_ball_zero_iff.mp (hOpen' hpOpen))
      rw [hzEq] at hwEq
      have hEq' := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelStage_thickening_subset_ball2 hwD))) hwEq.symm
      have hle := SwarmV5Geom.swarmModelStage_thickening_cliffRhoSq_le hwD
      rw [← SwarmV5Geom.cliffR0_sq] at hle; rw [hEq'] at hgt; linarith
  refine ⟨C_outA, ?_, ?_, ?_, hOut_open_body, ?_⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hout_le p hp]
      by_cases hmem : C_thin.disc.framing p ∈ C.scaledEmbed '' {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2}
      · right
        by_contra hnot
        have hfix : Φ (C_thin.disc.framing p) = C_thin.disc.framing p := Φ.injective (hΦ_supp_δ _ hnot)
        rw [hfix] at hnot
        exact hnot hmem
      · rw [hΦ_supp_δ _ hmem]; exact hMid_sub (hThin_sub_mid ⟨p, rfl⟩)
    · push Not at hp; rw [hout_ge p hp.le]; exact hMid_sub (hThin_sub_mid ⟨p, rfl⟩)
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hP
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hout_le p hp] at hP
      have hfix : Φ (C_thin.disc.framing p) = C_thin.disc.framing p := Φ.injective (hΦ_punc _ hP)
      rw [hfix] at hP; exact Set.disjoint_left.mp hMid_punc (hThin_sub_mid ⟨p, rfl⟩) hP
    · push Not at hp; rw [hout_ge p hp.le] at hP; exact Set.disjoint_left.mp hMid_punc (hThin_sub_mid ⟨p, rfl⟩) hP
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hW
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hout_le p hp] at hW
      have hfix : Φ (C_thin.disc.framing p) = C_thin.disc.framing p := Φ.injective (hΦ_whit _ hW)
      rw [hfix] at hW; exact Set.disjoint_left.mp hMid_whit (hThin_sub_mid ⟨p, rfl⟩) hW
    · push Not at hp; rw [hout_ge p hp.le] at hW; exact Set.disjoint_left.mp hMid_whit (hThin_sub_mid ⟨p, rfl⟩) hW
  · intro sgn α ρ hα hρ0 hρ
    rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hP
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hout_le p hp] at hP; exact Set.disjoint_left.mp (hΦ_par sgn hα hρ0 hρ) ⟨C_thin.disc.framing p, ⟨p, hp, rfl⟩, rfl⟩ hP
    · push Not at hp
      rcases (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).subset_body_union_puncture hP with hB | hPu
      · exact Set.disjoint_left.mp hOut_open_body ⟨p, hpOpen, rfl⟩ hB
      · rw [hout_ge p hp.le] at hPu; exact Set.disjoint_left.mp hMid_punc (hThin_sub_mid ⟨p, rfl⟩) hPu

end OutwardCapAHelpers

#print axioms v5c_exists_pullback_capA_collar
#print axioms v5c_outward_capA_finish_from_collar

end SwarmV5Close

end Poincare4DModern.Core
