/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwFinal_InstC_01A`: Delayed-`r_exp` Donor Width-and-Expand Collar (`#521` Catch #3)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01A_DelayedExpandDonor4D`)

Exports `swFinalInstC01_donor_delayed_expand_annulus`: for any caller-chosen `r_exp ∈ (r_1, 1/4)`
and `d_thin ∈ (0, 1]`, builds a regular donor annulus staying in `{r_1 ≤ ‖q‖ ≤ r_exp, ‖v‖ < d_thin}`
before expanding smoothly to `‖v‖ ≤ 1` only on `[r_exp, 1/4]`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private swP1MidJ_02D1_radMap_fderiv_bij swP1MidJ_02D1_normReparam_fderiv_zero from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D1_ParamIdCollarAndDonorExpand4D
open private swP1MidJ_02D2_fst_mk swP1MidJ_02D2_snd_mk from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D
open private swP1MidJ_02D_donor_chord_props from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D

section SwFinalInstC01A
local notation "mk4" => euc2ProdToEuc4
local notation "pr4" => euc4ToEuc2Prod
local notation "Ann" => cdx25B_annulus
local notation "OAnn" => cdx25B_openAnnulus
local notation "fst4" => euc4FstCLM
local notation "snd4" => euc4SndCLM

/-- **Delayed-`σFn` Donor Expansion Annulus (`swFinalInstC01_donor_delayed_expand_annulus`)**:
For any `r_exp ∈ (r_1, 1/4)` and `d_thin ∈ (0, 1]`, stays in `‖v‖ < d_thin` on `[r_1, r_exp]`
and expands smoothly to `‖v‖ ≤ 1` only on `[r_exp, 1/4]`. -/
theorem swFinalInstC01_donor_delayed_expand_annulus
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {l : Qv.Q.S.κ} {α w_don : ℝ} {hα : |α| ≤ 1 / 16} {hw0 : 0 < w_don} {hw32 : w_don ≤ 1 / 32}
    (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα hw0 hw32)
    (T_ref : SwarmV5.SwarmLiftedParallelTorus Qv l false α (1 / 32) hα (by norm_num) le_rfl)
    {r_1 r_exp d_thin : ℝ} (hr1_pos : 0 < r_1) (hr1_lt8 : r_1 < 1 / 8)
    (hr1_lt_exp : r_1 < r_exp) (hrexp_lt : r_exp < 1 / 4)
    (hd0 : 0 < d_thin) (_hd1 : d_thin ≤ 1) (b_q b_w : Bool) :
    let H_ref := (T_ref.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    let H_don := (T_don.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ 4 * w_don ∧
      ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
        ∃ A : Cdx25B2RegularAnnulus M,
          (∀ q : attachingRegion,
            A.F (handleToEuc4 q.1) =
              H_ref (mk4 (r_1 • tgReflX2D b_q q.1.1.1, ρ_w • tgReflX2D b_w q.1.2.1))) ∧
          (∀ q : attachingRegion,
            A.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_don (mk4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, tgReflX2D b_w q.1.2.1))) ∧
          A.F '' Ann ⊆
            H_don '' {z : Euc4 | r_1 ≤ ‖(pr4 z).1‖ ∧ ‖(pr4 z).1‖ ≤ r_exp ∧
              ‖(pr4 z).2‖ < d_thin} ∪
            H_don '' {z : Euc4 | r_exp ≤ ‖(pr4 z).1‖ ∧ ‖(pr4 z).1‖ ≤ 1 / 4 ∧
              ‖(pr4 z).2‖ ≤ 1} ∧
          A.F '' OAnn ⊆
            H_don '' {z : Euc4 | r_1 ≤ ‖(pr4 z).1‖ ∧ ‖(pr4 z).1‖ < 1 / 4 ∧
              ‖(pr4 z).2‖ ≤ 1} ∧
          A.F '' Ann ⊆ T_don.torusMap '' swarmFullThickTorus4D ∧
          Disjoint (A.F '' OAnn)
            ((T_don.torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) := by
  intro H_ref H_don
  have hr1_lt : r_1 < 1 / 4 := by linarith
  let ψ := swP1MidJ_normReparam w_don
  have hψ_cd : ContDiffOn ℝ ∞ ψ (ball (0 : Euc 2) (8 * w_don)) := swP1MidJ_normReparam_contDiffOn hw0 hw32
  obtain ⟨δ_ψ, hδψ0, hδψ_close⟩ := continuousAt_iff.mp
    ((hψ_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨δ_th, hδth0, hδth_bd⟩ := continuousAt_iff.mp
    (hψ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).continuousAt d_thin hd0
  let ρ_max : ℝ := min (min (δ_ψ / 2) (4 * w_don)) (min (1 / 2) (δ_th / 2))
  refine ⟨ρ_max, lt_min (lt_min (half_pos hδψ0) (by positivity)) (lt_min (by norm_num) (half_pos hδth0)),
    (min_le_left _ _).trans (min_le_right _ _), fun {ρ_w} hρ0 hρle => ?_⟩
  have hρ_lt1 : ρ_w < 1 := ((hρle.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hρ_4w : ρ_w ≤ 4 * w_don := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_δ : 2 * ρ_w ≤ δ_ψ := by linarith [hρle.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hρ_th : ρ_w < δ_th := ((hρle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt (half_lt_self hδth0)
  let L_w : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ ψ 0
  have hLw_eq := swP1MidJ_02D1_normReparam_fderiv_zero hw0
  have hlam_ge1 : (1 : ℝ) ≤ 1 / (32 * w_don) := (one_le_div (by positivity)).mpr (by linarith)
  have hLw_lower : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Euc 2,
      ((1 - t) * ρ_w + t) * ‖v‖ ≤ ‖((1 - t) * ρ_w) • L_w v + t • v‖ := fun t ht v => by
    have h1t : 0 ≤ (1 - t) * ρ_w := mul_nonneg (by linarith [ht.2]) hρ0.le
    have ha : 0 ≤ (1 - t) * ρ_w + t := by linarith [ht.1]
    have hb : (1 - t) * ρ_w + t ≤ (1 - t) * ρ_w * (1 / (32 * w_don)) + t := by nlinarith only [h1t, hlam_ge1]
    have hsq : ‖((1 - t) * ρ_w) • L_w v + t • v‖ ^ 2 =
        (((1 - t) * ρ_w + t) * v 0) ^ 2 + (((1 - t) * ρ_w * (1 / (32 * w_don)) + t) * v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        show (L_w v) 0 = v 0 by dsimp only [L_w]; rw [hLw_eq]; rfl,
        show (L_w v) 1 = (1 / (32 * w_don)) * v 1 by dsimp only [L_w]; rw [hLw_eq]; rfl,
        Real.norm_eq_abs, sq_abs]; ring
    have hvsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hsq_ab : ((1 - t) * ρ_w + t) ^ 2 ≤ ((1 - t) * ρ_w * (1 / (32 * w_don)) + t) ^ 2 := by
      nlinarith only [ha, hb]
    have hge : (((1 - t) * ρ_w + t) * ‖v‖) ^ 2 ≤ ‖((1 - t) * ρ_w) • L_w v + t • v‖ ^ 2 := by
      rw [mul_pow, hvsq, hsq, mul_pow, mul_pow]; nlinarith only [hsq_ab, sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith only [hge, ha, norm_nonneg v, norm_nonneg (((1 - t) * ρ_w) • L_w v + t • v)]
  let rFn : ℝ → ℝ := fun s => r_1 + (1 / 4 - r_1) * (2 * (s - 1))
  let s_exp : ℝ := 1 + (r_exp - r_1) / (2 * (1 / 4 - r_1))
  have hs_exp_gt1 : 1 < s_exp := by dsimp only [s_exp]; linarith [div_pos (sub_pos.mpr hr1_lt_exp) (show 0 < 2 * (1 / 4 - r_1) by linarith)]
  have hs_exp_lt32 : s_exp < 3 / 2 := by
    dsimp only [s_exp]; have h1 : (r_exp - r_1) / (2 * (1 / 4 - r_1)) < 1 / 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hrFn_exp : rFn s_exp = r_exp := by
    dsimp only [rFn, s_exp]; rw [add_sub_cancel_left]
    have h2 : (1 / 4 - r_1) * (2 * ((r_exp - r_1) / (2 * (1 / 4 - r_1)))) =
        (2 * (1 / 4 - r_1)) * ((r_exp - r_1) / (2 * (1 / 4 - r_1))) := by ring
    rw [h2, mul_div_cancel₀ _ (by linarith : (2 * (1 / 4 - r_1)) ≠ 0)]; ring
  let σFn : ℝ → ℝ := fun s => Real.smoothTransition ((s - s_exp) / (3 / 2 - s_exp))
  let g_hom : ℝ → Euc 2 → Euc 2 := fun t x => (1 - t) • ψ (ρ_w • x) + t • x
  have hball_8w : ∀ u ∈ ball (0 : Euc 2) (3 / 2), ρ_w • u ∈ ball (0 : Euc 2) (8 * w_don) := fun u hu => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_ball_zero_iff.mp hu, hρ0, hρ_4w, hw0]
  have hgt_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : Euc 2) (3 / 2),
      ∀ y ∈ ball (0 : Euc 2) (3 / 2), (ρ_w / 2) * ‖x - y‖ ≤ ‖g_hom t x - g_hom t y‖ := fun t ht x hx y hy => by
    let err : Euc 2 → Euc 2 := fun u => ψ (ρ_w • u) - ρ_w • L_w u
    have herr_mv : ‖err x - err y‖ ≤ (ρ_w / 2) * ‖x - y‖ :=
      (convex_ball (0 : Euc 2) (3 / 2)).norm_image_sub_le_of_norm_fderiv_le (f := err) (C := ρ_w / 2)
        (fun u hu => ((hψ_cd.contDiffAt (isOpen_ball.mem_nhds (hball_8w u hu))).differentiableAt (by simp)).comp u
          (differentiableAt_id.const_smul ρ_w) |>.sub (L_w.differentiableAt.const_smul ρ_w))
        (fun u hu => by
          have hd := (hψ_cd.contDiffAt (isOpen_ball.mem_nhds (hball_8w u hu))).differentiableAt (by simp)
          have hsc : HasFDerivAt (fun v : Euc 2 => ρ_w • v) (ρ_w • ContinuousLinearMap.id ℝ (Euc 2)) u :=
            (hasFDerivAt_id u).const_smul ρ_w
          have hfd : HasFDerivAt err (ρ_w • (fderiv ℝ ψ (ρ_w • u) - L_w)) u :=
            ((hd.hasFDerivAt.comp u hsc).sub (L_w.hasFDerivAt.const_smul ρ_w)).congr_fderiv
              (ContinuousLinearMap.ext fun v => by simp [smul_sub])
          rw [hfd.fderiv, norm_smul, Real.norm_of_nonneg hρ0.le]
          have hcl : ‖fderiv ℝ ψ (ρ_w • u) - L_w‖ < 1 / 2 := by
            have hu' : ‖u‖ < 3 / 2 := mem_ball_zero_iff.mp hu
            have h0 := @hδψ_close (ρ_w • u) (by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith only [hu', hρ0, hρ_δ])
            dsimp only [L_w]; rwa [dist_eq_norm] at h0
          nlinarith only [hcl, hρ0]) hy hx
    have hsplit : g_hom t x - g_hom t y = (((1 - t) * ρ_w) • L_w (x - y) + t • (x - y)) + (1 - t) • (err x - err y) := by
      simp only [g_hom, err, map_sub, smul_sub, smul_smul]; abel
    rw [hsplit]
    have h1 := hLw_lower t ht (x - y)
    have h2 : ‖(1 - t) • (err x - err y)‖ ≤ (1 - t) * (ρ_w / 2) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      calc (1 - t) * ‖err x - err y‖ ≤ (1 - t) * ((ρ_w / 2) * ‖x - y‖) := mul_le_mul_of_nonneg_left herr_mv (by linarith [ht.2])
        _ = (1 - t) * (ρ_w / 2) * ‖x - y‖ := by ring
    have htri := norm_sub_norm_le (((1 - t) * ρ_w) • L_w (x - y) + t • (x - y)) (-((1 - t) • (err x - err y)))
    rw [sub_neg_eq_add, norm_neg] at htri
    nlinarith [h1, h2, htri, mul_le_mul_of_nonneg_right (show ρ_w / 2 ≤ ((1 - t) * ρ_w + t) - (1 - t) * (ρ_w / 2) by
      nlinarith only [ht.1, ht.2, hρ0, hρ_lt1]) (norm_nonneg (x - y))]
  have hgt_bij : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : Euc 2) (3 / 2),
      Bijective (fderiv ℝ (g_hom t) x) := fun t ht x hx => by
    have hdψ := (hψ_cd.contDiffAt (isOpen_ball.mem_nhds (hball_8w x hx))).differentiableAt (by simp)
    have hfd : fderiv ℝ (g_hom t) x = ((1 - t) * ρ_w) • fderiv ℝ ψ (ρ_w • x) + t • ContinuousLinearMap.id ℝ (Euc 2) := by
      have hsc : HasFDerivAt (fun v : Euc 2 => ρ_w • v) (ρ_w • ContinuousLinearMap.id ℝ (Euc 2)) x :=
        (hasFDerivAt_id x).const_smul ρ_w
      have h1 := ((hdψ.hasFDerivAt.comp x hsc).const_smul (1 - t)).add ((hasFDerivAt_id x).const_smul t)
      exact (h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_smul])).fderiv
    have hinj : Injective (fderiv ℝ (g_hom t) x) := by
      rw [injective_iff_map_eq_zero]; intro v hv; rw [hfd] at hv
      have hcl : ‖fderiv ℝ ψ (ρ_w • x) - L_w‖ < 1 / 2 := by
        have hx' : ‖x‖ < 3 / 2 := mem_ball_zero_iff.mp hx
        have h0 := @hδψ_close (ρ_w • x) (by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith only [hx', hρ0, hρ_δ])
        dsimp only [L_w]; rwa [dist_eq_norm] at h0
      have h1 := hLw_lower t ht v
      have h2 : ‖((1 - t) * ρ_w) • (fderiv ℝ ψ (ρ_w • x) - L_w) v‖ ≤ (1 - t) * (ρ_w / 2) * ‖v‖ := by
        have h1t : 0 ≤ (1 - t) * ρ_w := mul_nonneg (by linarith [ht.2]) hρ0.le
        rw [norm_smul, Real.norm_of_nonneg h1t]
        calc (1 - t) * ρ_w * ‖(fderiv ℝ ψ (ρ_w • x) - L_w) v‖
            ≤ (1 - t) * ρ_w * ((1 / 2 : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left
              (((fderiv ℝ ψ (ρ_w • x) - L_w).le_opNorm v).trans (mul_le_mul_of_nonneg_right hcl.le (norm_nonneg v))) h1t
          _ = (1 - t) * (ρ_w / 2) * ‖v‖ := by ring
      have hsplit : (((1 - t) * ρ_w) • fderiv ℝ ψ (ρ_w • x) + t • ContinuousLinearMap.id ℝ (Euc 2)) v =
          (((1 - t) * ρ_w) • L_w v + t • v) + ((1 - t) * ρ_w) • (fderiv ℝ ψ (ρ_w • x) - L_w) v := by simp [smul_sub]; abel
      rw [hsplit] at hv
      have htri := norm_sub_norm_le (((1 - t) * ρ_w) • L_w v + t • v) (-(((1 - t) * ρ_w) • (fderiv ℝ ψ (ρ_w • x) - L_w) v))
      rw [sub_neg_eq_add, hv, norm_zero, norm_neg] at htri
      have hmul := mul_le_mul_of_nonneg_right (show ρ_w / 2 ≤ ((1 - t) * ρ_w + t) - (1 - t) * (ρ_w / 2) by
        nlinarith only [ht.1, ht.2, hρ0, hρ_lt1]) (norm_nonneg v)
      exact norm_le_zero_iff.mp (by nlinarith only [h1, h2, htri, hmul, hρ0, norm_nonneg v])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let U_e : Set Euc4 := {z : Euc4 | 3 / 4 < ‖fst4 z‖ ∧ ‖fst4 z‖ < 7 / 4 ∧
    0 < rFn ‖fst4 z‖ ∧ ‖snd4 z‖ < 3 / 2}
  have hUe_open : IsOpen U_e :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : Euc4 => rFn ‖fst4 z‖)).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  let F_e : Euc4 → Euc4 := fun z =>
    mk4 ((rFn ‖fst4 z‖ / ‖fst4 z‖) • tgReflX2D b_q (fst4 z),
      g_hom (σFn ‖fst4 z‖) (tgReflX2D b_w (snd4 z)))
  have hFe_cd : ContDiffOn ℝ ∞ F_e U_e := fun z hz => by
    have hne : fst4 z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have hn_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖fst4 w‖) z :=
      (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
    have hrFn_cd : ContDiff ℝ ∞ rFn := contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hr_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => rFn ‖fst4 w‖ / ‖fst4 w‖) z :=
      (hrFn_cd.contDiffAt.comp z hn_cd).div hn_cd (norm_ne_zero_iff.mpr hne)
    have hσ_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => σFn ‖fst4 w‖) z :=
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt.comp z hn_cd
    have hξ_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => tgReflX2D b_w (snd4 w)) z :=
      ((tgReflX2D b_w).contDiff.comp euc4SndCLM.contDiff).contDiffAt (x := z)
    have hψ_at : ContDiffAt ℝ ∞ (fun w : Euc4 => ψ (ρ_w • tgReflX2D b_w (snd4 w))) z :=
      ContDiffAt.comp (g := ψ) z (hψ_cd.contDiffAt (isOpen_ball.mem_nhds (hball_8w _ (by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact hz.2.2.2)))) (hξ_cd.const_smul ρ_w)
    have h1 : ContDiffAt ℝ ∞ (fun w : Euc4 => (rFn ‖fst4 w‖ / ‖fst4 w‖) • tgReflX2D b_q (fst4 w)) z :=
      hr_cd.smul ((tgReflX2D b_q).contDiff.comp euc4FstCLM.contDiff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun w : Euc4 => g_hom (σFn ‖fst4 w‖) (tgReflX2D b_w (snd4 w))) z :=
      (((contDiffAt_const (c := (1 : ℝ))).sub hσ_cd).smul hψ_at).add (hσ_cd.smul hξ_cd)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (h1.prodMk h2)).contDiffWithinAt
  have hFe_inj : InjOn F_e U_e := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hp := congrArg pr4 hEq; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have h1 := congrArg Prod.fst hp; dsimp only at h1
    have hn_r : ∀ z ∈ U_e, ‖(rFn ‖fst4 z‖ / ‖fst4 z‖) • tgReflX2D b_q (fst4 z)‖ = rFn ‖fst4 z‖ := fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hz.2.2.1.le (norm_nonneg _)), tgReflX2D_norm, div_mul_cancel₀ _ (by linarith [hz.1])]
    have hn_eq : ‖fst4 z₁‖ = ‖fst4 z₂‖ := by
      have : rFn ‖fst4 z₁‖ = rFn ‖fst4 z₂‖ := by rw [← hn_r z₁ hz₁, ← hn_r z₂ hz₂, h1]
      dsimp only [rFn] at this; nlinarith only [this, hr1_lt]
    rw [hn_eq] at h1
    have hfst : fst4 z₁ = fst4 z₂ := by
      have := congrArg (tgReflX2D b_q) (smul_right_injective (Euc 2) (div_ne_zero hz₂.2.2.1.ne' (by linarith [hz₂.1])) h1)
      rwa [tgReflX2D_invol, tgReflX2D_invol] at this
    have h2 := congrArg Prod.snd hp; dsimp only at h2; rw [hn_eq] at h2
    have hlip := hgt_lip (σFn ‖fst4 z₂‖)
      (show σFn ‖fst4 z₂‖ ∈ Icc (0 : ℝ) 1 from ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (tgReflX2D b_w (snd4 z₁)) (by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact hz₁.2.2.2)
      (tgReflX2D b_w (snd4 z₂)) (by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact hz₂.2.2.2)
    rw [h2, sub_self, norm_zero] at hlip
    have hsnd : snd4 z₁ = snd4 z₂ := by
      have h0 : tgReflX2D b_w (snd4 z₁) = tgReflX2D b_w (snd4 z₂) :=
        sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith only [hlip, hρ0, norm_nonneg (tgReflX2D b_w (snd4 z₁) - tgReflX2D b_w (snd4 z₂))]))
      have := congrArg (tgReflX2D b_w) h0; rwa [tgReflX2D_invol, tgReflX2D_invol] at this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]; congr 1; exact Prod.ext hfst hsnd
  have hFe_bij : ∀ z ∈ U_e, Bijective (fderiv ℝ F_e z) := fun z hz => by
    have hdF : DifferentiableAt ℝ F_e z := (hFe_cd.contDiffAt (hUe_open.mem_nhds hz)).differentiableAt (by simp)
    have hne : fst4 z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have hdiff_r : HasDerivAt rFn (2 * (1 / 4 - r_1)) ‖fst4 z‖ := by
      have h1 : HasDerivAt (fun s : ℝ => r_1 + (1 / 4 - r_1) * (2 * (s - 1)))
          (0 + (1 / 4 - r_1) * (2 * (1 - 0))) ‖fst4 z‖ :=
        (hasDerivAt_const ‖fst4 z‖ r_1).add
          ((((hasDerivAt_id ‖fst4 z‖).sub (hasDerivAt_const _ 1)).const_mul 2).const_mul (1 / 4 - r_1))
      convert h1 using 1; ring
    have hn : DifferentiableAt ℝ (fun u : Euc 2 => ‖u‖) (fst4 z) := differentiableAt_id.norm ℝ hne
    have hq_d : DifferentiableAt ℝ (fun u : Euc 2 => rFn ‖u‖ / ‖u‖) (fst4 z) :=
      (hdiff_r.div (hasDerivAt_id ‖fst4 z‖) (norm_ne_zero_iff.mpr hne)).differentiableAt.comp (fst4 z) hn
    have hrad_d : DifferentiableAt ℝ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • u) (fst4 z) :=
      hq_d.smul differentiableAt_id
    have hrad_bij : Bijective (fderiv ℝ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) (fst4 z)) := by
      rw [show (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) = tgReflX2D b_q ∘ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • u) from funext fun u => by simp [map_smul],
        fderiv_comp (fst4 z) (tgReflX2D b_q).differentiableAt hrad_d, (tgReflX2D b_q).fderiv]
      have hrefl_bij : Bijective (tgReflX2D b_q) :=
        ⟨fun a b h => by have := congrArg (tgReflX2D b_q) h; rwa [tgReflX2D_invol, tgReflX2D_invol] at this,
         fun y => ⟨tgReflX2D b_q y, tgReflX2D_invol b_q y⟩⟩
      exact hrefl_bij.comp (swP1MidJ_02D1_radMap_fderiv_bij hne hz.2.2.1 hdiff_r (by linarith))
    let ι₂ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
    have hinj : Injective (fderiv ℝ F_e z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hrad_q : DifferentiableAt ℝ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) (fst4 z) :=
        hq_d.smul (tgReflX2D b_q).differentiableAt
      have hu1 := (euc4FstCLM.hasFDerivAt.comp z hdF.hasFDerivAt).unique
        (by rw [show fst4 ∘ F_e = (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) ∘ fst4 from
          funext fun _ => swP1MidJ_02D2_fst_mk _ _]; exact hrad_q.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt)
      have h0 : fderiv ℝ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) (fst4 z) (fst4 v) = 0 := by
        have := congrArg (fun T : Euc4 →L[ℝ] Euc 2 => T v) hu1; simpa [hv] using this.symm
      have hf0 : fst4 v = 0 := hrad_bij.1 (h0.trans (map_zero _).symm)
      have hv_eq : v = ι₂ (snd4 v) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, show pr4 v = (0, (pr4 v).2) from Prod.ext hf0 rfl]; rfl
      have hdg : DifferentiableAt ℝ (g_hom (σFn ‖fst4 z‖)) (tgReflX2D b_w (snd4 z)) := by
        have hd1 : DifferentiableAt ℝ (fun x : Euc 2 => (1 - σFn ‖fst4 z‖) • ψ (ρ_w • x)) (tgReflX2D b_w (snd4 z)) :=
          (((hψ_cd.contDiffAt (isOpen_ball.mem_nhds (hball_8w _ (by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact hz.2.2.2)))).differentiableAt (by simp)).comp _
            (differentiableAt_id.const_smul ρ_w)).const_smul (1 - σFn ‖fst4 z‖)
        have hd2 : DifferentiableAt ℝ (fun x : Euc 2 => σFn ‖fst4 z‖ • x) (tgReflX2D b_w (snd4 z)) :=
          differentiableAt_id.const_smul (σFn ‖fst4 z‖)
        exact hd1.add hd2
      have hcomp2 : HasFDerivAt (fun w : Euc 2 => snd4 (F_e (mk4 (fst4 z, w))))
          (euc4SndCLM.comp ((fderiv ℝ F_e z).comp ι₂)) (snd4 z) := by
        have hin : HasFDerivAt (fun w : Euc 2 => mk4 (fst4 z, w)) ι₂ (snd4 z) :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp _ ((hasFDerivAt_const (fst4 z) _).prodMk (hasFDerivAt_id _))
        have hdF' : HasFDerivAt F_e (fderiv ℝ F_e z) (mk4 (fst4 z, snd4 z)) := by
          change HasFDerivAt F_e (fderiv ℝ F_e z) (mk4 (pr4 z))
          rw [euc2ProdToEuc4_euc4ToEuc2Prod]; exact hdF.hasFDerivAt
        have h1 : HasFDerivAt (F_e ∘ fun w : Euc 2 => mk4 (fst4 z, w)) ((fderiv ℝ F_e z).comp ι₂) (snd4 z) :=
          HasFDerivAt.comp (snd4 z) hdF' hin
        exact euc4SndCLM.hasFDerivAt.comp (snd4 z) h1
      have hslice : (fun w : Euc 2 => snd4 (F_e (mk4 (fst4 z, w)))) = g_hom (σFn ‖fst4 z‖) ∘ tgReflX2D b_w :=
        funext fun w => by change (pr4 (mk4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]; rfl
      have h2 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T (snd4 v))
        (hcomp2.unique (by rw [hslice]; exact hdg.hasFDerivAt.comp _ (tgReflX2D b_w).hasFDerivAt))
      simp only [ContinuousLinearMap.comp_apply] at h2; rw [← hv_eq, hv, map_zero] at h2
      have hs0' := (hgt_bij _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _
        (by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact hz.2.2.2)).1 (h2.symm.trans (map_zero _).symm)
      have hs0 : snd4 v = 0 := by have := congrArg (tgReflX2D b_w) hs0'; rwa [tgReflX2D_invol, map_zero] at this
      rw [hv_eq, hs0, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hSubUe : Ann ⊆ U_e := fun z hz => by
    have hz1 : 1 ≤ ‖fst4 z‖ := hz.1
    have hz2 : ‖fst4 z‖ ≤ 3 / 2 := hz.2.1
    have hz3 : ‖snd4 z‖ ≤ 1 := hz.2.2
    exact ⟨by linarith, by linarith, by dsimp only [rFn]; nlinarith [hr1_pos, hr1_lt], by linarith⟩
  let A_euc : Cdx25B2RegularAnnulus Euc4 := {
    U := U_e, F := F_e, hU := hUe_open, hSub := hSubUe,
    hcd := contMDiffOn_iff_contDiffOn.mpr hFe_cd,
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hFe_bij z hz,
    hinj := hFe_inj.mono hSubUe }
  obtain ⟨U₁, hU₁, hHcd, hHbij, hHmem, hHinj, hHnotD⟩ := swP1MidJ_02D_donor_chord_props T_don
  have hFe_box : ∀ z ∈ Ann,
      ‖(pr4 (F_e z)).1‖ = rFn ‖fst4 z‖ ∧
      r_1 ≤ rFn ‖fst4 z‖ ∧ rFn ‖fst4 z‖ ≤ 1 / 4 ∧ ‖(pr4 (F_e z)).2‖ ≤ 1 := fun z hz => by
    have hz1 : 1 ≤ ‖fst4 z‖ := hz.1
    have hz2 : ‖fst4 z‖ ≤ 3 / 2 := hz.2.1
    have hz3 : ‖snd4 z‖ ≤ 1 := hz.2.2
    have hrp : 0 < rFn ‖fst4 z‖ := by dsimp only [rFn]; nlinarith [hr1_pos, hr1_lt]
    refine ⟨by change ‖(pr4 (mk4 _)).1‖ = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (div_nonneg hrp.le (norm_nonneg _)), tgReflX2D_norm, div_mul_cancel₀ _ (by linarith)],
      by dsimp only [rFn]; nlinarith [hr1_lt], by dsimp only [rFn]; nlinarith [hr1_lt], ?_⟩
    change ‖(pr4 (mk4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hψ1 : ‖ψ (ρ_w • tgReflX2D b_w (snd4 z))‖ < 1 := swP1MidJ_normReparam_norm_lt_one hw0 hw32
      (by rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; nlinarith [hρ0, hρ_4w, hw0, hz3])
    have hx1 : ‖tgReflX2D b_w (snd4 z)‖ ≤ 1 := by rw [tgReflX2D_norm]; exact hz3
    have hσ0 : 0 ≤ σFn ‖fst4 z‖ := Real.smoothTransition.nonneg _
    have hσ1 : σFn ‖fst4 z‖ ≤ 1 := Real.smoothTransition.le_one _
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul, Real.norm_of_nonneg hσ0]
      nlinarith [hσ0, hσ1, hψ1, hx1])
  have hAM_sub_box : A_euc.F '' Ann ⊆ {z : Euc4 | ‖(pr4 z).1‖ ≤ 1 / 4 ∧ ‖(pr4 z).2‖ ≤ 1} := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨(hFe_box z hz).1 ▸ (hFe_box z hz).2.2.1, (hFe_box z hz).2.2.2⟩
  let A_M : Cdx25B2RegularAnnulus M := {
    U := A_euc.U ∩ F_e ⁻¹' U₁, F := H_don ∘ F_e,
    hU := (contMDiffOn_iff_contDiffOn.mp A_euc.hcd).continuousOn.isOpen_inter_preimage A_euc.hU hU₁,
    hSub := fun z hz => ⟨A_euc.hSub hz, (hHmem (F_e z) ((hFe_box z hz).1 ▸ (hFe_box z hz).2.2.1) (hFe_box z hz).2.2.2).1⟩,
    hcd := fun z hz => ((hHcd.contMDiffAt (hU₁.mem_nhds hz.2)).comp z (A_euc.hcd.contMDiffAt (A_euc.hU.mem_nhds hz.1))).contMDiffWithinAt,
    hbij := fun z hz => by
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (H_don (F_e z)) ∘ H_don) (F_e z) :=
        (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt (x := H_don (F_e z))).comp (F_e z)
          (hHcd.contMDiffAt (hU₁.mem_nhds hz.2)))).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ F_e z := (hFe_cd.contDiffAt (hUe_open.mem_nhds hz.1)).differentiableAt (by simp)
      change Bijective (fderiv ℝ ((chartAt Euc4 (H_don (F_e z)) ∘ H_don) ∘ F_e) z)
      rw [fderiv_comp z hd1 hd2]; exact (hHbij (F_e z) hz.2).comp (hFe_bij z hz.1)
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => A_euc.hinj hz₁ hz₂ (hHinj (hAM_sub_box ⟨z₁, hz₁, rfl⟩) (hAM_sub_box ⟨z₂, hz₂, rfl⟩) hEq) }
  refine ⟨A_M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have hσ0 : σFn 1 = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    change H_don (F_e (handleToEuc4 q.1)) = _; dsimp only [F_e, g_hom, handleToEuc4]
    rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, mem_sphere_zero_iff_norm.mp q.2, hσ0,
      show rFn 1 = r_1 by dsimp only [rFn]; ring, div_one, sub_zero, one_smul, zero_smul, add_zero]
    exact swP1MidJ_parTorus_chord_eq_unitWidth T_don T_ref
      (by rw [norm_smul, Real.norm_of_nonneg hr1_pos.le, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hr1_lt8)
      (by rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; nlinarith [mem_closedBall_zero_iff.mp q.1.2.2, hρ0, hρ_4w, hw0])
  · intro q
    have hσ1 : σFn (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by rw [div_self (by linarith)])
    change H_don (F_e _) = _; dsimp only [F_e, g_hom]
    rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
      mem_sphere_zero_iff_norm.mp q.2, mul_one, hσ1, show rFn (3 / 2) = 1 / 4 by dsimp only [rFn]; ring,
      sub_self, zero_smul, zero_add, one_smul, map_smul, smul_smul]; norm_num
  · rintro _ ⟨z, hz, rfl⟩
    by_cases hle : ‖fst4 z‖ ≤ s_exp
    · left; refine ⟨F_e z, ⟨(hFe_box z hz).1 ▸ (hFe_box z hz).2.1, ?_, ?_⟩, rfl⟩
      · rw [(hFe_box z hz).1, ← hrFn_exp]; dsimp only [rFn]; nlinarith [hle, hr1_lt]
      · have hσ0 : σFn ‖fst4 z‖ = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        change ‖(pr4 (mk4 _)).2‖ < d_thin
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [g_hom]; rw [hσ0, sub_zero, one_smul, zero_smul, add_zero]
        have hz3 : ‖snd4 z‖ ≤ 1 := hz.2.2
        have h1 := @hδth_bd (ρ_w • tgReflX2D b_w (snd4 z)) (by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
          exact (mul_le_of_le_one_right hρ0.le hz3).trans_lt hρ_th)
        have hψ0 : ψ 0 = 0 := swP1MidJ_normReparam_zero w_don
        rwa [dist_eq_norm, hψ0, sub_zero] at h1
    · right; push Not at hle; refine ⟨F_e z, ⟨?_, (hFe_box z hz).1 ▸ (hFe_box z hz).2.2.1, (hFe_box z hz).2.2.2⟩, rfl⟩
      rw [(hFe_box z hz).1, ← hrFn_exp]; dsimp only [rFn]; nlinarith [hle, hr1_lt]
  · rintro _ ⟨z, hz, rfl⟩
    have hza : z ∈ Ann := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    have ho2 : ‖fst4 z‖ < 3 / 2 := hz.2.1
    exact ⟨F_e z, ⟨(hFe_box z hza).1 ▸ (hFe_box z hza).2.1,
      by rw [(hFe_box z hza).1]; dsimp only [rFn]; nlinarith [hr1_lt], (hFe_box z hza).2.2.2⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hHmem (F_e z) ((hFe_box z hz).1 ▸ (hFe_box z hz).2.2.1) (hFe_box z hz).2.2.2).2
  · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hD
    have hza : z ∈ Ann := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    have ho2 : ‖fst4 z‖ < 3 / 2 := hz.2.1
    exact hHnotD (F_e z) (by rw [(hFe_box z hza).1]; dsimp only [rFn]; nlinarith [hr1_lt]) (hFe_box z hza).2.2.2 hD

end SwFinalInstC01A

#print axioms swFinalInstC01_donor_delayed_expand_annulus

end Poincare4DModern.Core
